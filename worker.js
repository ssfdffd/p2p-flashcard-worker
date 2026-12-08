// ============================================================
// PEER-2-Peer PRO | Flashcard Worker — v3 (REWORKED PARSERS)
// Features: TXT + PDF + DOCX + PPTX, 18-page/slide chunking,
// Process & Purge (R2 auto-deletion), images are ignored and
// image-only chunks are skipped automatically.
// Zero dependencies. Safe for Quick Edit.
// ============================================================

const MAX_CHUNK = 18;                 // pages / slides per chunk
const MAX_FILE_BYTES = 12 * 1024 * 1024;
const MIN_TEXT_CHARS = 80;            // below this a chunk counts as "no text" (images only)
const MAX_SKIP_CHUNKS = 3;            // how many image-only chunks to hop over in one request
const TXT_PAGE_CHARS = 3000;          // a "page" of plain text
const DOCX_PARAS_PER_PAGE = 25;       // a "page" of a Word file
const MAX_CARDS_PER_CHUNK = 150;

const ALLOWED = new Set([
  "https://peer-2-peer.co.za","https://www.peer-2-peer.co.za",
  "https://flashcards.peer-2-peer.co.za","https://ssfdffd.github.io",
  "http://localhost:5500","http://127.0.0.1:5500"
]);

// ---------- utils ----------
function corsHeaders(request){
  const o = request.headers.get("Origin");
  const h = {"Access-Control-Allow-Methods":"GET, POST, PUT, DELETE, OPTIONS",
    "Access-Control-Allow-Headers":"Content-Type, Authorization, X-Session-Email, X-Session-Id",
    "Access-Control-Max-Age":"86400","Vary":"Origin"};
  if(o && ALLOWED.has(o)) h["Access-Control-Allow-Origin"]=o;
  return h;
}

const json = (d,s,c)=> new Response(JSON.stringify(d),
  {status:s||200, headers:{...c,"Content-Type":"application/json; charset=utf-8","Cache-Control":"no-store"}});
function uuid(){ return crypto.randomUUID ? crypto.randomUUID() : 'fc-'+Date.now().toString(36)+Math.random().toString(36).slice(2,10); }
const extOf = n => ((String(n||"").split('.').pop())||'bin').toLowerCase();
const tempKey = (scope,uid,id,name) => `flashcards/temp/${scope}/${uid}/${id}.${extOf(name)}`;

async function requireSession(request, env){
  const email=(request.headers.get("X-Session-Email")||"").trim().toLowerCase();
  const sid=parseInt(request.headers.get("X-Session-Id"),10);
  if(!email||!Number.isFinite(sid)) return null;
  return env.DB.prepare(`
    SELECT u.id AS user_id, u.email, u.user_type, u.unique_id, s.id AS session_id,
           (SELECT school_name FROM students WHERE user_id=u.id) AS school_name
    FROM user_sessions s JOIN users u ON u.id=s.user_id
    WHERE s.id=? AND s.logout_time IS NULL AND LOWER(u.email)=? LIMIT 1`)
    .bind(sid,email).first();
}

// ---------- binary helpers ----------
function latin1(bytes){
  let out=''; const step=0x8000;
  for(let i=0;i<bytes.length;i+=step) out+=String.fromCharCode.apply(null, bytes.subarray(i,i+step));
  return out;
}
const utf8 = b => new TextDecoder('utf-8').decode(b);
async function inflate(bytes, fmt){
  const ds = new DecompressionStream(fmt);
  return new Uint8Array(await new Response(new Response(bytes).body.pipeThrough(ds)).arrayBuffer());
}
async function inflateSafe(bytes, fmt){ try{ return await inflate(bytes, fmt); }catch(e){ return null; } }
function decodeXml(s){
  return s.replace(/&#x([0-9a-f]+);/gi,(m,h)=>String.fromCodePoint(parseInt(h,16)))
          .replace(/&#(\d+);/g,(m,n)=>String.fromCodePoint(+n))
          .replace(/&lt;/g,'<').replace(/&gt;/g,'>').replace(/&quot;/g,'"').replace(/&apos;/g,"'").replace(/&amp;/g,'&');
}

// Per-request parse cache (keyed by the file buffer) so skipping chunks doesn't re-parse the file.
const memo = new WeakMap();
const memoFor = buf => { let m = memo.get(buf); if(!m){ m = {}; memo.set(buf,m); } return m; };

// ---------- ZIP reader (DOCX + PPTX) — lazy: only inflates what we ask for, so images are never touched ----------
function u16(d,o){return d[o]|(d[o+1]<<8);}
function u32(d,o){return (d[o]|(d[o+1]<<8)|(d[o+2]<<16)|(d[o+3]<<24))>>>0;}
function zipIndex(d){
  let eocd=-1;
  for(let i=d.length-22;i>=Math.max(0,d.length-66000);i--){
    if(d[i]===0x50&&d[i+1]===0x4b&&d[i+2]===0x05&&d[i+3]===0x06){eocd=i;break;}
  }
  if(eocd<0) throw new Error("Not a valid ZIP container");
  const count=u16(d,eocd+10), cdOff=u32(d,eocd+16);
  const out={}; let p=cdOff;
  for(let n=0;n<count;n++){
    if(u32(d,p)!==0x02014b50) break;
    const method=u16(d,p+10), compSize=u32(d,p+20);
    const nameLen=u16(d,p+28), extraLen=u16(d,p+30), commentLen=u16(d,p+32), localOff=u32(d,p+42);
    const name=utf8(d.subarray(p+46,p+46+nameLen));
    p+=46+nameLen+extraLen+commentLen;
    const lnLen=u16(d,localOff+26), leLen=u16(d,localOff+28);
    out[name]={method,compSize,dataStart:localOff+30+lnLen+leLen};
  }
  return out;
}
async function zipRead(d, e){
  const b=d.subarray(e.dataStart,e.dataStart+e.compSize);
  if(e.method===8) return inflate(b,'deflate-raw');
  if(e.method===0) return b;
  return new Uint8Array(0);
}

// ---------- DOCX extractor ----------
async function docxParagraphs(buffer, d, idx){
  const m = memoFor(buffer);
  if(m.docx) return m.docx;
  const xml = utf8(await zipRead(d, idx['word/document.xml']));
  const paras = [];
  for(const pm of xml.matchAll(/<w:p[ >][\s\S]*?<\/w:p>/g)){
    const p = pm[0];
    const isHeading = /<w:pStyle w:val="(Heading\d|Title|Subtitle)"/i.test(p);
    const isList = /<w:numPr>/.test(p) || /<w:pStyle w:val="List(Paragraph|Bullet|Number)[^"]*"/i.test(p);
    let text = '';
    // only real text runs — drawings / pictures carry no <w:t>, so images are ignored
    for(const t of p.matchAll(/<w:t(?:\s[^>]*)?>([\s\S]*?)<\/w:t>|<w:tab\/>|<w:br\/>/g)) text += (t[1]!==undefined ? t[1] : ' ');
    text = decodeXml(text).replace(/\s+/g,' ').trim();
    if(text) paras.push({text,isHeading,isList});
  }
  return (m.docx = paras);
}

// ---------- PPTX extractor ----------
async function extractPptxText(buffer, d, idx, start, end){
  const keys = Object.keys(idx)
    .filter(k => /^ppt\/slides\/slide\d+\.xml$/.test(k))
    .sort((a,b) => parseInt(a.match(/\d+/)[0]) - parseInt(b.match(/\d+/)[0]));
  const slides = [];
  for(const k of keys.slice(start, end)){
    const xml = utf8(await zipRead(d, idx[k]));
    let title = '', body = [];
    // shapes + tables only; <p:pic> (images) has no text and is ignored
    for(const sm of xml.matchAll(/<p:(sp|graphicFrame)\b[\s\S]*?<\/p:\1>/g)){
      const sh = sm[0];
      const isTitle = /<p:ph[^>]*type="(title|ctrTitle)"/.test(sh);
      const lines = [];
      for(const pm of sh.matchAll(/<a:p\b[\s\S]*?<\/a:p>/g)){
        let t = '';
        for(const r of pm[0].matchAll(/<a:t(?:\s[^>]*)?>([\s\S]*?)<\/a:t>|<a:br\s*\/>/g)) t += (r[1]!==undefined ? r[1] : ' ');
        t = decodeXml(t).replace(/\s+/g,' ').trim();
        if(t) lines.push(t);
      }
      if(!lines.length) continue;
      if(isTitle && !title) title = lines.join(' ');
      else body.push(...(lines.length>=2 ? lines.map(l=>'- '+l) : lines));
    }
    const parts = [];
    if(title) parts.push('[HD] '+title);
    parts.push(...body);
    if(parts.length) slides.push(parts.join('\n'));
  }
  return { text: slides.join('\n\n'), total: keys.length, unit: 'slide' };
}

// ---------- PDF extractor (real page tree, ToUnicode maps, image streams never decoded) ----------
function balanced(str){
  let depth=0;
  for(let i=0;i<str.length-1;i++){
    const two=str[i]+str[i+1];
    if(two==='<<'){depth++;i++;}
    else if(two==='>>'){depth--;i++;if(depth===0) return str.slice(0,i+1);}
  }
  return str;
}
function dictVal(objs, text, key){
  const i=text.indexOf('/'+key); if(i<0) return null;
  const rest=text.slice(i+key.length+1).trimStart();
  if(rest.startsWith('<<')) return balanced(rest);
  const m=rest.match(/^(\d+)\s+\d+\s+R/);
  if(m && objs[+m[1]]) return objs[+m[1]].dict;
  return null;
}
const refsIn = s => [...s.matchAll(/(\d+)\s+\d+\s+R\b/g)].map(m=>+m[1]);

async function loadPdf(buffer){
  const mm = memoFor(buffer);
  if(mm.pdf) return mm.pdf;
  const d = new Uint8Array(buffer), s = latin1(d), objs = {};
  if(s.includes('/Encrypt')) throw new Error("This PDF is password-protected. Remove the password and re-upload.");
  const re = /(\d+)\s+(\d+)\s+obj\b/g; let m;
  while((m = re.exec(s))){
    const num = +m[1], from = re.lastIndex, end = s.indexOf('endobj', from);
    if(end < 0) break;
    let dict = s.slice(from, end), ds = -1, de = -1;
    const si = s.indexOf('stream', from);
    if(si >= 0 && si < end){
      const head = s.slice(from, si);
      if(/>>\s*$/.test(head)){
        dict = head;
        ds = si + 6;
        if(s.charCodeAt(ds)===13) ds++;
        if(s.charCodeAt(ds)===10) ds++;
        de = s.lastIndexOf('endstream', end);
        if(de < ds){ ds=-1; de=-1; }
        else { if(s.charCodeAt(de-1)===10) de--; if(s.charCodeAt(de-1)===13) de--; }
      }
    }
    objs[num] = {dict, ds, de};
    re.lastIndex = end + 6;
  }
  const pdf = {d, objs, pages:[], cmaps:{}};

  // expand compressed object streams (PDF 1.5+: page tree often lives in here)
  for(const k of Object.keys(objs)){
    const o = objs[k];
    if(o.ds >= 0 && /\/Type\s*\/ObjStm/.test(o.dict)){
      const raw = await inflateSafe(d.subarray(o.ds,o.de), 'deflate'); if(!raw) continue;
      const t = latin1(raw);
      const n = +((o.dict.match(/\/N\s+(\d+)/)||[])[1]||0), first = +((o.dict.match(/\/First\s+(\d+)/)||[])[1]||0);
      const nums = (t.slice(0,first).match(/\d+/g)||[]).map(Number);
      for(let i=0;i<n;i++){
        const on = nums[2*i], off = nums[2*i+1];
        if(on===undefined || off===undefined) break;
        const nxt = (i+1<n && nums[2*i+3]!==undefined) ? nums[2*i+3] : t.length-first;
        if(!objs[on]) objs[on] = {dict:t.slice(first+off, first+nxt), ds:-1, de:-1};
      }
    }
  }

  // walk the page tree for correct page order
  let root = null;
  for(const k in objs){
    const dc = objs[k].dict;
    if(/\/Type\s*\/Pages\b/.test(dc) && !/\/Parent\b/.test(dc)){ root = +k; break; }
  }
  const seen = new Set();
  const walk = num => {
    const o = objs[num]; if(!o || seen.has(num)) return; seen.add(num);
    if(/\/Type\s*\/Pages\b/.test(o.dict)){
      const km = o.dict.match(/\/Kids\s*\[([^\]]*)\]/);
      if(km) refsIn(km[1]).forEach(walk);
    } else if(/\/Type\s*\/Page\b/.test(o.dict)) pdf.pages.push(num);
  };
  if(root!==null) walk(root);
  if(!pdf.pages.length){
    pdf.pages = Object.keys(objs).filter(k=>/\/Type\s*\/Page\b/.test(objs[k].dict)).map(Number).sort((a,b)=>a-b);
  }
  if(!pdf.pages.length) throw new Error("Couldn't read this PDF's pages. Export it again, or upload a DOCX / PPTX / TXT instead.");
  return (mm.pdf = pdf);
}

async function pdfStream(pdf, o){
  const raw = pdf.d.subarray(o.ds, o.de);
  if(/\/FlateDecode|\/Fl\b/.test(o.dict)) return inflateSafe(raw, 'deflate');
  if(/\/Filter/.test(o.dict)) return null;   // images (DCT/JPX/CCITT…) and exotic filters are skipped
  return raw;
}
function pageContents(objs, num){
  const dc = objs[num].dict, i = dc.indexOf('/Contents'); if(i<0) return [];
  const rest = dc.slice(i+9).trimStart();
  if(rest[0]==='[') return refsIn(rest.slice(0, rest.indexOf(']')+1));
  const m = rest.match(/^(\d+)\s+\d+\s+R/); if(!m) return [];
  const t = objs[+m[1]];
  if(t && t.ds<0 && /^\s*\[/.test(t.dict)) return refsIn(t.dict);
  return [+m[1]];
}
function pageFonts(objs, num){
  let n = num, guard = 0;
  while(n && guard++ < 10){
    const o = objs[n]; if(!o) break;
    const res = dictVal(objs, o.dict, 'Resources');
    if(res){
      const fd = dictVal(objs, res, 'Font'), map = {};
      if(fd) for(const m of fd.matchAll(/\/([^\s\/<>\[\]()]+)\s+(\d+)\s+\d+\s+R/g)) map[m[1]] = +m[2];
      return map;
    }
    const p = o.dict.match(/\/Parent\s+(\d+)\s+\d+\s+R/); n = p ? +p[1] : 0;
  }
  return {};
}
function hexUni(h){
  h = h.replace(/\s+/g,'');
  if(h.length <= 2) return String.fromCharCode(parseInt(h,16));
  let s=''; for(let i=0;i+3<h.length;i+=4) s += String.fromCharCode(parseInt(h.substr(i,4),16));
  return s;
}
function parseCMap(t){
  const map = new Map(); let width = 1;
  const cs = t.match(/begincodespacerange\s*<([0-9A-Fa-f]+)>/); if(cs) width = Math.max(1, cs[1].length/2);
  for(const b of t.matchAll(/beginbfchar([\s\S]*?)endbfchar/g))
    for(const m of b[1].matchAll(/<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f\s]+)>/g)) map.set(parseInt(m[1],16), hexUni(m[2]));
  for(const b of t.matchAll(/beginbfrange([\s\S]*?)endbfrange/g)){
    for(const m of b[1].matchAll(/<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*(?:<([0-9A-Fa-f\s]+)>|\[([^\]]*)\])/g)){
      const lo = parseInt(m[1],16), hi = Math.min(parseInt(m[2],16), lo+0xFFFF);
      if(m[3]!==undefined){
        const base = hexUni(m[3]), last = base.charCodeAt(base.length-1);
        for(let c=lo;c<=hi;c++) map.set(c, base.slice(0,-1)+String.fromCharCode(last+(c-lo)));
      } else {
        const arr = [...m[4].matchAll(/<([0-9A-Fa-f\s]+)>/g)].map(x=>hexUni(x[1]));
        for(let c=lo;c<=hi && c-lo<arr.length;c++) map.set(c, arr[c-lo]);
      }
    }
  }
  return {map, width};
}
async function getCMap(pdf, fontNum){
  if(pdf.cmaps[fontNum] !== undefined) return pdf.cmaps[fontNum];
  let cm = null; const f = pdf.objs[fontNum];
  if(f){
    const m = f.dict.match(/\/ToUnicode\s+(\d+)\s+\d+\s+R/);
    if(m){
      const o = pdf.objs[+m[1]];
      if(o && o.ds>=0){ const b = await pdfStream(pdf,o); if(b) cm = parseCMap(latin1(b)); }
    }
  }
  return (pdf.cmaps[fontNum] = cm);
}
function unescapePdf(s){
  return s.replace(/\\(\r\n|\r|\n)|\\([nrtbf()\\])|\\([0-7]{1,3})/g,(m,a,b,c)=>{
    if(a!==undefined) return '';
    if(b) return ({n:'\n',r:'\r',t:'\t',b:'\b',f:'\f','(':'(',')':')','\\':'\\'})[b];
    return String.fromCharCode(parseInt(c,8)&255);
  });
}
function hexToRaw(h){
  h = h.replace(/\s+/g,''); if(h.length%2) h += '0';
  let s=''; for(let i=0;i<h.length;i+=2) s += String.fromCharCode(parseInt(h.substr(i,2),16));
  return s;
}
function decodeShow(raw, cm){
  if(!cm) return raw.replace(/[\x00-\x08\x0b-\x1f]/g,'');
  let out=''; const w = cm.width;
  if(w===2){
    for(let i=0;i+1<raw.length;i+=2){ const u = cm.map.get((raw.charCodeAt(i)<<8)|raw.charCodeAt(i+1)); if(u!==undefined) out += u; }
  } else {
    for(let i=0;i<raw.length;i++){ const u = cm.map.get(raw.charCodeAt(i)); out += (u!==undefined ? u : ''); }
  }
  return out;
}
function reflow(lines){
  const out=[];
  for(const ln of lines){
    const prev = out[out.length-1];
    const isBullet = /^([•\-*▪●○]|\d+[.)])\s/.test(ln);
    if(prev && !isBullet && prev.length>=50 && !/[.!?:]$/.test(prev)){
      out[out.length-1] = /-$/.test(prev) ? prev.slice(0,-1)+ln : prev+' '+ln;
    } else out.push(ln);
  }
  return out;
}
async function pdfPageText(pdf, num){
  const fonts = pageFonts(pdf.objs, num);
  let content = '';
  for(const cn of pageContents(pdf.objs, num)){
    const o = pdf.objs[cn]; if(!o || o.ds<0) continue;
    const b = await pdfStream(pdf, o); if(b) content += latin1(b) + '\n';
  }
  if(!content) return '';
  const re = /\((?:\\[\s\S]|[^\\()])*\)|<[0-9A-Fa-f\s]*>|\[|\]|\/[^\s\/\[\]()<>]*|[-+]?(?:\d+\.?\d*|\.\d+)|[A-Za-z'"*]+/g;
  let out='', ops=[], arr=null, cm=null, lastY=null, m;
  while((m = re.exec(content))){
    const t = m[0], c = t[0];
    if(c==='(') (arr||ops).push({s:unescapePdf(t.slice(1,-1))});
    else if(c==='<') (arr||ops).push({s:hexToRaw(t.slice(1,-1))});
    else if(c==='[') arr = [];
    else if(c===']'){ if(arr){ ops.push({a:arr}); arr=null; } }
    else if(c==='/') ops.push({n:t.slice(1)});
    else if(/^[-+.\d]/.test(c)) (arr||ops).push({x:parseFloat(t)});
    else {
      switch(t){
        case 'Tf': { const nm = ops.find(o=>o.n!==undefined); cm = (nm && fonts[nm.n]) ? await getCMap(pdf, fonts[nm.n]) : null; break; }
        case 'Tj': case "'": case '"': {
          if(t!=='Tj') out += '\n';
          const s = [...ops].reverse().find(o=>o.s!==undefined); if(s) out += decodeShow(s.s, cm); break; }
        case 'TJ': {
          const a = ops.find(o=>o.a);
          if(a) for(const it of a.a){ if(it.s!==undefined) out += decodeShow(it.s, cm); else if(it.x < -200) out += ' '; }
          break; }
        case 'Td': case 'TD': { const n = ops.filter(o=>o.x!==undefined); if(n.length>=2) out += (Math.abs(n[1].x)>0.5 ? '\n' : ' '); break; }
        case 'T*': out += '\n'; break;
        case 'Tm': { const n = ops.filter(o=>o.x!==undefined); if(n.length>=6){ const y=n[5].x; out += (lastY!==null && Math.abs(y-lastY)<1) ? ' ' : '\n'; lastY=y; } break; }
        case 'ET': out += '\n'; break;
        case 'ID': { const e = content.indexOf('EI', re.lastIndex); re.lastIndex = e<0 ? content.length : e+2; break; } // inline image: skip
      }
      ops = [];
    }
  }
  const lines = out.split('\n').map(l=>l.replace(/\s+/g,' ').trim()).filter(Boolean);
  const text = reflow(lines).join('\n');
  // garbage guard: fonts with no usable text map produce symbols, not words
  const letters = (text.match(/[A-Za-z]/g)||[]).length, nonSpace = text.replace(/\s/g,'').length;
  if(!nonSpace || letters < nonSpace*0.4) return '';
  return text;
}
async function extractPdfText(buffer, start, end){
  const pdf = await loadPdf(buffer), total = pdf.pages.length, parts = [];
  for(let i=start;i<Math.min(end,total);i++){
    try{ const t = await pdfPageText(pdf, pdf.pages[i]); if(t) parts.push(t); }catch(e){ /* skip unreadable page */ }
  }
  return { text: parts.join('\n\n'), total, unit:'page' };
}

// ---------- Single converter dispatcher (0-based, [start,end) in pages / slides) ----------
async function convertToText(buffer, filename, start, end){
  const d = new Uint8Array(buffer);
  const warnings = [];
  const isZip = d[0]===0x50 && d[1]===0x4b && d[2]===0x03 && d[3]===0x04;
  const isPdf = d[0]===0x25 && d[1]===0x50 && d[2]===0x44 && d[3]===0x46;
  const isOle = d[0]===0xd0 && d[1]===0xcf && d[2]===0x11 && d[3]===0xe0;
  const ext = extOf(filename);

  if(isOle) throw new Error("Legacy .doc/.ppt files aren't supported. Please save as .docx or .pptx and re-upload.");

  if(isZip){
    const m = memoFor(buffer);
    const idx = m.zip || (m.zip = zipIndex(d));
    if(idx['word/document.xml']){
      const paras = await docxParagraphs(buffer, d, idx);
      const chunk = paras.slice(start*DOCX_PARAS_PER_PAGE, end*DOCX_PARAS_PER_PAGE);
      const text = chunk.map(p => p.isHeading ? '\n\n[HD] '+p.text : (p.isList ? '- '+p.text : p.text)).join('\n');
      return { text, total: Math.ceil(paras.length/DOCX_PARAS_PER_PAGE), unit:'page', format:'docx', warnings };
    }
    if(Object.keys(idx).some(k => /^ppt\/slides\/slide\d+\.xml$/.test(k))){
      const r = await extractPptxText(buffer, d, idx, start, end);
      return { ...r, format:'pptx', warnings };
    }
    throw new Error("Unrecognised ZIP-based file. Upload a PDF, DOCX, PPTX or TXT.");
  }

  if(isPdf || ext==='pdf'){
    const r = await extractPdfText(buffer, start, end);
    return { ...r, format:'pdf', warnings };
  }

  if(['txt','md','csv',''].includes(ext)){
    const m = memoFor(buffer);
    const full = m.txt || (m.txt = utf8(d));
    return { text: full.slice(start*TXT_PAGE_CHARS, end*TXT_PAGE_CHARS), total: Math.max(1, Math.ceil(full.length/TXT_PAGE_CHARS)), unit:'page', format:'txt', warnings };
  }

  throw new Error("Unsupported file type. Allowed: PDF, DOCX, PPTX, TXT.");
}

// ---------- Text preparation ----------
function prepareText(text){
  if(!text) return "";
  let t = text.replace(/[\u2018\u2019]/g,"'").replace(/[\u201C\u201D]/g,'"')
    .replace(/[\u2013\u2014]/g,"-").replace(/\u00A0/g," ").replace(/\u00AD/g,"")
    .replace(/[\u0000-\u0008\u000b\u000c\u000e-\u001f]/g,"")
    .replace(/(\w)-\n(\w)/g,"$1$2").replace(/\n{3,}/g,"\n\n");
  let lines = t.split("\n").map(l=>l.replace(/[ \t]+/g," ").trim())
    .map(l=>l.replace(/^[\u2022\u2023\u25AA\u25CF\u25CB\u25A0\u25E6\uF0B7\uF0A7\uF0D8\u2043]\s*/,"- "))
    .filter(s => !(/^\d{1,4}$/.test(s) || /^page\s*\d+/i.test(s)));
  // drop running headers / footers (short lines repeated many times)
  const freq = {};
  lines.forEach(l=>{ if(l.length>2 && l.length<60 && !/^(\[HD\]|- )/.test(l)) freq[l]=(freq[l]||0)+1; });
  lines = lines.filter(l => !(freq[l] >= 4));
  return lines.join("\n").trim();
}

// ---------- 5-method pipeline ----------
const STOP = new Set("a an the and or but if then else of to in on at by for with without from into onto over under is are was were be been being do does did doing have has had having this that these those it its as not no yes can could will would shall should may might must about above after again all also am any because before between both each few more most other some such only own same so than too very just now here there when where why how i me my myself we our ourselves you your yourself he him his himself she her hers herself they them their themselves what which who whom".split(" "));
function tokenizeWords(t){ return (t.toLowerCase().match(/[a-z][a-z'-]{2,}/g)||[]).filter(w=>!STOP.has(w)); }
// docs = one per sentence, so tfs[i] lines up with sents[i]
function buildTfIdf(texts){
  const docs = texts.map(tokenizeWords);
  const df = {}; docs.forEach(d=>{ new Set(d).forEach(t=>df[t]=(df[t]||0)+1); });
  const N = docs.length || 1;
  return docs.map(d=>{
    const tf = {}; d.forEach(t=>tf[t]=(tf[t]||0)+1);
    const o = {}; for(const t in tf) o[t] = (tf[t]/d.length) * Math.log(1 + N/(df[t]||1));
    return o;
  });
}
function sentences(text){
  const out = [];
  for(let line of text.split('\n')){
    line = line.trim();
    if(!line || /^\[HD\]/.test(line)) continue;
    line = line.replace(/^[-•*]\s+/,'').replace(/^\d+[.)]\s+/,'');
    if(!/[.!?:;]$/.test(line)){
      if(line.split(/\s+/).length < 5) continue;   // titles / labels
      line += '.';                                  // bullets without a full stop
    }
    for(const s of line.split(/(?<=[.!?])\s+(?=[A-Z0-9"'(])/)){
      const t = s.trim();
      if(t.length>=15 && t.length<=400 && t.split(/\s+/).length>=4) out.push({text:t});
    }
  }
  return out;
}
const badSubject = s => /^(it|this|that|these|those|they|he|she|there|we|you|i|which|who|however|also)\b/i.test(s.trim()) || s.trim().split(/\s+/).length > 9;
function isContent(w){
  const l = w.toLowerCase();
  return /(tion|sion|ment|ness|ity|ance|ence|ist|ism|ogy|ure)$/.test(l) || /(ous|ive|ful|able|ible|ic|ish)$/.test(l);
}

const DEF = [
  /^(.+?)\s+is\s+defined\s+as\s+(.+?)[.!?]$/i,
  /^(.+?)\s+refers\s+to\s+(.+?)[.!?]$/i,
  /^(.+?)\s+means\s+(.+?)[.!?]$/i,
  /^(.+?)\s+is\s+described\s+as\s+(.+?)[.!?]$/i,
  /^([^:]{3,50}):\s+(.{10,}?)[.!?]$/
];
function method1(sents){
  const c=[];
  for(const s of sents){
    for(const re of DEF){
      const m = s.text.match(re);
      if(m && m[1].length>2 && m[2].length>2 && m[1].length<60 && !badSubject(m[1])){
        c.push({front:`What is ${m[1].trim()}?`, back:m[2].trim(), method:"regex", src:s.text}); break;
      }
    }
  }
  return c;
}
function method2(sents, tfs){
  const c=[];
  sents.forEach((s,si)=>{
    const wc = s.text.split(/\s+/).length; if(wc<8 || wc>35) return;
    const sc = tfs[si] || {}, counts = {};
    const words = s.text.match(/[A-Za-z][A-Za-z'-]{4,}/g) || [];
    words.forEach(w=>{ const k=w.toLowerCase(); counts[k]=(counts[k]||0)+1; });
    let best=null, bs=0;
    for(const w of words){
      const k = w.toLowerCase();
      if(STOP.has(k) || counts[k]!==1) continue;
      const v = (sc[k]||0) * (isContent(w) ? 1.3 : 1);
      if(v>bs){ bs=v; best=w; }
    }
    if(!best) return;
    const re = new RegExp("\\b"+best.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"\\b");
    c.push({front:s.text.replace(re,"_____"), back:best, method:"cloze", src:s.text});
  });
  return c;
}
const REL = [
  {re:/^(.+?)\s+causes?\s+(.+?)[.!?]$/i, q:"What causes {2}?", a:"{1}"},
  {re:/^(.+?)\s+is\s+caused\s+by\s+(.+?)[.!?]$/i, q:"What causes {1}?", a:"{2}"},
  {re:/^(.+?)\s+consists?\s+of\s+(.+?)[.!?]$/i, q:"What does {1} consist of?", a:"{2}"},
  {re:/^(.+?)\s+is\s+responsible\s+for\s+(.+?)[.!?]$/i, q:"What is responsible for {2}?", a:"{1}"},
  {re:/^(.+?)\s+is\s+part\s+of\s+(.+?)[.!?]$/i, q:"{1} is part of what?", a:"{2}"},
  {re:/^(.+?)\s+produces?\s+(.+?)[.!?]$/i, q:"What produces {2}?", a:"{1}"},
  {re:/^(.+?)\s+occurs?\s+(?:when|during)\s+(.+?)[.!?]$/i, q:"When does {1} occur?", a:"{2}"},
  {re:/^(.+?)\s+is\s+divided\s+into\s+(.+?)[.!?]$/i, q:"What is {1} divided into?", a:"{2}"}
];
function method3(sents){
  const c=[];
  for(const s of sents){
    for(const r of REL){
      const m = s.text.match(r.re);
      if(m && !badSubject(m[1])){
        const f = x => x.replace(/\{1\}/g,m[1].trim()).replace(/\{2\}/g,m[2].trim());
        c.push({front:f(r.q), back:f(r.a), method:"relationship", src:s.text}); break;
      }
    }
  }
  return c;
}
function method4(text){
  const c=[], lines=text.split("\n");
  for(let i=0;i<lines.length;i++){
    const h = lines[i].trim();
    const isHd = /^\[HD\]/.test(h);
    if(!(isHd || (h.length>3 && h.length<80 && (/^[A-Z][A-Z\s,:\-]{4,}$/.test(h) || /^[^.!?]{3,70}:$/.test(h))))) continue;
    const hd = h.replace(/^\[HD\]\s*/,"").replace(/:$/,"").trim();
    const bullets=[];
    for(let j=i+1;j<lines.length && bullets.length<8;j++){
      const b = lines[j].trim();
      if(/^\[HD\]/.test(b)) break;
      if(/^([-•*]|\d+[.)])\s+/.test(b)) bullets.push(b.replace(/^([-•*]|\d+[.)])\s+/,""));
      else if(!b){ if(bullets.length || j>i+2) break; }
      else break;
    }
    if(bullets.length>=2) c.push({front:`List the key points of: ${hd}`, back:bullets.join("; "), method:"heading", src:hd});
  }
  return c;
}
function method5(sents){
  const c=[];
  for(const s of sents){
    if(s.text.length<20 || s.text.length>220) continue;
    const m = s.text.match(/^(.+?)\s+(is|are|was|were)\s+(.+?)[.!?]$/i);
    if(m && !badSubject(m[1]) && m[3].split(/\s+/).length>=2){
      const subj = m[1].trim().replace(/^(The|A|An)\s/, x=>x.toLowerCase());
      c.push({front:`What ${m[2].toLowerCase()} ${subj}?`, back:m[3].trim(), method:"question", src:s.text});
    }
  }
  return c;
}
function runPipeline(text){
  const sents = sentences(text);
  const tfs = buildTfIdf(sents.map(s=>s.text));
  // priority order: strongest card types first so the per-chunk cap trims the weakest (cloze) last
  return [...method4(text), ...method1(sents), ...method3(sents), ...method5(sents), ...method2(sents,tfs)];
}

// ---------- Algorithmic generator ----------
const rnd=(a,b)=>Math.floor(Math.random()*(b-a+1))+a;
const T={
 "1":()=>{const a=rnd(1,10),b=rnd(1,10);return{front:`${a} + ${b} = ?`,back:String(a+b),verify:()=>true};},
 "2":()=>{const a=rnd(2,20),b=rnd(1,a);return{front:`${a} − ${b} = ?`,back:String(a-b),verify:()=>true};},
 "3":()=>{const a=rnd(2,12),b=rnd(2,12);return{front:`${a} × ${b} = ?`,back:String(a*b),verify:()=>true};},
 "4":()=>{const a=rnd(2,12),p=rnd(2,12)*rnd(2,12),b=p/a;if(!Number.isInteger(b))return null;return{front:`${p} ÷ ${a} = ?`,back:String(b),verify:()=>b===p/a};},
 "5":()=>{const a=rnd(2,9),b=rnd(2,9),n=rnd(1,5),c=a*n+b;return{front:`Solve for x: ${a}x + ${b} = ${c}`,back:`x = ${n}`,verify:()=>(c-b)/a===n};},
 "6":()=>{const a=rnd(2,9),b=rnd(2,9),n=rnd(1,5),c=a*n+b;return{front:`Solve for x: ${a}x + ${b} = ${c}`,back:`x = ${n}`,verify:()=>(c-b)/a===n};},
 "7":()=>{const a=rnd(2,9),b=rnd(-9,9),n=rnd(-5,5),c=a*n+b,s=b>=0?"+":"−";return{front:`Solve: ${a}x ${s} ${Math.abs(b)} = ${c}`,back:`x = ${n}`,verify:()=>(c-b)/a===n};},
 "8":()=>{const r1=rnd(-6,6)||2,r2=rnd(-6,6)||3,sum=r1+r2,prod=r1*r2,s1=sum>=0?"−":"+",s2=prod>=0?"+":"−";const ck=x=>x*x-sum*x+prod;return{front:`Find the roots: x² ${s1} ${Math.abs(sum)}x ${s2} ${Math.abs(prod)} = 0`,back:`x = ${r1}, x = ${r2}`,verify:()=>Math.abs(ck(r1))<1e-9&&Math.abs(ck(r2))<1e-9};},
 "9":()=>{const a=rnd(2,9),b=rnd(2,9);return{front:`Expand: (${a}x + ${b})²`,back:`${a*a}x² + ${2*a*b}x + ${b*b}`,verify:()=>true};},
 "10":()=>{const v={0:"0",30:"½",45:"√2/2",60:"√3/2",90:"1"},k=Object.keys(v)[rnd(0,4)];return{front:`What is sin ${k}°?`,back:v[k],verify:()=>true};},
 "11":()=>{const a=rnd(2,9),n=rnd(2,4),b=rnd(1,9);return{front:`Differentiate: y = ${a}x${n>1?"^"+n:""} + ${b}`,back:`y' = ${a*n}x${n-1>1?"^"+(n-1):(n-1===1?"":"")}`,verify:()=>true};},
 "12":()=>{const a=rnd(1,5),b=rnd(1,5),c=rnd(1,5);return{front:`∫ (${a}x² + ${b}x + ${c}) dx`,back:`(${a}/3)x³ + (${b}/2)x² + ${c}x + C`,verify:()=>true};}
};
function generateAlgorithmic(grade,count=12){const g=T[String(grade)]||T["4"];const c=[];let guard=0;while(c.length<count&&guard<count*6){guard++;const x=g();if(!x)continue;if(!x.verify())continue;c.push({...x,method:"algorithmic",src:"template"});}return c;}

// ---------- Validation + dedup ----------
const norm=s=>(s||"").toLowerCase().replace(/[^a-z0-9\s]/g," ").replace(/\s+/g," ").trim();
function hash(s){ // 53-bit string hash (cyrb53) — far fewer collisions than a 32-bit hash
  let h1=0xdeadbeef,h2=0x41c6ce57;
  for(let i=0;i<s.length;i++){const ch=s.charCodeAt(i);h1=Math.imul(h1^ch,2654435761);h2=Math.imul(h2^ch,1597334677);}
  h1=Math.imul(h1^(h1>>>16),2246822507)^Math.imul(h2^(h2>>>13),3266489909);
  h2=Math.imul(h2^(h2>>>16),2246822507)^Math.imul(h1^(h1>>>13),3266489909);
  return (4294967296*(2097151&h2)+(h1>>>0)).toString(36);
}
function provenanceOk(card,ns){if(card.method==="algorithmic")return true;const b=norm(card.back);if(b.length<3)return false;return ns.includes(b)||ns.includes(b.split(" ")[0]);}
function lengthOk(c){if(!c.front||!c.back)return false;if(c.front.length<6||c.front.length>260)return false;if(c.back.length>500)return false;return true;}
function bigrams(s){const a=[];for(let i=0;i<s.length-1;i++)a.push(s.slice(i,i+2));return a;}
function diceB(A,B){if(!A.length||!B.length)return 0;const mb=new Map();B.forEach(x=>mb.set(x,(mb.get(x)||0)+1));let inter=0;A.forEach(x=>{const c=mb.get(x)||0;if(c>0){inter++;mb.set(x,c-1);}});return 2*inter/(A.length+B.length);}
function lev(a,b){const m=a.length,n=b.length;if(!m)return n;if(!n)return m;let prev=Array.from({length:n+1},(_,i)=>i);for(let i=1;i<=m;i++){const cur=[i];for(let j=1;j<=n;j++)cur[j]=Math.min(prev[j]+1,cur[j-1]+1,prev[j-1]+(a[i-1]===b[j-1]?0:1));prev=cur;}return prev[n];}
function dedupe(cards){
  const out=[];
  for(const c of cards){
    const nf=norm(c.front), nb=norm(c.back), bg=bigrams(nf);
    let dup=false;
    for(const o of out){
      if(o.nf===nf && o.nb===nb){dup=true;break;}
      if(diceB(o.bg,bg)>=0.80){dup=true;break;}
      if(o.nb===nb && lev(o.nf,nf)/Math.max(o.nf.length,nf.length,1)<0.20){dup=true;break;}
    }
    if(!dup) out.push({...c,nf,nb,bg});
  }
  return out.map(({nf,nb,bg,...rest})=>rest);
}
function validateAll(cards,src){
  const ns = norm(src);
  return cards.filter(c=>lengthOk(c)&&provenanceOk(c,ns)).map(c=>({...c,normalized_hash:hash(c.front+"|"+c.back)}));
}

// ---------- One call that turns a file (from a start unit) into cards.
// Image-only chunks have no text, so they are skipped and the next chunk is tried. ----------
async function processFrom(buf, filename, start){
  let cur = start, skipped = 0;
  while(true){
    const parsed = await convertToText(buf, filename, cur, cur + MAX_CHUNK);
    const total = parsed.total;
    const end = Math.min(cur + MAX_CHUNK, total);
    const base = { from:cur, end, total, unit:parsed.unit, format:parsed.format, warnings:parsed.warnings||[], skippedChunks:skipped };
    const text = prepareText(parsed.text);
    if(text.length >= MIN_TEXT_CHARS){
      let cards = runPipeline(text);
      cards = validateAll(cards, text).slice(0, 300);
      cards = dedupe(cards).slice(0, MAX_CARDS_PER_CHUNK);
      return { ...base, cards, hasText:true };
    }
    skipped++;
    if(end >= total || skipped > MAX_SKIP_CHUNKS) return { ...base, skippedChunks:skipped, cards:[], hasText:false };
    cur = end;
  }
}

// ---------- D1 helpers ----------
async function upsertDocument(env, doc){
  await env.DB.prepare(`INSERT INTO documents (id,uploader_id,school_id,scope,filename,subject,grade,topic,total_pages,last_processed_page,file_deleted)
    VALUES (?,?,?,?,?,?,?,?,?,?,0)
    ON CONFLICT(id) DO UPDATE SET last_processed_page=excluded.last_processed_page`)
    .bind(doc.id,doc.uploaderId,doc.schoolId,doc.scope,doc.filename,doc.subject,doc.grade,doc.topic,doc.totalPages,doc.lastProcessed).run();
}
async function markFileDeleted(env, id){
  try{ await env.DB.prepare("UPDATE documents SET file_deleted=1 WHERE id=?").bind(id).run(); }catch(e){}
}
async function insertCards(env, cards){
  if(!cards.length) return 0;
  const st = env.DB.prepare(`INSERT OR IGNORE INTO flashcards (id,document_id,owner_id,school_id,scope,subject,grade,topic,front_text,back_text,generation_method,provenance_ref,normalized_hash,approval_status) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)`);
  let saved = 0;
  for(let i=0;i<cards.length;i+=50){
    const res = await env.DB.batch(cards.slice(i,i+50).map(c=>st.bind(c.id,c.documentId,c.ownerId,c.schoolId,c.scope,c.subject,c.grade,c.topic,c.front,c.back,c.method,c.src,c.hash,"approved")));
    for(const r of res) saved += (r && r.meta && r.meta.changes) || 0;
  }
  return saved;
}
function toRows(cards, ctx){
  return cards.map(c=>({
    id:uuid(), documentId:ctx.documentId, ownerId:ctx.ownerId, schoolId:ctx.schoolId,
    scope:ctx.scope, subject:ctx.subject, grade:ctx.grade, topic:ctx.topic,
    front:c.front, back:c.back, method:c.method, src:c.src,
    hash:hash((ctx.scope==="personal" ? ctx.ownerId : ctx.scope)+"|"+c.normalized_hash)
  }));
}
async function browse(env, {subject,grade,topic,schoolName,userId}){
  const w=["approval_status='approved'"], p=[];
  w.push(`( scope='platform' OR (scope='school' AND school_id=?) OR (scope='personal' AND owner_id=?) )`);
  p.push(schoolName||"", userId||"");
  if(subject){w.push("subject=?");p.push(subject);}
  if(grade){w.push("grade=?");p.push(grade);}
  if(topic){w.push("topic=?");p.push(topic);}
  const {results}=await env.DB.prepare(`SELECT id,front_text,back_text,generation_method,scope FROM flashcards WHERE ${w.join(" AND ")} ORDER BY RANDOM() LIMIT 60`).bind(...p).all();
  return results.map(r=>({id:r.id,front:r.front_text,back:r.back_text,method:r.generation_method,scope:r.scope}));
}
async function saveProgress(env, userId, cardId, status){
  await env.DB.prepare(`INSERT INTO flashcard_progress(user_id,card_id,status,updated_at) VALUES (?,?,?,strftime('%s','now')) ON CONFLICT(user_id,card_id) DO UPDATE SET status=excluded.status,updated_at=excluded.updated_at`).bind(userId,cardId,status).run();
}
async function stats(env, userId, schoolName){
  return env.DB.prepare(`SELECT (SELECT COUNT(*) FROM flashcards WHERE scope='platform' AND approval_status='approved') platform,(SELECT COUNT(*) FROM flashcards WHERE scope='school' AND school_id=? AND approval_status='approved') school,(SELECT COUNT(*) FROM flashcards WHERE scope='personal' AND owner_id=?) personal,(SELECT COUNT(*) FROM flashcard_progress WHERE user_id=? AND status='known') mastered`).bind(schoolName||"",userId,userId).first();
}
async function purgeR2(env, r2Key){
  try{ await env.BUCKET.delete(r2Key); return true; }catch(e){ console.warn("Purge failed:", e); return false; }
}

// ---------- ROUTER ----------
export default {
  async fetch(request, env){
    const cors = corsHeaders(request);
    if(request.method==="OPTIONS") return new Response(null,{status:204,headers:cors});
    const url = new URL(request.url);
    const path = url.pathname;

    try{
      // Health
      if(path==="/"||path==="/health"||path==="/api/diagnose")
        return json({status:"OK",service:"p2p-flashcard-worker",mode:"chunking+purge",formats:["pdf","docx","pptx","txt"],d1:!!env.DB,r2:!!env.BUCKET,maxChunk:MAX_CHUNK},200,cors);

      // Browse
      if(path==="/api/flashcards" && request.method==="GET"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"},401,cors);
        const cards = await browse(env,{subject:url.searchParams.get("subject")||"",grade:url.searchParams.get("grade")||"",topic:url.searchParams.get("topic")||"",schoolName:u.school_name||"",userId:u.user_id});
        return json({success:true,cards},200,cors);
      }

      // Algorithmic generate
      if(path==="/api/flashcards/generate" && request.method==="POST"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"},401,cors);
        const {grade,count=12} = await request.json();
        if(!grade) return json({error:"grade required"},400,cors);
        return json({success:true,cards:generateAlgorithmic(grade,Math.min(Number(count)||12,60))},200,cors);
      }

      // UPLOAD — first chunk
      if(path==="/api/flashcards/upload" && request.method==="POST"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"},401,cors);
        const fd = await request.formData();
        const file = fd.get("file");
        const subject = (fd.get("subject")||"General").trim();
        const grade = (fd.get("grade")||"").trim();
        const topic = (fd.get("topic")||"General").trim();
        const scope = ["platform","school","personal"].includes(fd.get("scope")) ? fd.get("scope") : "personal";
        if(!file || typeof file==="string") return json({error:"No file"},400,cors);

        const buf = await file.arrayBuffer();
        if(buf.byteLength > MAX_FILE_BYTES) return json({error:"File too large (max 12MB)"},413,cors);

        let r;
        try{ r = await processFrom(buf, file.name, 0); }
        catch(e){ return json({error:e.message},422,cors); }

        const finished = r.end >= r.total;
        if(!r.cards.length && finished){
          return json({error: r.hasText
            ? "Text was found, but no flashcard-worthy sentences could be built from it. Try notes with full sentences, definitions or bullet lists."
            : "No readable text found. This file looks like images only (e.g. scanned pages). Images are skipped — upload a file that contains real text."},422,cors);
        }

        const docId = uuid();
        const r2Key = tempKey(scope, u.user_id, docId, file.name);
        if(!finished){
          try{ await env.BUCKET.put(r2Key, buf, { httpMetadata:{ contentType: file.type||"application/octet-stream" } }); }
          catch(e){ return json({error:"Temporary storage failed: "+(e.message||e)},500,cors); }
        }

        await upsertDocument(env, {
          id: docId, uploaderId: u.user_id, schoolId: u.school_name||null,
          scope, filename: file.name, subject, grade: grade||null, topic,
          totalPages: r.total, lastProcessed: r.end
        });
        const rows = toRows(r.cards, {documentId:docId, ownerId:u.user_id, schoolId:u.school_name||null, scope, subject, grade:grade||0, topic});
        const saved = await insertCards(env, rows);
        if(finished) await markFileDeleted(env, docId);

        const unit = r.unit;
        let message;
        if(finished) message = "Document fully processed. Your original file was not kept.";
        else if(!r.cards.length) message = `No readable text in ${unit}s 1-${r.end} (images are skipped). Click 'Continue' for more.`;
        else if(r.skippedChunks) message = `Image-only ${unit}s were skipped. Processed up to ${unit} ${r.end}. Click 'Continue' for more.`;
        else message = `Chunk 1 complete (${r.end} ${unit}s). Click 'Continue' for more.`;

        return json({
          success:true, documentId:docId, format:r.format, unit,
          totalPages:r.total, lastProcessed:r.end,
          generated:r.cards.length, saved,
          warnings:r.warnings, finished,
          cards: rows.slice(0,150).map(x=>({id:x.id,front:x.front,back:x.back,method:x.method})),
          message
        },201,cors);
      }

      // CONTINUE — next chunk
      if(path==="/api/flashcards/continue" && request.method==="POST"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"},401,cors);
        const { document_id } = await request.json();
        const doc = await env.DB.prepare("SELECT * FROM documents WHERE id=? AND uploader_id=?").bind(document_id, u.user_id).first();
        if(!doc) return json({error:"Document not found"},404,cors);
        if(doc.last_processed_page >= doc.total_pages) return json({error:"Already finished"},400,cors);

        const r2Key = tempKey(doc.scope, doc.uploader_id, document_id, doc.filename);
        const obj = await env.BUCKET.get(r2Key);
        if(!obj) return json({error:"File expired from temporary storage. Please re-upload."},410,cors);
        const buf = await obj.arrayBuffer();

        let r;
        try{ r = await processFrom(buf, doc.filename, doc.last_processed_page); }
        catch(e){ return json({error:"Could not read next chunk: "+e.message},422,cors); }

        const finished = r.end >= r.total;
        const rows = toRows(r.cards, {documentId:document_id, ownerId:u.user_id, schoolId:doc.school_id||null, scope:doc.scope, subject:doc.subject, grade:doc.grade||0, topic:doc.topic});
        const saved = await insertCards(env, rows);

        await env.DB.prepare("UPDATE documents SET last_processed_page=? WHERE id=?").bind(r.end, document_id).run();
        if(finished){ await purgeR2(env, r2Key); await markFileDeleted(env, document_id); }

        const unit = r.unit;
        let message;
        if(finished) message = "All pages processed. Your original file has been deleted.";
        else if(!r.cards.length) message = `No readable text in ${unit}s ${r.from+1}-${r.end} (images skipped). Click 'Continue' for more.`;
        else message = `Processed ${unit}s ${r.from+1}-${r.end}. Click 'Continue' for more.`;

        return json({
          success:true, documentId:document_id, unit,
          generated:r.cards.length, saved,
          lastProcessed:r.end, totalPages:r.total,
          finished, skipped:!r.cards.length,
          cards: rows.slice(0,150).map(x=>({id:x.id,front:x.front,back:x.back,method:x.method})),
          message
        },200,cors);
      }

      // Progress
      if(path==="/api/flashcards/progress" && request.method==="POST"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"},401,cors);
        const {cardId,status} = await request.json();
        if(!cardId || !["known","again"].includes(status)) return json({error:"bad payload"},400,cors);
        await saveProgress(env, u.user_id, cardId, status);
        return json({success:true},200,cors);
      }

      // Stats
      if(path==="/api/flashcards/stats" && request.method==="GET"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"},401,cors);
        return json({success:true, stats: await stats(env, u.user_id, u.school_name||"")},200,cors);
      }

      // Delete personal card
      if(path.startsWith("/api/flashcards/") && request.method==="DELETE"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"},401,cors);
        const id = path.split("/").pop();
        await env.DB.prepare("DELETE FROM flashcards WHERE id=? AND owner_id=? AND scope='personal'").bind(id, u.user_id).run();
        return json({success:true},200,cors);
      }

      return json({error:"Endpoint not found",path},404,cors);
    }catch(err){
      console.error("worker error:", err);
      return json({error:"Internal error",debug:String(err.message||err)},500,cors);
    }
  }
};
