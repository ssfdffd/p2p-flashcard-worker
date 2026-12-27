// ============================================================
// PEER-2-Peer PRO | Flashcard Worker — 7-Method Pipeline
// Parses [DEF:], [LIST:], [RULE:], [FORMULA:], [VARS:], etc.
// Generates flashcards AND practice questions from documents
// ============================================================

const ALLOWED = new Set([
  "https://peer-2-peer.co.za","https://www.peer-2-peer.co.za",
  "https://ssfdffd.github.io","http://localhost:5500","http://127.0.0.1:5500"
]);

const MAX_CHUNK = 18;
const MAX_FILE_BYTES = 12 * 1024 * 1024;
const MIN_TEXT_CHARS = 80;
const MAX_SKIP_CHUNKS = 3;
const TXT_PAGE_CHARS = 3000;
const DOCX_PARAS_PER_PAGE = 25;

// Every approved card is searchable; only grade, subject and topic narrow the results.
const VISIBLE = `approval_status='approved'`;

function cors(request){
  const o = request.headers.get("Origin");
  const h = {"Access-Control-Allow-Methods":"GET, POST, PUT, DELETE, OPTIONS",
    "Access-Control-Allow-Headers":"Content-Type, X-Session-Email, X-Session-Id",
    "Access-Control-Max-Age":"86400","Vary":"Origin"};
  if(o && ALLOWED.has(o)) h["Access-Control-Allow-Origin"]=o;
  return h;
}
const json = (d,s,c) => new Response(JSON.stringify(d), {status:s, headers:{...c,"Content-Type":"application/json"}});
const uuid = () => crypto.randomUUID ? crypto.randomUUID() : 'fc-'+Date.now().toString(36)+Math.random().toString(36).slice(2,10);
const extOf = n => ((String(n||"").split('.').pop())||'bin').toLowerCase();
const tempKey = (scope,uid,id,name) => `flashcards/temp/${scope}/${uid}/${id}.${extOf(name)}`;

async function requireSession(request, env){
  const email=(request.headers.get("X-Session-Email")||"").trim().toLowerCase();
  const sid=parseInt(request.headers.get("X-Session-Id"),10);
  if(!email||!Number.isFinite(sid)) return null;
  try{
    return await env.DB.prepare(`
      SELECT u.id AS user_id, u.email, u.user_type, u.unique_id,
             (SELECT school_name FROM students WHERE user_id=u.id) AS school_name
      FROM user_sessions s JOIN users u ON u.id=s.user_id
      WHERE s.id=? AND s.logout_time IS NULL AND LOWER(u.email)=? LIMIT 1`)
      .bind(sid,email).first();
  }catch(e){ return null; }
}

// ---------- Binary helpers ----------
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
const memo = new WeakMap();
const memoFor = buf => { let m = memo.get(buf); if(!m){ m = {}; memo.set(buf,m); } return m; };

// ---------- ZIP reader ----------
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
  if(!idx['word/document.xml']) throw new Error("DOCX missing word/document.xml");
  const xml = utf8(await zipRead(d, idx['word/document.xml']));
  const paras = [];
  for(const pm of xml.matchAll(/<w:p[ >][\s\S]*?<\/w:p>/g)){
    const p = pm[0];
    const isHeading = /<w:pStyle w:val="(Heading\d|Title|Subtitle)"/i.test(p);
    const isList = /<w:numPr>/.test(p) || /<w:pStyle w:val="List(Paragraph|Bullet|Number)[^"]*"/i.test(p);
    let text = '';
    for(const t of p.matchAll(/<w:t(?:\s[^>]*)?>([\s\S]*?)<\/w:t>|<w:tab\/>|<w:br\/>/g)) text += (t[1]!==undefined ? t[1] : ' ');
    text = decodeXml(text).replace(/\s+/g,' ').trim();
    if(text) paras.push({text,isHeading,isList});
  }
  return (m.docx = paras);
}

// ---------- PPTX extractor ----------
async function extractPptxText(buffer, d, idx, start, end){
  const num = k => parseInt(k.match(/\d+/)[0], 10);
  const keys = Object.keys(idx)
    .filter(k => /^ppt\/slides\/slide\d+\.xml$/.test(k))
    .sort((a,b) => num(a) - num(b));
  const slides = [];
  for(const k of keys.slice(start, end)){
    const xml = utf8(await zipRead(d, idx[k]));
    let title = '', body = [];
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
      else body.push(...(lines.length>=2 ? lines.map(l=>/^\[/.test(l) ? l : '- '+l) : lines));
    }
    const parts = [];
    if(title) parts.push('[HD] '+title);
    parts.push(...body);
    if(parts.length) slides.push(parts.join('\n'));
  }
  return { text: slides.join('\n\n'), total: keys.length, unit: 'slide' };
}

// ---------- PDF extractor ----------
async function extractPdfText(buffer, start, end){
  const s = latin1(new Uint8Array(buffer));
  const unesc = t => t.slice(1,-1).replace(/\\([nrt])/g,' ').replace(/\\([0-7]{1,3})/g,(m,o)=>String.fromCharCode(parseInt(o,8))).replace(/\\(.)/g,'$1');
  const token = /\[((?:\((?:\\.|[^\\)])*\)|[^\]])*)\]\s*TJ|(\((?:\\.|[^\\)])*\))\s*(?:Tj|')|-?[\d.]+\s+(-?[\d.]+)\s+T[dD]|T\*|ET/g;
  let out = '';
  for(const st of s.matchAll(/stream\r?\n([\s\S]*?)\r?\nendstream/g)){
    const raw = Uint8Array.from(st[1], ch => ch.charCodeAt(0));
    const inflated = await inflateSafe(raw, 'deflate');
    const body = inflated ? latin1(inflated) : st[1];
    for(const m of body.matchAll(token)){
      if(m[1] !== undefined) out += (m[1].match(/\((?:\\.|[^\\)])*\)/g) || []).map(unesc).join('');
      else if(m[2]) out += unesc(m[2]);
      else if(m[3] !== undefined && Number(m[3]) === 0) out += ' ';
      else out += '\n';
    }
  }
  out = out.replace(/[ \t]+/g,' ').replace(/\n\s*\n+/g,'\n').trim();
  return { text: out.slice(start*TXT_PAGE_CHARS, end*TXT_PAGE_CHARS), total: Math.max(1, Math.ceil(out.length/TXT_PAGE_CHARS)), unit:'page' };
}

// ---------- Single converter dispatcher ----------
async function convertToText(buffer, filename, start, end){
  const d = new Uint8Array(buffer);
  const warnings = [];
  const isZip = d[0]===0x50 && d[1]===0x4b && d[2]===0x03 && d[3]===0x04;
  const isPdf = d[0]===0x25 && d[1]===0x50 && d[2]===0x44 && d[3]===0x46;
  const isOle = d[0]===0xd0 && d[1]===0xcf && d[2]===0x11 && d[3]===0xe0;
  const ext = extOf(filename);

  if(isOle) throw new Error("Legacy .doc/.ppt files aren't supported. Save as .docx or .pptx and re-upload.");

  if(isZip){
    const m = memoFor(buffer);
    const idx = m.zip || (m.zip = zipIndex(d));
    if(idx['word/document.xml']){
      const paras = await docxParagraphs(buffer, d, idx);
      const chunk = paras.slice(start*DOCX_PARAS_PER_PAGE, end*DOCX_PARAS_PER_PAGE);
      const text = chunk.map(p => p.isHeading ? '\n\n[HD] '+p.text : (p.isList && !/^\[/.test(p.text) ? '- '+p.text : p.text)).join('\n');
      return { text, total: Math.ceil(paras.length/DOCX_PARAS_PER_PAGE), unit:'page', format:'docx', warnings };
    }
    if(Object.keys(idx).some(k => /^ppt\/slides\/slide\d+\.xml$/.test(k))){
      const r = await extractPptxText(buffer, d, idx, start, end);
      return { ...r, format:'pptx', warnings };
    }
    throw new Error("Unrecognised ZIP-based file. Upload PDF, DOCX, PPTX or TXT.");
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
  const freq = {};
  lines.forEach(l=>{ if(l.length>2 && l.length<60 && !/^(\[|- )/.test(l)) freq[l]=(freq[l]||0)+1; });
  lines = lines.filter(l => !(freq[l] >= 4));
  return lines.join("\n").trim();
}

// ============================================================
// 7-METHOD PIPELINE
// ============================================================

const RULE_TAG  = /^(?:[-•]\s+)?\[RULE\s*:/i;
const FTAG      = /^(?:[-•]\s+)?\[(TYPE|FORMULA|RESULT|VARS|SOLVE_FOR|UNIT|CONSTRAINT)\s*:/i;
const THEORY_RE = /^(?:[-•]\s+)?\[(DEF|LIST|TYPES|REASON|TIMELINE|COMPARE|DIAGRAM|MNEMONIC)\s*:\s*([^\]]+?)\s*\]\s*(.*)$/i;
const BULLET_RE = /^([-•*]|\d+[.)])\s+(.*)$/;
const cleanLine = l => l.trim().replace(/^[-•]\s+(?=\[)/,'');

const lcArt = s => s.replace(/^(The|A|An)\s/, m=>m.toLowerCase());
const aOrAn = w => /^[aeiou]/i.test(w) ? 'an' : 'a';
const singular = w => /ies$/i.test(w) ? w.replace(/ies$/i,'y') : /(sses|ches|shes|xes)$/i.test(w) ? w.replace(/es$/i,'') : (/s$/i.test(w) && !/(ss|us|is)$/i.test(w)) ? w.replace(/s$/i,'') : w;
const verbBase = v => /ies$/i.test(v) ? v.replace(/ies$/i,'y') : /(sses|shes|ches|xes|zes|oes)$/i.test(v) ? v.replace(/es$/i,'') : v.replace(/s$/i,'');

function whyQuestion(eff){
  const e = eff.trim().replace(/[.?!]+$/,'');
  let m = e.match(/^(.+?)\s+(is|are|was|were|can|will|must|should|could|would)\s+(.+)$/i);
  if(m) return `Why ${m[2].toLowerCase()} ${lcArt(m[1])} ${m[3]}?`;
  m = e.match(/^(.+?)\s+(has|have)\s+(.+)$/i);
  if(m) return `Why ${/^has$/i.test(m[2]) ? 'does' : 'do'} ${lcArt(m[1])} have ${m[3]}?`;
  const w = e.split(/\s+/);
  if(/^(the|a|an|this|that)$/i.test(w[0])){
    for(let i=2;i<Math.min(w.length-1,5);i++){
      if(/^[a-z]{3,}s$/i.test(w[i]) && !/(ss|us|is)$/i.test(w[i])){
        const subj = lcArt(w.slice(0,i).join(' '));
        return `Why does ${subj} ${verbBase(w[i])}${w.length>i+1 ? ' '+w.slice(i+1).join(' ') : ''}?`;
      }
    }
  }
  return `Explain why: ${e}.`;
}
function whenQuestion(event){
  const ev = event.trim();
  const verbish = ev.split(/\s+/).slice(1).some(x=>/^[a-z]+ed$/.test(x) || /^(was|were|began|ended|took|held|became|won|lost)$/i.test(x));
  return verbish ? `When did the following happen: ${ev}?` : `When did ${lcArt(ev)} occur?`;
}
function takeBullets(lines, i){
  const items = []; let j = i+1, blanks = 0;
  while(j<lines.length){
    const l = lines[j].trim();
    if(!l){ if(items.length || ++blanks>2) break; j++; continue; }
    const m = l.match(BULLET_RE);
    if(m && !/^\[/.test(m[2])){ items.push(m[2].trim()); j++; } else break;
  }
  return { items, next:j };
}
function takeText(lines, i, inline, onlyIfEmpty){
  let text = inline.trim(), j = i+1, n = 0;
  while(j<lines.length && n<2){
    if(text && (onlyIfEmpty || /[.!?]$/.test(text))) break;
    const l = lines[j].trim();
    if(!l || /^\[/.test(l) || BULLET_RE.test(l)) break;
    text += (text?' ':'')+l; j++; n++;
  }
  return { text, next:j };
}

function extractStructured(text){
  const lines = text.split('\n'), rest = [], cards = [], questions = [], warnings = [], templates = [];
  const add = (f,b,src, method='theory') => {
    if(f && b) {
      cards.push({ front:f.trim(), back:b.trim(), method, src, exact:true });
      // Also create a practice question if answer is short enough
      if(b.trim().split(/\s+/).length <= 12 && !/_____/.test(f)){
        questions.push({ front:f.trim(), answer:b.trim(), kind:"text", source:"theory", method });
      }
    }
  };

  for(let i=0;i<lines.length;i++){
    const line = cleanLine(lines[i]);

    if(RULE_TAG.test(line)){
      const tags = {};
      const absorb = l => { for(const m of l.matchAll(/\[(\w+)\s*:\s*([^\]]*)\]/g)) tags[m[1].toUpperCase()] = m[2].trim(); };
      absorb(line);
      let j = i+1;
      while(j<lines.length){
        const l = cleanLine(lines[j]);
        if(!l){ let k=j+1; while(k<lines.length && !cleanLine(lines[k])) k++;
                if(k<lines.length && FTAG.test(cleanLine(lines[k]))){ j=k; continue; } break; }
        if(FTAG.test(l)){ absorb(l); j++; } else break;
      }
      templates.push(tags); i = j-1; continue;
    }
    if(FTAG.test(line)) continue;

    const m = line.match(THEORY_RE);
    if(!m){ rest.push(lines[i]); continue; }
    const tag = m[1].toUpperCase(), name = m[2].trim(), inline = m[3] || '';
    const src = `[${tag}: ${name}]`;

    if(tag==='LIST'){
      const {items,next} = takeBullets(lines,i); i = next-1;
      if(items.length>=2){
        add(`List the key points of: ${name}`, items.join('; '), src);
        questions.push({ front:`List the key points of: ${name}`, answer:items.join('; '), kind:"text", source:"theory" });
      }
    }
    else if(tag==='TYPES'){
      const {items,next} = takeBullets(lines,i); i = next-1;
      if(items.length<2){ warnings.push(`[TYPES: ${name}] needs at least two bullet points underneath it.`); continue; }
      const cm = name.match(/^(?:types?|kinds?|categories|classes|forms)\s+of\s+(.+)$/i);
      const group = cm ? cm[1].trim() : null, noun = group ? singular(group).toLowerCase() : null;
      const names = [];
      for(const it of items){
        const km = it.match(/^([^:]{1,60}):\s*(.+)$/);
        if(km){
          names.push(km[1].trim());
          add(noun ? `What is ${aOrAn(km[1])} ${km[1].trim()} ${noun}?` : `In "${name}", what is ${km[1].trim()}?`, km[2], src);
          questions.push({ front:`What is ${km[1].trim()}?`, answer:km[2].trim(), kind:"text", source:"theory" });
        } else names.push(it);
      }
      add(group ? `List the types of ${group.toLowerCase()}.` : `List the types in: ${name}`, names.join('; '), src);
    }
    else if(tag==='DEF'){
      const {text:t,next} = takeText(lines,i,inline,false); i = next-1;
      if(!t){ warnings.push(`[DEF: ${name}] has no definition text after it.`); continue; }
      add(`What is ${name}?`, t, src);
      add(`Define ${name}.`, t, src);
      questions.push({ front:`Define ${name}.`, answer:t, kind:"text", source:"theory" });
    }
    else if(tag==='REASON'){
      const {text:t,next} = takeText(lines,i,inline,false); i = next-1;
      if(!t){ warnings.push(`[REASON: ${name}] has no explanation text after it.`); continue; }
      add(whyQuestion(name), t, src);
      questions.push({ front:whyQuestion(name), answer:t, kind:"text", source:"theory" });
    }
    else if(tag==='TIMELINE'){
      const {text:t,next} = takeText(lines,i,inline,true); i = next-1;
      if(!t){ warnings.push(`[TIMELINE: ${name}] has no date after it.`); continue; }
      add(whenQuestion(name), t, src);
      add(`What happened on ${t.replace(/[.]+$/,'')}?`, name, src);
      questions.push({ front:whenQuestion(name), answer:t, kind:"text", source:"theory" });
    }
    else if(tag==='COMPARE'){
      const {text:t,next} = takeText(lines,i,inline,false); i = next-1;
      if(!t){ warnings.push(`[COMPARE: ${name}] has no comparison text after it.`); continue; }
      const parts = name.split(/\s+(?:vs\.?|versus)\s+/i);
      add(parts.length===2 ? `Compare ${parts[0].trim()} and ${parts[1].trim()}.` : `Compare: ${name}`, t, src);
      questions.push({ front:`Compare: ${name}`, answer:t, kind:"text", source:"theory" });
    }
    else if(tag==='DIAGRAM'){
      const {text:t,next} = takeText(lines,i,inline,false); i = next-1;
      if(!t){ warnings.push(`[DIAGRAM: ${name}] has no description after it.`); continue; }
      add(`What does the ${name} diagram show?`, t, src);
      questions.push({ front:`What does the ${name} diagram show?`, answer:t, kind:"text", source:"theory" });
    }
    else if(tag==='MNEMONIC'){
      const {text:t,next} = takeText(lines,i,inline,false); i = next-1;
      if(!t){ warnings.push(`[MNEMONIC: ${name}] has no explanation after it.`); continue; }
      add(`What does the mnemonic "${name}" stand for?`, t, src);
      questions.push({ front:`What does the mnemonic "${name}" stand for?`, answer:t, kind:"text", source:"theory" });
    }
  }

  // Process formula templates (Method 6)
  for(const tags of templates){
    const formulaCards = processFormulaTemplate(tags);
    cards.push(...formulaCards.cards);
    questions.push(...formulaCards.questions);
  }

  return { cards, questions, rest: rest.join('\n'), warnings };
}

// ---------- Method 6: Formula Engine ----------
function processFormulaTemplate(tags){
  const cards = [], questions = [];
  const label = (tags.RULE||'').trim() || 'Formula';
  const type = (tags.TYPE||'standard').trim().toLowerCase();
  const formula = tags.FORMULA || '';
  const varsStr = tags.VARS || '';
  const solveFor = (tags.SOLVE_FOR||'').split(',').map(s=>s.trim()).filter(Boolean);
  const unit = (tags.UNIT||'').trim();

  if(!formula || !varsStr) return { cards, questions };

  // Parse vars: m(2,50,kg), a(1,20,m/s²)
  const vars = [];
  const re = /([A-Za-z_]\w*)\s*\(\s*(-?\d+(?:\.\d+)?)\s*,\s*(-?\d+(?:\.\d+)?)\s*(?:,\s*([^)]*))?\)/g;
  for(const m of varsStr.matchAll(re)){
    let min=parseFloat(m[2]), max=parseFloat(m[3]);
    if(min>max) [min,max]=[max,min];
    vars.push({name:m[1], min, max, unit:(m[4]||'').trim()});
  }
  if(!vars.length) return { cards, questions };

  const known = new Set(vars.map(v=>v.name));

  // Generate 5 variations
  for(let i=0; i<5; i++){
    const vals = {};
    for(const v of vars){
      vals[v.name] = v.unit ? Math.floor(Math.random()*(v.max-v.min+1))+v.min : Math.floor(Math.random()*(v.max-v.min+1))+v.min;
    }

    let front, back;
    if(type === 'fraction'){
      const resultFormula = tags.RESULT || formula;
      front = `${label}: Calculate ${formula.replace(/\b([a-z])\b/g, m => vals[m] !== undefined ? vals[m] : m)}`;
      try {
        const answer = evaluateFormula(resultFormula, vals);
        back = answer !== null ? String(answer) : 'Cannot compute';
      } catch(e) { back = 'Cannot compute'; }
    } else if(type === 'calculus_deriv'){
      const a = vals.a || 2, n = vals.n || 2;
      front = `${label}: Differentiate y = ${a}x^${n}`;
      back = `y' = ${a*n}x^${n-1}`;
    } else {
      // Standard formula with twist
      const targetVar = solveFor.length > 0 ? solveFor[Math.floor(Math.random()*solveFor.length)] : vars[0].name;
      const resultName = formula.split('=')[0]?.trim() || targetVar;
      const result = evaluateFormula(formula.includes('=') ? formula.split('=')[1].trim() : formula, vals);
      if(result === null) continue;

      if(targetVar === resultName || !known.has(targetVar)){
        const knowns = vars.map(v=>`${v.name} = ${vals[v.name]}${v.unit ? ' '+v.unit : ''}`).join(', ');
        front = `${label}: Calculate ${resultName} if ${knowns}.`;
        back = `${result}${unit ? ' '+unit : ''}`;
      } else {
        const target = vars.find(v=>v.name===targetVar);
        const knowns = [`${resultName} = ${result}${unit ? ' '+unit : ''}`, ...vars.filter(v=>v.name!==targetVar).map(v=>`${v.name} = ${vals[v.name]}${v.unit ? ' '+v.unit : ''}`)];
        front = `${label}: Given ${knowns.join(', ')}, calculate ${targetVar}.`;
        back = `${vals[targetVar]}${target.unit ? ' '+target.unit : ''}`;
      }
    }

    if(front && back){
      cards.push({ front, back, method:'formula', src:label, exact:true });
      questions.push({ front, answer:back, kind: back.match(/^\d/) ? "numeric" : "text", source:"formula" });
    }
  }

  return { cards, questions };
}

function evaluateFormula(expr, vals){
  let e = expr;
  for(const [k,v] of Object.entries(vals)){
    e = e.replace(new RegExp(`\\b${k}\\b`,'g'), String(v));
  }
  // Safe eval for simple math
  try {
    // Replace ^ with ** for JS
    e = e.replace(/\^/g, '**');
    // Only allow numbers, operators, parens, Math functions
    if(/[^0-9+\-*/().\s\*Math]/.test(e)) return null;
    const result = Function('"use strict"; return (' + e + ')')();
    if(typeof result !== 'number' || !isFinite(result)) return null;
    return Math.round(result * 100) / 100;
  } catch(e) { return null; }
}

// ---------- Methods 1-5 (Natural Language) ----------
function sentences(text){
  const out = [];
  for(let line of text.split('\n')){
    line = line.trim();
    if(!line || /^\[/.test(line)) continue;
    line = line.replace(/^[-•*]\s+/,'').replace(/^\d+[.)]\s+/,'');
    if(!/[.!?:;]$/.test(line)){
      if(line.split(/\s+/).length < 5) continue;
      line += '.';
    }
    for(const s of line.split(/(?<=[.!?])\s+(?=[A-Z0-9"'(])/)){
      const t = s.trim();
      if(t.length>=15 && t.length<=400 && t.split(/\s+/).length>=4) out.push({text:t});
    }
  }
  return out;
}

const badSubject = s => { const t = s.trim();
  return /^(it|this|that|these|those|they|he|she|there|we|you|i|which|who|however|also)\b/i.test(t)
      || t.split(/\s+/).length > 7
      || /\b(when|if|because|that|which|while|although|where|whereas|since|unless|than)\b/i.test(t); };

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
        c.push({front:`What is ${m[1].trim()}?`, back:m[2].trim(), method:"regex", src:s.text});
        break;
      }
    }
  }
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
        const f = x => x.replace(/\{1\}/g, m[1].trim()).replace(/\{2\}/g, m[2].trim());
        c.push({front:f(r.q), back:f(r.a), method:"relationship", src:s.text});
        break;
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
    if(!(isHd || (h.length>3 && h.length<80 && (/^[A-Z][A-Z\s,:\-]{4,}$/.test(h) || /^[^.!?\[]{3,70}:$/.test(h))))) continue;
    const hd = h.replace(/^\[HD\]\s*/,"").replace(/:$/,"").trim();
    const bullets=[];
    for(let j=i+1;j<lines.length && bullets.length<8;j++){
      const b = lines[j].trim();
      if(/^\[HD\]/.test(b)) break;
      if(/^([-•*]|\d+[.)])\s+/.test(b)) bullets.push(b.replace(/^([-•*]|\d+[.)])\s+/,""));
      else if(!b){ if(bullets.length || j>i+2) break; }
      else break;
    }
    if(bullets.length>=2){
      c.push({front:`List the key points of: ${hd}`, back:bullets.join("; "), method:"heading", src:hd});
    }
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
  return [...method4(text), ...method1(sents), ...method3(sents), ...method5(sents)];
}

// ---------- Processing with chunking ----------
async function processFrom(buf, filename, start){
  let cur = start, skipped = 0;
  while(true){
    const parsed = await convertToText(buf, filename, cur, cur + MAX_CHUNK);
    const total = parsed.total;
    const end = Math.min(cur + MAX_CHUNK, total);
    const base = { from: cur, end, total, unit: parsed.unit, format: parsed.format, warnings: parsed.warnings || [], skippedChunks: skipped };
    const text = prepareText(parsed.text);
    if(text.length >= MIN_TEXT_CHARS){
      const structured = extractStructured(text);
      const autoCards = runPipeline(structured.rest);
      const cards = [...structured.cards, ...autoCards].slice(0, 300);
      const questions = [...structured.questions];
      for(const c of autoCards){
        if(c.back && c.back.split(/\s+/).length <= 12){
          questions.push({ front:c.front, answer:c.back, kind:"text", source:"auto", method:c.method });
        }
      }
      return { ...base, cards, questions: questions.slice(0, 200), hasText: true, warnings: [...(structured.warnings||[]), ...(parsed.warnings||[])] };
    }
    skipped++;
    if(end >= total || skipped > MAX_SKIP_CHUNKS) return { ...base, skippedChunks: skipped, cards: [], questions: [], hasText: false };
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
  for(let i = 0; i < cards.length; i += 50){
    const res = await env.DB.batch(cards.slice(i, i + 50).map(c => st.bind(c.id, c.documentId, c.ownerId, c.schoolId, c.scope, c.subject, c.grade, c.topic, c.front, c.back, c.method, c.src || '', c.hash || '', "approved")));
    for(const r of res) saved += (r && r.meta && r.meta.changes) || 0;
  }
  return saved;
}
async function insertQuestions(env, questions){
  if(!questions.length) return 0;
  const st = env.DB.prepare(`INSERT OR IGNORE INTO practice_questions (id,subject,grade,topic,question_text,question_type,correct_answer,difficulty,created_by) VALUES (?,?,?,?,?,?,?,?,?)`);
  let saved = 0;
  for(let i = 0; i < questions.length; i += 50){
    const res = await env.DB.batch(questions.slice(i, i + 50).map(q => st.bind(q.id, q.subject||'General', q.grade||7, q.topic||'General', q.front, q.kind==='numeric'?'mcq':'short_answer', q.answer, 'medium', q.createdBy||'system')));
    for(const r of res) saved += (r && r.meta && r.meta.changes) || 0;
  }
  return saved;
}
function toRows(cards, ctx){
  return cards.map(c => ({
    id: uuid(),
    documentId: ctx.documentId,
    ownerId: ctx.ownerId,
    schoolId: ctx.schoolId,
    scope: ctx.scope,
    subject: ctx.subject,
    grade: ctx.grade,
    topic: ctx.topic,
    front: c.front,
    back: c.back,
    method: c.method,
    src: c.src,
    hash: c.front.toLowerCase().replace(/[^a-z0-9]/g,' ').trim().split(/\s+/).slice(0,5).join(' ')
  }));
}
function toQuestionRows(questions, ctx){
  return questions.map(q => ({
    id: uuid(),
    subject: ctx.subject,
    grade: ctx.grade,
    topic: ctx.topic,
    front: q.front,
    answer: q.answer,
    kind: q.kind || "text",
    source: q.source || "auto",
    createdBy: ctx.ownerId
  }));
}
async function browse(env, {subject,grade,topic,schoolName,userId}){
  const w=[VISIBLE], p=[];
  if(grade){ w.push("grade=?"); p.push(parseInt(grade,10)); }
  if(subject){ w.push("LOWER(TRIM(subject))=LOWER(TRIM(?))"); p.push(subject); }
  if(topic){ w.push("LOWER(TRIM(topic))=LOWER(TRIM(?))"); p.push(topic); }
  const order = (grade||subject||topic) ? "RANDOM()" : "rowid DESC";
  const {results} = await env.DB.prepare(`SELECT id,front_text,back_text,generation_method FROM flashcards WHERE ${w.join(" AND ")} ORDER BY ${order} LIMIT 60`).bind(...p).all();
  return results.map(r=>({id:r.id, front:r.front_text, back:r.back_text, method:r.generation_method}));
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

// ============================================================
// PRACTICE QUESTION ENGINE
// ============================================================

// ---------- Answer normalization + comparison ----------
function normAnswer(s){
  return String(s == null ? "" : s)
    .trim().toLowerCase()
    .replace(/[\u2212–—]/g, "-")
    .replace(/[×·⋅]/g, "*")
    .replace(/÷/g, "/")
    .replace(/π/g, "pi")
    .replace(/√/g, "sqrt")
    .replace(/²/g, "^2").replace(/³/g, "^3")
    .replace(/\s+/g, " ");
}

function tryNumeric(s){
  const t = normAnswer(s).replace(/,/g, ".").replace(/\s+/g, "");
  if(!t) return null;
  if(/^-?\d+(\.\d+)?$/.test(t)) return parseFloat(t);
  const fm = t.match(/^(-?\d+(?:\.\d+)?)\/(-?\d+(?:\.\d+)?)$/);
  if(fm){
    const a = parseFloat(fm[1]), b = parseFloat(fm[2]);
    if(b === 0) return null;
    return a / b;
  }
  const pm = t.match(/^(-?\d+(?:\.\d+)?)%$/);
  if(pm) return parseFloat(pm[1]) / 100;
  return null;
}

function answersMatch(expected, given){
  const eN = tryNumeric(expected), gN = tryNumeric(given);
  if(eN !== null && gN !== null){
    const tol = 1e-6 * Math.max(1, Math.abs(eN));
    return Math.abs(eN - gN) <= tol;
  }
  const e = normAnswer(expected), g = normAnswer(given);
  if(!g) return false;
  if(e === g) return true;
  const eNum = tryNumeric(e.replace(/[a-zA-Z°%²³/]+$/,"").trim());
  const gNum = tryNumeric(g.replace(/[a-zA-Z°%²³/]+$/,"").trim());
  if(eNum !== null && gNum !== null){
    return Math.abs(eNum - gNum) <= 1e-6 * Math.max(1, Math.abs(eNum));
  }
  if(e.length >= 4 && g.length >= 4){
    const dist = levDist(e, g);
    return dist / Math.max(e.length, g.length) <= 0.15;
  }
  return false;
}
function levDist(a, b){
  const la = a.length, lb = b.length;
  if(!la) return lb; if(!lb) return la;
  let prev = Array.from({length: lb+1}, (_,i)=>i), cur = new Array(lb+1);
  for(let i=1;i<=la;i++){
    cur[0] = i;
    for(let j=1;j<=lb;j++){
      const c = a[i-1] === b[j-1] ? 0 : 1;
      cur[j] = Math.min(prev[j]+1, cur[j-1]+1, prev[j-1]+c);
    }
    [prev, cur] = [cur, prev];
  }
  return prev[lb];
}

// ---------- Math practice question generator ----------
const rnd=(a,b)=>Math.floor(Math.random()*(b-a+1))+a;
const q = (front, answer, kind, hint) => ({ front, answer, kind, hint: hint || "" });
const PRACTICE_MATH = {
  "1": [
    () => { const a=rnd(1,10), b=rnd(1,10); return q(`${a} + ${b} = ?`, String(a+b), "numeric", `${a} plus ${b}`); },
    () => { const a=rnd(5,20), b=rnd(1,a); return q(`${a} − ${b} = ?`, String(a-b), "numeric", `${a} minus ${b}`); }
  ],
  "2": [
    () => { const a=rnd(10,99), b=rnd(10,99); return q(`${a} + ${b} = ?`, String(a+b), "numeric", ""); },
    () => { const a=rnd(20,99), b=rnd(1,a); return q(`${a} − ${b} = ?`, String(a-b), "numeric", ""); }
  ],
  "3": [
    () => { const a=rnd(2,12), b=rnd(2,12); return q(`${a} × ${b} = ?`, String(a*b), "numeric", `${a} times ${b}`); },
    () => { const a=rnd(2,10), b=rnd(2,10), p=a*b; return q(`${p} ÷ ${a} = ?`, String(b), "numeric", ""); }
  ],
  "4": [
    () => { const d=rnd(2,9), n=rnd(1,d-1); return q(`What is ${n}/${d} as a decimal? (2 dp)`, (n/d).toFixed(2), "numeric", ""); },
    () => { const a=rnd(10,99), b=rnd(10,99); return q(`${a} + ${b} = ?`, String(a+b), "numeric", ""); }
  ],
  "5": [
    () => { const a=rnd(2,9), b=rnd(2,9), n=rnd(1,9), c=a*n+b; return q(`Solve for x: ${a}x + ${b} = ${c}`, String(n), "numeric", ""); },
    () => { const d=rnd(2,9), n=rnd(1,d-1); return q(`What is ${n}/${d} as a decimal? (2 dp)`, (n/d).toFixed(2), "numeric", ""); }
  ],
  "6": [
    () => { const a=rnd(2,9), b=rnd(2,9), n=rnd(1,9), c=a*n+b; return q(`Solve for x: ${a}x + ${b} = ${c}`, String(n), "numeric", ""); },
    () => { const p=rnd(5,50); return q(`What is 15% of ${p}?`, (0.15*p).toFixed(2), "numeric", ""); }
  ],
  "7": [
    () => { const a=rnd(2,9), b=rnd(-9,9), n=rnd(-5,5), c=a*n+b; const s=b>=0?"+":"−"; return q(`Solve for x: ${a}x ${s} ${Math.abs(b)} = ${c}`, String(n), "numeric", ""); },
    () => { const a=rnd(2,9), b=rnd(2,9); return q(`Simplify: ${a}x + ${b}x`, `${a+b}x`, "text", "add the coefficients"); }
  ],
  "8": [
    () => { const r1=rnd(-6,6)||2, r2=rnd(-6,6)||3; const sum=r1+r2, prod=r1*r2; const s1=sum>=0?"−":"+", s2=prod>=0?"+":"−";
      return q(`Solve for the smaller root: x² ${s1} ${Math.abs(sum)}x ${s2} ${Math.abs(prod)} = 0`, String(Math.min(r1,r2)), "numeric", ""); },
    () => { const a=rnd(2,9), b=rnd(2,9); return q(`Simplify: ${a}x × ${b}`, `${a*b}x`, "text", ""); }
  ],
  "9": [
    () => { const a=rnd(2,9), b=rnd(2,9); return q(`Expand: (${a}x + ${b})²`, `${a*a}x^2 + ${2*a*b}x + ${b*b}`, "text", "use (a+b)² = a² + 2ab + b²"); },
    () => { const a=rnd(2,9), b=rnd(1,9); return q(`Factorise: x² + ${a+b}x + ${a*b}`, `(x + ${a})(x + ${b})`, "text", ""); }
  ],
  "10": [
    () => { const v={0:"0",30:"0.5",45:"0.71",60:"0.87",90:"1"}, k=Object.keys(v)[rnd(0,4)]; return q(`What is sin ${k}°? (2 dp)`, v[k], "numeric", ""); },
    () => { const a=rnd(2,9), b=rnd(2,9), c=rnd(2,9); return q(`If f(x) = ${a}x + ${b}, what is f(${c})?`, String(a*c+b), "numeric", ""); }
  ],
  "11": [
    () => { const a=rnd(2,9), n=rnd(2,4), b=rnd(1,9); return q(`Differentiate: y = ${a}x^${n} + ${b}`, `${a*n}x^${n-1}`, "text", "power rule: d/dx(ax^n) = a·n·x^(n-1)"); },
    () => { const a=rnd(2,9), b=rnd(2,9); return q(`If f(x) = ${a}x² + ${b}x, what is f'(2)?`, String(2*a*2 + b), "numeric", ""); }
  ],
  "12": [
    () => { const a=rnd(1,5), b=rnd(1,5), c=rnd(1,5); return q(`Integrate: ∫ (${a}x² + ${b}x + ${c}) dx`, `(${a}/3)x^3 + (${b}/2)x^2 + ${c}x + C`, "text", "integrate each term, add + C"); },
    () => { const a=rnd(2,9), n=rnd(2,4); return q(`Differentiate: y = ${a}x^${n}`, `${a*n}x^${n-1}`, "text", "power rule"); }
  ]
};

function makePracticeQuestions(grade, count){
  const pool = PRACTICE_MATH[String(grade)] || PRACTICE_MATH["7"];
  const out = [], seen = new Set();
  let guard = 0;
  while(out.length < count && guard < count * 20){
    guard++;
    const t = pool[rnd(0, pool.length-1)]();
    if(seen.has(t.front)) continue;
    seen.add(t.front);
    out.push({ id: uuid(), ...t, grade, subject: "Mathematics", source: "algorithmic" });
  }
  return out;
}

// ---------- Theory question from flashcards ----------
function theoryQuestionFromCard(c){
  if(!c || !c.front || !c.back) return null;
  const front = c.front.trim(), back = c.back.trim();
  if(back.split(/\s+/).length > 12) return null;
  if(/_____/.test(front)) return null;
  return { id: uuid(), front, answer: back, kind: "text", hint: "", source: c.src || "theory", method: c.method || "theory" };
}

// ============================================================
// ROUTER
// ============================================================
export default {
  async fetch(request, env){
    const c = cors(request);
    if(request.method === "OPTIONS") return new Response(null, {status:204, headers:c});
    const url = new URL(request.url);
    const path = url.pathname;

    try{
      // Health
      if(path === "/" || path === "/health" || path === "/api/diagnose")
        return json({status:"OK", service:"p2p-flashcard-worker", mode:"7-method-pipeline",
          formats:["pdf","docx","pptx","txt"], d1:!!env.DB, r2:!!env.BUCKET, maxChunk:MAX_CHUNK,
          methods:["regex","cloze","relationship","heading","question","formula_engine","theory_syntax","def","list","types","reason","timeline","compare","diagram","mnemonic"]}, 200, c);

      // UPLOAD — Chunk 1
      if(path === "/api/flashcards/upload" && request.method === "POST"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"}, 401, c);
        const fd = await request.formData();
        const file = fd.get("file");
        const subject = (fd.get("subject") || "General").trim();
        const grade = (fd.get("grade") || "7").trim();
        const topic = (fd.get("topic") || "General").trim();
        const scope = "platform"; // every new upload is shared
        if(!file || typeof file === "string") return json({error:"No file"}, 400, c);

        const buf = await file.arrayBuffer();
        if(buf.byteLength > MAX_FILE_BYTES) return json({error:"File too large (max 12MB)"}, 413, c);

        const docId = uuid();
        const r2Key = tempKey(scope, u.user_id, docId, file.name);
        await env.BUCKET.put(r2Key, buf, { httpMetadata:{ contentType: file.type || "application/octet-stream" } });

        let r;
        try{
          r = await processFrom(buf, file.name, 0);
        }catch(e){
          await purgeR2(env, r2Key);
          return json({error:e.message}, 422, c);
        }

        const finished = r.end >= r.total;

        if(!r.cards.length && !r.questions.length && finished){
          await purgeR2(env, r2Key);
          return json({error: r.hasText
            ? "Text was found, but no flashcard-worthy content could be built. Try using [DEF:], [LIST:], [RULE:] syntax blocks, or write full sentences with definitions and bullet lists."
            : "No readable text found. This file may be scanned images, or use fonts that can't be read. Try a DOCX or TXT file."
          }, 422, c);
        }

        if(finished) await purgeR2(env, r2Key);

        await upsertDocument(env, {
          id: docId, uploaderId: u.user_id, schoolId: u.school_name || null,
          scope, filename: file.name, subject, grade: grade || null, topic,
          totalPages: r.total, lastProcessed: r.end
        });

        const rows = toRows(r.cards, {
          documentId: docId, ownerId: u.user_id, schoolId: u.school_name || null,
          scope, subject, grade: parseInt(grade) || 7, topic
        });
        const saved = await insertCards(env, rows);

        const qRows = toQuestionRows(r.questions, {
          ownerId: u.user_id, subject, grade: parseInt(grade) || 7, topic
        });
        const qSaved = await insertQuestions(env, qRows);

        if(finished) await markFileDeleted(env, docId);

        const unit = r.unit;
        let message;
        if(finished) message = `Document fully processed. Generated ${saved} flashcards and ${qSaved} practice questions.`;
        else if(!r.cards.length && !r.questions.length) message = `No readable content in ${unit}s 1-${r.end}. Click 'Process next part' for more.`;
        else message = `Part 1 complete (${r.end} ${unit}s). Generated ${saved} cards, ${qSaved} questions. Click 'Process next part' for more.`;

        return json({
          success:true, documentId:docId, format:r.format, unit,
          totalPages: r.total, lastProcessed: r.end,
          generated: r.cards.length, questionsGenerated: r.questions.length,
          saved, questionsSaved: qSaved,
          warnings: r.warnings || [],
          finished,
          cards: rows.slice(0, 50).map(x => ({id:x.id, front:x.front, back:x.back, method:x.method})),
          questions: qRows.slice(0, 50).map(x => ({id:x.id, front:x.front, answer:x.answer, kind:x.kind})),
          message
        }, 201, c);
      }

      // CONTINUE — next chunk
      if(path === "/api/flashcards/continue" && request.method === "POST"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"}, 401, c);
        const { document_id } = await request.json();
        const doc = await env.DB.prepare("SELECT * FROM documents WHERE id=? AND uploader_id=?").bind(document_id, u.user_id).first();
        if(!doc) return json({error:"Document not found"}, 404, c);
        if(doc.last_processed_page >= doc.total_pages) return json({error:"Already finished"}, 400, c);

        const r2Key = tempKey(doc.scope, doc.uploader_id, document_id, doc.filename);
        const obj = await env.BUCKET.get(r2Key);
        if(!obj) return json({error:"File expired from temporary storage. Please re-upload."}, 410, c);
        const buf = await obj.arrayBuffer();

        let r;
        try{
          r = await processFrom(buf, doc.filename, doc.last_processed_page);
        }catch(e){
          return json({error:"Could not read next chunk: "+e.message}, 422, c);
        }

        const finished = r.end >= r.total;
        const rows = toRows(r.cards, {
          documentId: document_id, ownerId: u.user_id, schoolId: doc.school_id || null,
          scope: doc.scope, subject: doc.subject, grade: parseInt(doc.grade) || 7, topic: doc.topic
        });
        const saved = await insertCards(env, rows);

        const qRows = toQuestionRows(r.questions, {
          ownerId: u.user_id, subject: doc.subject, grade: parseInt(doc.grade) || 7, topic: doc.topic
        });
        const qSaved = await insertQuestions(env, qRows);

        await env.DB.prepare("UPDATE documents SET last_processed_page=? WHERE id=?").bind(r.end, document_id).run();

        if(finished){
          await purgeR2(env, r2Key);
          await markFileDeleted(env, document_id);
        }

        const unit = r.unit;
        let message;
        if(finished) message = `All pages processed. Generated ${saved} more cards, ${qSaved} more questions.`;
        else if(!r.cards.length && !r.questions.length) message = `No readable content in ${unit}s ${r.from+1}-${r.end}. Click 'Process next part' for more.`;
        else message = `Processed ${unit}s ${r.from+1}-${r.end}. Generated ${saved} cards, ${qSaved} questions. Click 'Process next part' for more.`;

        return json({
          success:true, documentId:document_id, unit,
          generated: r.cards.length, questionsGenerated: r.questions.length,
          saved, questionsSaved: qSaved,
          lastProcessed: r.end, totalPages: r.total,
          finished, skipped: !r.cards.length && !r.questions.length,
          cards: rows.slice(0, 50).map(x => ({id:x.id, front:x.front, back:x.back, method:x.method})),
          questions: qRows.slice(0, 50).map(x => ({id:x.id, front:x.front, answer:x.answer, kind:x.kind})),
          message
        }, 200, c);
      }

      // Values available for the search dropdowns
      if(path === "/api/flashcards/filters" && request.method === "GET"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"}, 401, c);
        const {results} = await env.DB.prepare(`SELECT grade, TRIM(subject) AS subject, TRIM(topic) AS topic, COUNT(*) AS total
          FROM flashcards WHERE ${VISIBLE} GROUP BY grade, TRIM(subject), TRIM(topic) ORDER BY subject, topic`).all();
        return json({success:true, filters:results}, 200, c);
      }

      // Browse flashcards
      if(path === "/api/flashcards" && request.method === "GET"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"}, 401, c);
        const cards = await browse(env, {
          subject: url.searchParams.get("subject") || "",
          grade: url.searchParams.get("grade") || "",
          topic: url.searchParams.get("topic") || "",
          schoolName: u.school_name || "",
          userId: u.user_id
        });
        return json({success:true, cards}, 200, c);
      }

      // Generate simple algorithmic cards
      if(path === "/api/flashcards/generate" && request.method === "POST"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"}, 401, c);
        const {grade, count=12} = await request.json();
        if(!grade) return json({error:"grade required"}, 400, c);
        const cards = makePracticeQuestions(parseInt(grade, 10), Math.min(parseInt(count, 10) || 12, 40))
          .map(x => ({id:x.id, front:x.front, back:x.answer, method:"algorithmic"}));
        return json({success:true, cards}, 200, c);
      }

      // Progress tracking
      if(path === "/api/flashcards/progress" && request.method === "POST"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"}, 401, c);
        const {cardId, status} = await request.json();
        if(!cardId || !["known","again"].includes(status)) return json({error:"bad payload"}, 400, c);
        await saveProgress(env, u.user_id, cardId, status);
        return json({success:true}, 200, c);
      }

      // Stats
      if(path === "/api/flashcards/stats" && request.method === "GET"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"}, 401, c);
        return json({success:true, stats: await stats(env, u.user_id, u.school_name || "")}, 200, c);
      }

      // Delete a card you created
      if(path.startsWith("/api/flashcards/") && request.method === "DELETE"){
        const u = await requireSession(request, env);
        if(!u) return json({error:"Unauthorized"}, 401, c);
        const id = path.split("/").pop();
        await env.DB.prepare("DELETE FROM flashcards WHERE id=? AND owner_id=?").bind(id, u.user_id).run();
        return json({success:true}, 200, c);
      }

      // ---------- PUBLIC PRACTICE ENDPOINTS (no auth) ----------

      // Algorithmic math practice
      if(path === "/api/practice/math" && request.method === "POST"){
        const body = await request.json().catch(()=>({}));
        const grade = parseInt(body.grade, 10);
        const count = Math.min(Math.max(parseInt(body.count, 10) || 10, 1), 40);
        if(!Number.isFinite(grade) || grade<1 || grade>12) return json({error:"grade must be 1-12"}, 400, c);
        const questions = makePracticeQuestions(grade, count);
        return json({ success:true, count: questions.length, questions }, 200, c);
      }

      // Theory practice from approved platform flashcards
      if(path === "/api/practice/library" && request.method === "POST"){
        const body = await request.json().catch(()=>({}));
        const grade = parseInt(body.grade, 10);
        const subject = (body.subject || "").trim();
        const topic = (body.topic || "").trim();
        const count = Math.min(Math.max(parseInt(body.count, 10) || 10, 1), 40);

        let sql = `SELECT front_text AS front, back_text AS back, generation_method AS method,
                   provenance_ref AS src, grade, subject
                   FROM flashcards
                   WHERE approval_status='approved' AND scope='platform'
                     AND generation_method IN ('theory','regex','relationship','question','heading')`;
        const binds = [];
        if(Number.isFinite(grade)){ sql += " AND grade = ?"; binds.push(grade); }
        if(subject){ sql += " AND subject = ?"; binds.push(subject); }
        if(topic){ sql += " AND topic LIKE ?"; binds.push("%"+topic+"%"); }
        sql += " ORDER BY RANDOM() LIMIT 200";

        const {results} = await env.DB.prepare(sql).bind(...binds).all();

        const qs = [], seen = new Set();
        for(const r of results){
          const tq = theoryQuestionFromCard(r);
          if(tq && !seen.has(tq.front)){
            seen.add(tq.front);
            qs.push({ ...tq, grade: r.grade, subject: r.subject || "General" });
            if(qs.length >= count) break;
          }
        }
        return json({ success:true, count: qs.length, questions: qs }, 200, c);
      }

      // Public answer grading
      if(path === "/api/practice/check-public" && request.method === "POST"){
        const body = await request.json().catch(()=>({}));
        const { question, answer } = body;
        if(!question || typeof answer !== "string") return json({error:"bad payload"}, 400, c);
        return json({
          success:true,
          correct: answersMatch(question.answer, answer),
          expected: question.answer,
          given: answer,
          kind: question.kind || "text"
        }, 200, c);
      }

      return json({error:"Endpoint not found", path}, 404, c);
    }catch(err){
      console.error("worker error:", err);
      return json({error:"Internal error", debug:String(err.message||err)}, 500, c);
    }
  }
};
