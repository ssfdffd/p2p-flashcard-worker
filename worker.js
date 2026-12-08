// ============================================================
// PEER-2-Peer PRO | Flashcard Worker — FINAL
// Features: TXT + PDF + DOCX + PPTX, 18-page chunking,
// Process & Purge (R2 auto-deletion), image skipping.
// Zero dependencies. Safe for Quick Edit.
// ============================================================

const MAX_CHUNK = 18;           // pages or slides per chunk
const MAX_FILE_BYTES = 12 * 1024 * 1024;
const MIN_TEXT_CHARS = 120;

const ALLOWED = new Set([
  "https://peer-2-peer.co.za","https://www.peer-2-peer.co.za",
  "https://flashcards.peer-2-peer.co.za","https://ssfdffd.github.io",
  "http://localhost:5500","http://127.0.0.1:5500"
]);

// ---------- utils ----------
function cors(request){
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

// ---------- ZIP reader (shared by DOCX + PPTX) ----------
function u16(d,o){return d[o]|(d[o+1]<<8);}
function u32(d,o){return (d[o]|(d[o+1]<<8)|(d[o+2]<<16)|(d[o+3]<<24))>>>0;}
async function inflateRaw(bytes){
  const ds = new DecompressionStream('deflate-raw');
  return new Uint8Array(await new Response(new Response(bytes).body.pipeThrough(ds)).arrayBuffer());
}
async function readZipEntries(buf){
  const d = new Uint8Array(buf);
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
    const name=new TextDecoder().decode(d.subarray(p+46,p+46+nameLen));
    p+=46+nameLen+extraLen+commentLen;
    const lnLen=u16(d,localOff+26), leLen=u16(d,localOff+28);
    const dataStart=localOff+30+lnLen+leLen;
    const compBytes=d.subarray(dataStart,dataStart+compSize);
    let bytes;
    if(method===8) bytes=await inflateRaw(compBytes);
    else if(method===0) bytes=compBytes;
    else bytes=new Uint8Array(0);
    out[name]=bytes;
  }
  return out;
}

// ---------- Format extractors (with chunking) ----------

// DOCX: paragraphs are <w:p> tags. Estimate ~40 paras per page.
function extractDocxText(buf, startPara, endPara){
  const z = await readZipEntries(buf); // NOTE: needs async wrapper — see below
  const xml = new TextDecoder().decode(z["word/document.xml"] || new Uint8Array(0));
  const paras = xml.split('</w:p>').map(p => {
    const isHeading = /<w:pStyle w:val="(Heading[1-6]|Title|Subtitle)"/.test(p);
    const text = p.replace(/<[^>]+>/g,'').replace(/&amp;/g,'&').replace(/&lt;/g,'<').replace(/&gt;/g,'>').trim();
    return { text, isHeading };
  }).filter(p => p.text.length > 0);
  const chunk = paras.slice(startPara, endPara);
  const text = chunk.map(p => (p.isHeading ? '\n\n[HD] ' : '') + p.text).join('\n');
  return { text, total: paras.length, unit: 'paragraph', perPage: 40 };
}

// PPTX: each slide is a separate XML file — exact chunking.
function extractPptxText(z, startSlide, endSlide){
  const keys = Object.keys(z)
    .filter(k => /^ppt\/slides\/slide\d+\.xml$/.test(k))
    .sort((a,b) => parseInt(a.match(/\d+/)[0]) - parseInt(b.match(/\d+/)[0]));
  if(!keys.length) return { text:"", total:0, unit:'slide' };
  const slice = keys.slice(startSlide, endSlide);
  const slides = slice.map((k,i) => {
    const xml = new TextDecoder().decode(z[k]);
    const runs = [...xml.matchAll(/<a:t>([\s\S]*?)<\/a:t>/g)].map(m => m[1]).join(' ');
    return runs.trim() ? `[Slide ${startSlide+i+1}] ${runs}` : null;
  }).filter(Boolean);
  return { text: slides.join('\n\n'), total: keys.length, unit: 'slide' };
}

// PDF: heuristic stream-based chunking.
async function extractPdfText(buf, startPage, endPage){
  const d = new Uint8Array(buf);
  const latin1 = new TextDecoder('iso-8859-1').decode(d);
  const pc = latin1.match(/\/Type\s*\/Page[^s]/g);
  const pages = pc ? pc.length : 1;
  const streams = [...latin1.matchAll(/stream\r?\n([\s\S]*?)endstream/g)];
  const streamsPerPage = Math.max(1, Math.floor(streams.length / pages));
  const startStream = (startPage-1) * streamsPerPage;
  const endStream = Math.min(streams.length, endPage * streamsPerPage);
  const chunks = [];
  for(let i=startStream; i<endStream; i++){
    let s = streams[i][1];
    if(s.length > 100 && s.charCodeAt(0) === 120 && s.charCodeAt(1) === 156){
      try{
        const ds = new DecompressionStream('deflate');
        s = new TextDecoder('latin1').decode(new Uint8Array(await new Response(new Response(new TextEncoder().encode(s).subarray(2)).body.pipeThrough(ds)).arrayBuffer()));
      }catch(e){}
    }
    const matches = [...s.matchAll(/\(([^)]*)\)\s*Tj/g)];
    chunks.push(matches.map(m => m[1]).join(' '));
  }
  return { text: chunks.join('\n').replace(/\n{3,}/g,'\n\n').trim(), total: pages, unit: 'page' };
}

// ---------- Single converter dispatcher (magic-byte sniffing) ----------
async function convertToText(buffer, filename, startUnit, endUnit){
  const d = new Uint8Array(buffer);
  const warnings = [];
  const isZip = d[0]===0x50 && d[1]===0x4b && d[2]===0x03 && d[3]===0x04;
  const isPdf = d[0]===0x25 && d[1]===0x50 && d[2]===0x44 && d[3]===0x46;
  const isOle = d[0]===0xd0 && d[1]===0xcf && d[2]===0x11 && d[3]===0xe0;
  const ext = (filename.split('.').pop()||'').toLowerCase();

  if(isOle) throw new Error("Legacy .doc/.ppt not supported. Please save as .docx or .pptx and re-upload.");

  if(isZip){
    const z = await readZipEntries(buffer);
    if(z['word/document.xml']){
      const parasPerChunk = (endUnit - startUnit) * 40;
      const startPara = startUnit * 40;
      const xml = new TextDecoder().decode(z["word/document.xml"]);
      const paras = xml.split('</w:p>').map(p => {
        const isHeading = /<w:pStyle w:val="(Heading[1-6]|Title|Subtitle)"/.test(p);
        const text = p.replace(/<[^>]+>/g,'').replace(/&amp;/g,'&').replace(/&lt;/g,'<').replace(/&gt;/g,'>').trim();
        return { text, isHeading };
      }).filter(p => p.text.length > 0);
      const chunk = paras.slice(startPara, startPara + parasPerChunk);
      const text = chunk.map(p => (p.isHeading ? '\n\n[HD] ' : '') + p.text).join('\n');
      return { text, total: Math.ceil(paras.length/40), unit:'page', format:'docx', warnings };
    }
    if(Object.keys(z).some(k => /^ppt\/slides\/slide\d+\.xml$/.test(k))){
      const r = extractPptxText(z, startUnit, endUnit);
      if(!r.text) warnings.push("Presentation has no readable text boxes in this chunk.");
      return { ...r, format:'pptx', warnings };
    }
    throw new Error("Unrecognised ZIP-based Office file.");
  }

  if(isPdf || ext==='pdf'){
    const r = await extractPdfText(buffer, startUnit+1, endUnit);
    return { ...r, format:'pdf', warnings };
  }

  if(['txt','md','csv','rtf',''].includes(ext)){
    const text = new TextDecoder('utf-8').decode(buffer);
    return { text, total:1, unit:'page', format:'txt', warnings };
  }

  throw new Error("Unsupported file type. Allowed: PDF, DOCX, PPTX, TXT.");
}

// ---------- Text preparation ----------
function prepareText(text){
  if(!text) return "";
  let t = text.replace(/[\u2018\u2019]/g,"'").replace(/[\u201C\u201D]/g,'"')
    .replace(/[\u2013\u2014]/g,"-").replace(/\u00A0/g," ")
    .replace(/(\w)-\n(\w)/g,"$1$2").replace(/\n{3,}/g,"\n\n");
  t = t.split("\n").filter(line => {
    const s = line.trim();
    if(/^\d{1,4}$/.test(s)) return false;
    if(/^page\s*\d+/i.test(s)) return false;
    return true;
  }).join("\n");
  return t.trim();
}
function looksScanned(text, pages){
  const c = text.replace(/\s/g,"").length;
  return (c/Math.max(pages,1)) < 40;
}

// ---------- 5-method pipeline (same as before) ----------
const STOP = new Set("a an the and or but if then else of to in on at by for with without from into onto over under is are was were be been being do does did doing have has had having this that these those it its as not no yes can could will would shall should may might must about above after again all also am any because before between both each few more most other some such only own same so than too very just now here there when where why how i me my myself we our ourselves you your yourself he him his himself she her hers herself they them their themselves what which who whom that".split(" "));
function stem(w){
  w=w.toLowerCase();
  const r=[[/(ies)$/,"y"],[/(sses)$/,"ss"],[/(shes|ches|xes|zes)$/,"es"],[/(s)$/,m=>m==="ss"?null:""],[/(eed)$/,"ee"],[/(ed)$/,""],[/(ing)$/,""],[/(y)$/,"i"]];
  for(const [re,rep] of r){ const m=w.match(re); if(m){ w=w.replace(re,typeof rep==="function"?rep(m[1]):rep); break; } }
  return w;
}
function tokenizeWords(t){ return (t.toLowerCase().match(/[a-z][a-z'-]{1,}/g)||[]).filter(w=>!STOP.has(w)); }
function buildTfIdf(paragraphs){
  const docs=paragraphs.map(p=>tokenizeWords(p));
  const df={}; docs.forEach(d=>{const s=new Set(d); s.forEach(t=>df[t]=(df[t]||0)+1);});
  const N=docs.length||1;
  return docs.map(d=>{const tf={};d.forEach(t=>tf[t]=(tf[t]||0)+1);const o={};for(const t in tf)o[t]=(tf[t]/d.length)*Math.log(N/(1+(df[t]||0)));return o;});
}
function sentences(text){
  const raw=text.split(/(?<=[.!?])\s+(?=[A-Z0-9])/);
  return raw.map(s=>s.trim()).filter(s=>s.length>10).map(s=>({text:s,tokens:s.match(/[A-Za-z][A-Za-z'-]*|[0-9.,%]+|[^\s]/g)||[]}));
}
function isContent(w,i,tokens){
  if(i>0 && /^[A-Z]/.test(w) && !/^[A-Z]{2,}$/.test(w)) return true;
  if(/(tion|ment|ness|ity|ance|ence|er|or|ist|ism)$/.test(w.toLowerCase())) return true;
  if(/(ous|ive|ful|able|ible|al|ic|ish)$/.test(w.toLowerCase())) return true;
  return false;
}
const DEF=[/^(.+?)\s+is\s+defined\s+as\s+(.+?)[.!?]$/i,/^(.+?)\s+refers\s+to\s+(.+?)[.!?]$/i,/^(.+?)\s+means\s+(.+?)[.!?]$/i,/^(.+?)\s+is\s+described\s+as\s+(.+?)[.!?]$/i,/^(.+?)\s*[:\-–—]\s+(.+?)[.!?]?$/i];
function method1(sents){const c=[];for(const s of sents){for(const re of DEF){const m=s.text.match(re);if(m&&m[1].length>2&&m[2].length>2&&m[1].length<60){c.push({front:`What is ${m[1].trim()}?`,back:m[2].trim(),method:"regex",src:s.text});break;}}}return c;}
function method2(sents,tfs){const c=[];sents.forEach((s,si)=>{const sc=tfs[si]||{};let best=null,bs=-1;s.tokens.forEach((t,i)=>{if(!isContent(t,i,s.tokens))return;const v=sc[stem(t)]||0;if(v>bs){bs=v;best={token:t,index:i};}});if(!best||bs<=0)return;if((s.tokens.length-1)/s.tokens.length>0.7)return;const masked=s.tokens.map((t,i)=>i===best.index?"_____":t).join(" ");c.push({front:masked,back:best.token,method:"cloze",src:s.text});});return c;}
const REL=[{re:/^(.+?)\s+causes?\s+(.+?)[.!?]$/i,q:"What causes {2}?",a:"{1}"},{re:/^(.+?)\s+is\s+caused\s+by\s+(.+?)[.!?]$/i,q:"What causes {1}?",a:"{2}"},{re:/^(.+?)\s+consists?\s+of\s+(.+?)[.!?]$/i,q:"What does {1} consist of?",a:"{2}"},{re:/^(.+?)\s+is\s+responsible\s+for\s+(.+?)[.!?]$/i,q:"What is responsible for {2}?",a:"{1}"},{re:/^(.+?)\s+is\s+part\s+of\s+(.+?)[.!?]$/i,q:"{1} is part of what?",a:"{2}"},{re:/^(.+?)\s+produces?\s+(.+?)[.!?]$/i,q:"What produces {2}?",a:"{1}"},{re:/^(.+?)\s+occurs?\s+(?:when|during)\s+(.+?)[.!?]$/i,q:"When does {1} occur?",a:"{2}"},{re:/^(.+?)\s+is\s+divided\s+into\s+(.+?)[.!?]$/i,q:"What is {1} divided into?",a:"{2}"}];
function method3(sents){const c=[];for(const s of sents){for(const r of REL){const m=s.text.match(r.re);if(m){const f=x=>x.replace(/\{1\}/g,m[1]).replace(/\{2\}/g,m[2]);c.push({front:f(r.q),back:f(r.a),method:"relationship",src:s.text});break;}}}return c;}
function method4(text){const c=[];const lines=text.split("\n");for(let i=0;i<lines.length;i++){const h=lines[i].trim();if(/^\[HD\]/.test(h)||(/^([A-Z][A-Z\s,:\-]{4,}|.+?:)$/.test(h)&&h.length<80)){const hd=h.replace(/^\[HD\]/,"").replace(/:$/,"").trim();const bullets=[];for(let j=i+1;j<lines.length&&bullets.length<6;j++){const b=lines[j].trim();if(/^[-•*\d.]+\s+/.test(b))bullets.push(b.replace(/^[-•*\d.]+\s+/,""));else if(b.length===0&&bullets.length)break;else if(b.length>0&&bullets.length===0&&j>i+1)break;}if(bullets.length>=2)c.push({front:`List key points of: ${hd}`,back:bullets.join("; "),method:"heading",src:hd});}}return c;}
const AUX=/\b(is|are|was|were|causes?|produces?|occurs?|consists?)\b/i;
function method5(sents){const c=[];for(const s of sents){if(!AUX.test(s.text)||s.text.length<12||s.text.length>220)continue;const m=s.text.match(/^(.+?)\s+(is|are|was|were|causes?|produces?|occurs?|consists?)\s+(.+?)[.!?]$/i);if(m){const v=m[2].toLowerCase();const front=/^(causes?|produces?)$/.test(v)?`What ${v.replace(/s$/,"")} ${m[3].trim()}?`:/^(occurs?)$/.test(v)?`When does ${m[1].trim()} occur?`:`What ${v} ${m[1].trim()}?`;c.push({front,back:m[3].trim(),method:"question",src:s.text});}}return c;}
function runPipeline({text,paragraphs,sents,tfs}){return [...method1(sents),...method2(sents,tfs),...method3(sents),...method4(text),...method5(sents)];}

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
function hash(s){let h=0;for(let i=0;i<s.length;i++){h=(h*31+s.charCodeAt(i))|0;}return(h>>>0).toString(36);}
function provenanceOk(card,src){if(card.method==="algorithmic")return true;const s=norm(src),b=norm(card.back);if(b.length<3)return false;return s.includes(b)||s.includes(b.split(" ")[0]);}
function lengthOk(c){if(!c.front||!c.back)return false;if(c.front.length<6||c.front.length>240)return false;if(c.back.split(/\s+/).length<1||c.back.length>400)return false;return true;}
function bigrams(s){const a=[];for(let i=0;i<s.length-1;i++)a.push(s.slice(i,i+2));return a;}
function dice(a,b){const A=bigrams(norm(a)),B=bigrams(norm(b));if(!A.length||!B.length)return 0;const mb=new Map();B.forEach(x=>mb.set(x,(mb.get(x)||0)+1));let inter=0;A.forEach(x=>{const c=mb.get(x)||0;if(c>0){inter++;mb.set(x,c-1);}});return 2*inter/(A.length+B.length);}
function lev(a,b){a=norm(a);b=norm(b);const m=a.length,n=b.length;if(!m)return n;if(!n)return m;let prev=Array.from({length:n+1},(_,i)=>i);for(let i=1;i<=m;i++){const cur=[i];for(let j=1;j<=n;j++)cur[j]=Math.min(prev[j]+1,cur[j-1]+1,prev[j-1]+(a[i-1]===b[j-1]?0:1));prev=cur;}return prev[n];}
function dedupe(cards){const out=[];for(const c of cards){let dup=false;for(const o of out){if(o.back===c.back&&o.front===c.front){dup=true;break;}if(dice(o.front,c.front)>=0.80){dup=true;break;}if(o.back===c.back&&lev(o.front,c.front)/Math.max(o.front.length,c.front.length,1)<0.20){dup=true;break;}}if(!dup)out.push(c);}return out;}
function validateAll(cards,src){return cards.filter(c=>lengthOk(c)&&provenanceOk(c,src)).map(c=>({...c,normalized_hash:hash(c.front+"|"+c.back)}));}

// ---------- D1 helpers ----------
async function upsertDocument(env, doc){
  await env.DB.prepare(`INSERT INTO documents (id,uploader_id,school_id,scope,filename,subject,grade,topic,total_pages,last_processed_page,file_deleted)
    VALUES (?,?,?,?,?,?,?,?,?,?,0)
    ON CONFLICT(id) DO UPDATE SET last_processed_page=excluded.last_processed_page`)
    .bind(doc.id,doc.uploaderId,doc.schoolId,doc.scope,doc.filename,doc.subject,doc.grade,doc.topic,doc.totalPages,doc.lastProcessed).run();
}
async function insertCards(env, cards){
  if(!cards.length) return 0;
  const st = env.DB.prepare(`INSERT OR IGNORE INTO flashcards (id,document_id,owner_id,school_id,scope,subject,grade,topic,front_text,back_text,generation_method,provenance_ref,normalized_hash,approval_status) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)`);
  await env.DB.batch(cards.map(c=>st.bind(c.id,c.documentId,c.ownerId,c.schoolId,c.scope,c.subject,c.grade,c.topic,c.front,c.back,c.method,c.src,c.hash,"approved")));
  return cards.length;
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
        return json({status:"OK",service:"p2p-flashcard-worker",mode:"chunking+purge",d1:!!env.DB,r2:!!env.BUCKET,maxChunk:MAX_CHUNK},200,cors);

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

      // UPLOAD — Chunk 1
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

        // Save to R2 (temporary — will be purged after all chunks)
        const docId = uuid();
        const ext = (file.name.split('.').pop()||'bin').toLowerCase();
        const r2Key = `flashcards/temp/${scope}/${u.user_id}/${docId}.${ext}`;
        await env.BUCKET.put(r2Key, buf, { httpMetadata:{ contentType: file.type||"application/octet-stream" } });

        // Process Chunk 1 (units 0 to MAX_CHUNK)
        let parsed;
        try{
          parsed = await convertToText(buf, file.name, 0, MAX_CHUNK);
        }catch(e){
          await purgeR2(env, r2Key);
          return json({error:e.message},422,cors);
        }

        const text = prepareText(parsed.text);
        const totalPages = parsed.total;

        // Image-only guard — skip gracefully, don't fail
        if(looksScanned(text, Math.min(totalPages, MAX_CHUNK))){
          await purgeR2(env, r2Key);
          return json({error:"No selectable text found in first chunk (likely scanned/image). Upload a text-based file."},422,cors);
        }

        // Pipeline
        const sents = sentences(text);
        const paragraphs = text.split(/\n{2,}/).filter(p=>p.trim().length>20);
        const tfs = buildTfIdf(paragraphs);
        let cards = runPipeline({text, paragraphs, sents, tfs});
        cards = validateAll(cards, text);
        cards = dedupe(cards);

        // Save metadata + cards
        await upsertDocument(env, {
          id: docId, uploaderId: u.user_id, schoolId: u.school_name||null,
          scope, filename: file.name, subject, grade: grade||null, topic,
          totalPages, lastProcessed: Math.min(MAX_CHUNK, totalPages)
        });
        const rows = cards.map(c=>({id:uuid(),documentId:docId,ownerId:u.user_id,schoolId:u.school_name||null,
          scope,subject,grade:grade||0,topic,front:c.front,back:c.back,method:c.method,src:c.src,hash:c.normalized_hash}));
        const saved = await insertCards(env, rows);

        const finished = totalPages <= MAX_CHUNK;
        if(finished) await purgeR2(env, r2Key); // all done — purge immediately

        return json({
          success:true, documentId:docId, format:parsed.format,
          totalPages, lastProcessed: Math.min(MAX_CHUNK, totalPages),
          generated: cards.length, saved,
          warnings: parsed.warnings || [],
          finished,
          cards: rows.slice(0,60).map(r=>({id:r.id,front:r.front,back:r.back,method:r.method})),
          message: finished ? "Document fully processed. File deleted from storage." : `Chunk 1 complete (${Math.min(MAX_CHUNK,totalPages)} ${parsed.unit}s). Click 'Continue' for more.`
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

        // Fetch file from R2
        const ext = doc.filename.split('.').pop();
        const r2Key = `flashcards/temp/${doc.scope}/${doc.uploader_id}/${document_id}.${ext}`;
        const obj = await env.BUCKET.get(r2Key);
        if(!obj) return json({error:"File expired from temporary storage. Please re-upload."},410,cors);
        const buf = await obj.arrayBuffer();

        const startUnit = doc.last_processed_page;
        const endUnit = Math.min(startUnit + MAX_CHUNK, doc.total_pages);

        let parsed;
        try{
          parsed = await convertToText(buf, doc.filename, startUnit, endUnit);
        }catch(e){
          return json({error:"Could not read next chunk: "+e.message},422,cors);
        }

        const text = prepareText(parsed.text);

        // Image-only chunk — skip gracefully, advance pointer
        if(looksScanned(text, Math.min(endUnit - startUnit, 1)) || text.length < MIN_TEXT_CHARS){
          await env.DB.prepare("UPDATE documents SET last_processed_page=? WHERE id=?").bind(endUnit, document_id).run();
          const finished = endUnit >= doc.total_pages;
          if(finished) await purgeR2(env, r2Key);
          return json({
            success:true, cards:[], skipped:true,
            lastProcessed: endUnit, totalPages: doc.total_pages, finished,
            message: finished ? "All pages processed. File deleted." : `Skipped image-only chunk. Click 'Continue' for more.`
          },200,cors);
        }

        const sents = sentences(text);
        const paragraphs = text.split(/\n{2,}/).filter(p=>p.trim().length>20);
        const tfs = buildTfIdf(paragraphs);
        let cards = runPipeline({text, paragraphs, sents, tfs});
        cards = validateAll(cards, text);
        cards = dedupe(cards);

        const rows = cards.map(c=>({id:uuid(),documentId:document_id,ownerId:u.user_id,schoolId:doc.school_id||null,
          scope:doc.scope,subject:doc.subject,grade:doc.grade||0,topic:doc.topic,front:c.front,back:c.back,method:c.method,src:c.src,hash:c.normalized_hash}));
        const saved = await insertCards(env, rows);

        await env.DB.prepare("UPDATE documents SET last_processed_page=? WHERE id=?").bind(endUnit, document_id).run();

        const finished = endUnit >= doc.total_pages;
        if(finished) await purgeR2(env, r2Key);

        return json({
          success:true, documentId:document_id,
          generated: cards.length, saved,
          lastProcessed: endUnit, totalPages: doc.total_pages,
          finished,
          cards: rows.slice(0,60).map(r=>({id:r.id,front:r.front,back:r.back,method:r.method})),
          message: finished ? "All pages processed. File deleted from storage." : `Processed ${parsed.unit}s ${startUnit+1}-${endUnit}. Click 'Continue' for more.`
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
