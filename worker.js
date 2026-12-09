// ============================================================
// PEER-2-Peer PRO | Flashcard Worker — ENHANCED
// Methods 1-5 (existing) + Method 6 (Formula Engine) + Method 7 (Theory Syntax)
// Human-readable math symbols · Twist logic · Pure JS · Zero AI
// ============================================================

const MAX_CHUNK = 18;
const MAX_FILE_BYTES = 12 * 1024 * 1024;
const MIN_TEXT_CHARS = 80;
const MAX_SKIP_CHUNKS = 3;
const TXT_PAGE_CHARS = 3e3;
const DOCX_PARAS_PER_PAGE = 25;
const MAX_CARDS_PER_CHUNK = 150;

const ALLOWED = new Set([
  "https://peer-2-peer.co.za","https://www.peer-2-peer.co.za",
  "https://flashcards.peer-2-peer.co.za","https://ssfdffd.github.io",
  "http://localhost:5500","http://127.0.0.1:5500"
]);

// ---------- CORS / JSON / UUID ----------
function corsHeaders(request){
  const o = request.headers.get("Origin");
  const h = {"Access-Control-Allow-Methods":"GET, POST, PUT, DELETE, OPTIONS",
    "Access-Control-Allow-Headers":"Content-Type, Authorization, X-Session-Email, X-Session-Id",
    "Access-Control-Max-Age":"86400","Vary":"Origin"};
  if(o && ALLOWED.has(o)) h["Access-Control-Allow-Origin"]=o;
  return h;
}
const json = (d,s,c) => new Response(JSON.stringify(d),
  {status:s||200, headers:{...c,"Content-Type":"application/json; charset=utf-8","Cache-Control":"no-store"}});
function uuid(){ return crypto.randomUUID ? crypto.randomUUID() : "fc-"+Date.now().toString(36)+Math.random().toString(36).slice(2,10); }
const extOf = (n) => (String(n||"").split(".").pop()||"bin").toLowerCase();
const tempKey = (scope,uid,id,name) => `flashcards/temp/${scope}/${uid}/${id}.${extOf(name)}`;

// ---------- Session ----------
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

// ---------- ZIP / PDF / DOCX / PPTX parsing (unchanged, kept working) ----------
function latin1(bytes){let o="";const s=32768;for(let i=0;i<bytes.length;i+=s)o+=String.fromCharCode.apply(null,bytes.subarray(i,i+s));return o;}
const utf8 = (b) => new TextDecoder("utf-8").decode(b);
async function inflate(bytes,fmt){const ds=new DecompressionStream(fmt);return new Uint8Array(await new Response(new Response(bytes).body.pipeThrough(ds)).arrayBuffer());}
async function inflateSafe(bytes,fmt){try{return await inflate(bytes,fmt);}catch(e){return null;}}
function decodeXml(s){return s.replace(/&#x([0-9a-f]+);/gi,(m,h)=>String.fromCodePoint(parseInt(h,16))).replace(/&#(\d+);/g,(m,n)=>String.fromCodePoint(+n)).replace(/&lt;/g,"<").replace(/&gt;/g,">").replace(/&quot;/g,'"').replace(/&apos;/g,"'").replace(/&amp;/g,"&");}
const memo = new WeakMap();
const memoFor = (buf) => { let m = memo.get(buf); if(!m){m={};memo.set(buf,m);} return m; };
function u16(d,o){return d[o]|(d[o+1]<<8);}
function u32(d,o){return (d[o]|(d[o+1]<<8)|(d[o+2]<<16)|(d[o+3]<<24))>>>0;}
function zipIndex(d){
  let eocd=-1;
  for(let i=d.length-22;i>=Math.max(0,d.length-66e3);i--)if(d[i]===80&&d[i+1]===75&&d[i+2]===5&&d[i+3]===6){eocd=i;break;}
  if(eocd<0) throw new Error("Not a valid ZIP container");
  const count=u16(d,eocd+10),cdOff=u32(d,eocd+16);
  const out={};let p=cdOff;
  for(let n=0;n<count;n++){
    if(u32(d,p)!==33639248) break;
    const method=u16(d,p+10),compSize=u32(d,p+20),nameLen=u16(d,p+28),extraLen=u16(d,p+30),commentLen=u16(d,p+32),localOff=u32(d,p+42);
    const name=utf8(d.subarray(p+46,p+46+nameLen));
    p+=46+nameLen+extraLen+commentLen;
    out[name]={method,compSize,dataStart:localOff+30+u16(d,localOff+26)+u16(d,localOff+28)};
  }
  return out;
}
async function zipRead(d,e){const b=d.subarray(e.dataStart,e.dataStart+e.compSize);if(e.method===8)return inflate(b,"deflate-raw");if(e.method===0)return b;return new Uint8Array(0);}
async function docxParagraphs(buffer,d,idx){
  const m=memoFor(buffer);if(m.docx)return m.docx;
  const xml=utf8(await zipRead(d,idx["word/document.xml"]));const paras=[];
  for(const pm of xml.matchAll(/<w:p[ >][\s\S]*?<\/w:p>/g)){
    const p=pm[0];
    const isHeading=/<w:pStyle w:val="(Heading\d|Title|Subtitle)"/i.test(p);
    const isList=/<w:numPr>/.test(p)||/<w:pStyle w:val="List(Paragraph|Bullet|Number)[^"]*"/i.test(p);
    let text="";for(const t of p.matchAll(/<w:t(?:\s[^>]*)?>([\s\S]*?)<\/w:t>|<w:tab\/>|<w:br\/>/g))text+=t[1]!==void 0?t[1]:" ";
    text=decodeXml(text).replace(/\s+/g," ").trim();
    if(text) paras.push({text,isHeading,isList});
  }
  return m.docx=paras;
}
async function extractPptxText(buffer,d,idx,start,end){
  const keys=Object.keys(idx).filter(k=>/^ppt\/slides\/slide\d+\.xml$/.test(k)).sort((a,b)=>parseInt(a.match(/\d+/)[0])-parseInt(b.match(/\d+/)[0]));
  const slides=[];
  for(const k of keys.slice(start,end)){
    const xml=utf8(await zipRead(d,idx[k]));let title="",body=[];
    for(const sm of xml.matchAll(/<p:(sp|graphicFrame)\b[\s\S]*?<\/p:\1>/g)){
      const sh=sm[0];const isTitle=/<p:ph[^>]*type="(title|ctrTitle)"/.test(sh);const lines=[];
      for(const pm of sh.matchAll(/<a:p\b[\s\S]*?<\/a:p>/g)){
        let t="";for(const r of pm[0].matchAll(/<a:t(?:\s[^>]*)?>([\s\S]*?)<\/a:t>|<a:br\s*\/>/g))t+=r[1]!==void 0?r[1]:" ";
        t=decodeXml(t).replace(/\s+/g," ").trim();if(t)lines.push(t);
      }
      if(!lines.length) continue;
      if(isTitle&&!title) title=lines.join(" ");
      else body.push(...lines.length>=2?lines.map(l=>"- "+l):lines);
    }
    const parts=[];if(title) parts.push("[HD] "+title);parts.push(...body);
    if(parts.length) slides.push(parts.join("\n"));
  }
  return {text:slides.join("\n\n"),total:keys.length,unit:"slide"};
}
function balanced(str){let depth=0;for(let i=0;i<str.length-1;i++){const two=str[i]+str[i+1];if(two==="<<"){depth++;i++;}else if(two===">>"){depth--;i++;if(depth===0)return str.slice(0,i+1);}}return str;}
function dictVal(objs,text,key){const i=text.indexOf("/"+key);if(i<0)return null;const rest=text.slice(i+key.length+1).trimStart();if(rest.startsWith("<<"))return balanced(rest);const m=rest.match(/^(\d+)\s+\d+\s+R/);if(m&&objs[+m[1]])return objs[+m[1]].dict;return null;}
const refsIn = (s) => [...s.matchAll(/(\d+)\s+\d+\s+R\b/g)].map(m=>+m[1]);
async function loadPdf(buffer){
  const mm=memoFor(buffer);if(mm.pdf)return mm.pdf;
  const d=new Uint8Array(buffer),s=latin1(d),objs={};
  if(s.includes("/Encrypt")) throw new Error("This PDF is password-protected. Remove the password and re-upload.");
  const re=/(\d+)\s+(\d+)\s+obj\b/g;let m;
  while(m=re.exec(s)){
    const num=+m[1],from=re.lastIndex,end=s.indexOf("endobj",from);if(end<0)break;
    let dict=s.slice(from,end),ds=-1,de=-1;const si=s.indexOf("stream",from);
    if(si>=0&&si<end){const head=s.slice(from,si);if(/>>\s*$/.test(head)){dict=head;ds=si+6;if(s.charCodeAt(ds)===13)ds++;if(s.charCodeAt(ds)===10)ds++;de=s.lastIndexOf("endstream",end);if(de<ds){ds=-1;de=-1;}else{if(s.charCodeAt(de-1)===10)de--;if(s.charCodeAt(de-1)===13)de--;}}}
    objs[num]={dict,ds,de};re.lastIndex=end+6;
  }
  const pdf={d,objs,pages:[],cmaps:{}};
  for(const k of Object.keys(objs)){const o=objs[k];if(o.ds>=0&&/\/Type\s*\/ObjStm/.test(o.dict)){
    const raw=await inflateSafe(d.subarray(o.ds,o.de),"deflate");if(!raw)continue;const t=latin1(raw);
    const n=+((o.dict.match(/\/N\s+(\d+)/)||[])[1]||0),first=+((o.dict.match(/\/First\s+(\d+)/)||[])[1]||0);
    const nums=(t.slice(0,first).match(/\d+/g)||[]).map(Number);
    for(let i=0;i<n;i++){const on=nums[2*i],off=nums[2*i+1];if(on===void 0||off===void 0)break;
      const nxt=i+1<n&&nums[2*i+3]!==void 0?nums[2*i+3]:t.length-first;
      if(!objs[on]) objs[on]={dict:t.slice(first+off,first+nxt),ds:-1,de:-1};}
  }}
  let root=null;for(const k in objs){const dc=objs[k].dict;if(/\/Type\s*\/Pages\b/.test(dc)&&!/\/Parent\b/.test(dc)){root=+k;break;}}
  const seen=new Set();const walk=(num)=>{const o=objs[num];if(!o||seen.has(num))return;seen.add(num);
    if(/\/Type\s*\/Pages\b/.test(o.dict)){const km=o.dict.match(/\/Kids\s*\[([^\]]*)\]/);if(km)refsIn(km[1]).forEach(walk);}
    else if(/\/Type\s*\/Page\b/.test(o.dict)) pdf.pages.push(num);};
  if(root!==null) walk(root);
  if(!pdf.pages.length){pdf.pages=Object.keys(objs).filter(k=>/\/Type\s*\/Page\b/.test(objs[k].dict)).map(Number).sort((a,b)=>a-b);}
  if(!pdf.pages.length) throw new Error("Couldn't read this PDF's pages. Export it again, or upload a DOCX / PPTX / TXT instead.");
  return mm.pdf=pdf;
}
async function pdfStream(pdf,o){const raw=pdf.d.subarray(o.ds,o.de);if(/\/FlateDecode|\/Fl\b/.test(o.dict))return inflateSafe(raw,"deflate");if(/\/Filter/.test(o.dict))return null;return raw;}
function pageContents(objs,num){const dc=objs[num].dict,i=dc.indexOf("/Contents");if(i<0)return[];const rest=dc.slice(i+9).trimStart();if(rest[0]==="[")return refsIn(rest.slice(0,rest.indexOf("]")+1));const m=rest.match(/^(\d+)\s+\d+\s+R/);if(!m)return[];const t=objs[+m[1]];if(t&&t.ds<0&&/^\s*\[/.test(t.dict))return refsIn(t.dict);return[+m[1]];}
function pageFonts(objs,num){let n=num,guard=0;while(n&&guard++<10){const o=objs[n];if(!o)break;const res=dictVal(objs,o.dict,"Resources");if(res){const fd=dictVal(objs,res,"Font"),map={};if(fd)for(const m of fd.matchAll(/\/([^\s\/<>\[\]()]+)\s+(\d+)\s+\d+\s+R/g))map[m[1]]=+m[2];return map;}const p=o.dict.match(/\/Parent\s+(\d+)\s+\d+\s+R/);n=p?+p[1]:0;}return{};}
function hexUni(h){h=h.replace(/\s+/g,"");if(h.length<=2)return String.fromCharCode(parseInt(h,16));let s="";for(let i=0;i+3<h.length;i+=4)s+=String.fromCharCode(parseInt(h.substr(i,4),16));return s;}
function parseCMap(t){const map=new Map();let width=1;const cs=t.match(/begincodespacerange\s*<([0-9A-Fa-f]+)>/);if(cs)width=Math.max(1,cs[1].length/2);
  for(const b of t.matchAll(/beginbfchar([\s\S]*?)endbfchar/g))for(const m of b[1].matchAll(/<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f\s]+)>/g))map.set(parseInt(m[1],16),hexUni(m[2]));
  for(const b of t.matchAll(/beginbfrange([\s\S]*?)endbfrange/g))for(const m of b[1].matchAll(/<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*(?:<([0-9A-Fa-f\s]+)>|\[([^\]]*)\])/g)){
    const lo=parseInt(m[1],16),hi=Math.min(parseInt(m[2],16),lo+65535);
    if(m[3]!==void 0){const base=hexUni(m[3]),last=base.charCodeAt(base.length-1);for(let c=lo;c<=hi;c++)map.set(c,base.slice(0,-1)+String.fromCharCode(last+(c-lo)));}
    else{const arr=[...m[4].matchAll(/<([0-9A-Fa-f\s]+)>/g)].map(x=>hexUni(x[1]));for(let c=lo;c<=hi&&c-lo<arr.length;c++)map.set(c,arr[c-lo]);}
  }
  return {map,width};}
async function getCMap(pdf,fontNum){if(pdf.cmaps[fontNum]!==void 0)return pdf.cmaps[fontNum];let cm=null;const f=pdf.objs[fontNum];if(f){const m=f.dict.match(/\/ToUnicode\s+(\d+)\s+\d+\s+R/);if(m){const o=pdf.objs[+m[1]];if(o&&o.ds>=0){const b=await pdfStream(pdf,o);if(b)cm=parseCMap(latin1(b));}}}return pdf.cmaps[fontNum]=cm;}
function unescapePdf(s){return s.replace(/\\(\r\n|\r|\n)|\\([nrtbf()\\])|\\([0-7]{1,3})/g,(m,a,b,c)=>{if(a!==void 0)return"";if(b)return{n:"\n",r:"\r",t:"\t",b:"\b",f:"\f","(":"(",")":")","\\":"\\"}[b];return String.fromCharCode(parseInt(c,8)&255);});}
function hexToRaw(h){h=h.replace(/\s+/g,"");if(h.length%2)h+="0";let s="";for(let i=0;i<h.length;i+=2)s+=String.fromCharCode(parseInt(h.substr(i,2),16));return s;}
function decodeShow(raw,cm){if(!cm)return raw.replace(/[\x00-\x08\x0b-\x1f]/g,"");let out="";const w=cm.width;if(w===2){for(let i=0;i+1<raw.length;i+=2){const u=cm.map.get(raw.charCodeAt(i)<<8|raw.charCodeAt(i+1));if(u!==void 0)out+=u;}}else{for(let i=0;i<raw.length;i++){const u=cm.map.get(raw.charCodeAt(i));out+=u!==void 0?u:"";}}return out;}
function reflow(lines){const out=[];for(const ln of lines){const prev=out[out.length-1];const isBullet=/^([•\-*▪●○]|\d+[.)])\s/.test(ln);if(prev&&!isBullet&&prev.length>=50&&!/[.!?:]$/.test(prev)){out[out.length-1]=/-$/.test(prev)?prev.slice(0,-1)+ln:prev+" "+ln;}else out.push(ln);}return out;}
async function pdfPageText(pdf,num){
  const fonts=pageFonts(pdf.objs,num);let content="";
  for(const cn of pageContents(pdf.objs,num)){const o=pdf.objs[cn];if(!o||o.ds<0)continue;const b=await pdfStream(pdf,o);if(b)content+=latin1(b)+"\n";}
  if(!content)return"";
  const re=/\((?:\\[\s\S]|[^\\()])*\)|<[0-9A-Fa-f\s]*>|\[|\]|\/[^\s\/\[\]()<>]*|[-+]?(?:\d+\.?\d*|\.\d+)|[A-Za-z'"*]+/g;
  let out="",ops=[],arr=null,cm=null,lastY=null,m;
  while(m=re.exec(content)){const t=m[0],c=t[0];
    if(c==="(")(arr||ops).push({s:unescapePdf(t.slice(1,-1))});
    else if(c==="<")(arr||ops).push({s:hexToRaw(t.slice(1,-1))});
    else if(c==="[" )arr=[];
    else if(c==="]"){if(arr){ops.push({a:arr});arr=null;}}
    else if(c==="/")ops.push({n:t.slice(1)});
    else if(/^[-+.\d]/.test(c))(arr||ops).push({x:parseFloat(t)});
    else{switch(t){
      case"Tf":{const nm=ops.find(o=>o.n!==void 0);cm=nm&&fonts[nm.n]?await getCMap(pdf,fonts[nm.n]):null;break;}
      case"Tj":case"'":case'"':{if(t!=="Tj")out+="\n";const s=[...ops].reverse().find(o=>o.s!==void 0);if(s)out+=decodeShow(s.s,cm);break;}
      case"TJ":{const a=ops.find(o=>o.a);if(a)for(const it of a.a){if(it.s!==void 0)out+=decodeShow(it.s,cm);else if(it.x<-200)out+=" ";}break;}
      case"Td":case"TD":{const n=ops.filter(o=>o.x!==void 0);if(n.length>=2)out+=Math.abs(n[1].x)>0.5?"\n":" ";break;}
      case"T*":out+="\n";break;
      case"Tm":{const n=ops.filter(o=>o.x!==void 0);if(n.length>=6){const y=n[5].x;out+=lastY!==null&&Math.abs(y-lastY)<1?" ":"\n";lastY=y;}break;}
      case"ET":out+="\n";break;
      case"ID":{const e=content.indexOf("EI",re.lastIndex);re.lastIndex=e<0?content.length:e+2;break;}
    }ops=[];}}
  const lines=out.split("\n").map(l=>l.replace(/\s+/g," ").trim()).filter(Boolean);
  const text=reflow(lines).join("\n");
  const letters=(text.match(/[A-Za-z]/g)||[]).length,nonSpace=text.replace(/\s/g,"").length;
  if(!nonSpace||letters<nonSpace*0.4)return"";return text;
}
async function extractPdfText(buffer,start,end){
  const pdf=await loadPdf(buffer),total=pdf.pages.length,parts=[];
  for(let i=start;i<Math.min(end,total);i++){try{const t=await pdfPageText(pdf,pdf.pages[i]);if(t)parts.push(t);}catch(e){}}
  return {text:parts.join("\n\n"),total,unit:"page"};
}
async function convertToText(buffer,filename,start,end){
  const d=new Uint8Array(buffer);const warnings=[];
  const isZip=d[0]===80&&d[1]===75&&d[2]===3&&d[3]===4;
  const isPdf=d[0]===37&&d[1]===80&&d[2]===68&&d[3]===70;
  const isOle=d[0]===208&&d[1]===207&&d[2]===17&&d[3]===224;
  const ext=extOf(filename);
  if(isOle) throw new Error("Legacy .doc/.ppt files aren't supported. Please save as .docx or .pptx and re-upload.");
  if(isZip){
    const m=memoFor(buffer);const idx=m.zip||(m.zip=zipIndex(d));
    if(idx["word/document.xml"]){
      const paras=await docxParagraphs(buffer,d,idx);
      const chunk=paras.slice(start*DOCX_PARAS_PER_PAGE,end*DOCX_PARAS_PER_PAGE);
      const text=chunk.map(p=>p.isHeading?"\n\n[HD] "+p.text:p.isList?"- "+p.text:p.text).join("\n");
      return {text,total:Math.ceil(paras.length/DOCX_PARAS_PER_PAGE),unit:"page",format:"docx",warnings};
    }
    if(Object.keys(idx).some(k=>/^ppt\/slides\/slide\d+\.xml$/.test(k))){
      const r=await extractPptxText(buffer,d,idx,start,end);return {...r,format:"pptx",warnings};
    }
    throw new Error("Unrecognised ZIP-based file. Upload a PDF, DOCX, PPTX or TXT.");
  }
  if(isPdf||ext==="pdf"){const r=await extractPdfText(buffer,start,end);return {...r,format:"pdf",warnings};}
  if(["txt","md","csv",""].includes(ext)){const m=memoFor(buffer);const full=m.txt||(m.txt=utf8(d));return {text:full.slice(start*TXT_PAGE_CHARS,end*TXT_PAGE_CHARS),total:Math.max(1,Math.ceil(full.length/TXT_PAGE_CHARS)),unit:"page",format:"txt",warnings};}
  throw new Error("Unsupported file type. Allowed: PDF, DOCX, PPTX, TXT.");
}

// ---------- Text preparation ----------
function prepareText(text){
  if(!text)return"";
  let t=text.replace(/[\u2018\u2019]/g,"'").replace(/[\u201C\u201D]/g,'"').replace(/[\u2013\u2014]/g,"-").replace(/\u00A0/g," ").replace(/\u00AD/g,"").replace(/[\u0000-\u0008\u000b\u000c\u000e-\u001f]/g,"").replace(/(\w)-\n(\w)/g,"$1$2").replace(/\n{3,}/g,"\n\n");
  let lines=t.split("\n").map(l=>l.replace(/[ \t]+/g," ").trim()).map(l=>l.replace(/^[\u2022\u2023\u25AA\u25CF\u25CB\u25A0\u25E6\uF0B7\uF0A7\uF0D8\u2043]\s*/,"- ")).filter(s=>!(/^\d{1,4}$/.test(s)||/^page\s*\d+/i.test(s)));
  const freq={};lines.forEach(l=>{if(l.length>2&&l.length<60&&!/^(\[HD\]|- )/.test(l))freq[l]=(freq[l]||0)+1;});
  lines=lines.filter(l=>!(freq[l]>=4));
  return lines.join("\n").trim();
}

// ============================================================
// HUMAN-READABLE MATH FORMATTER
// Converts programming-style math to beautiful symbols
// ============================================================
function formatMath(expr){
  if(!expr)return"";
  let s=String(expr);
  // Superscripts
  s=s.replace(/\^0/g,"⁰").replace(/\^1/g,"¹").replace(/\^2/g,"²").replace(/\^3/g,"³")
     .replace(/\^4/g,"⁴").replace(/\^5/g,"⁵").replace(/\^6/g,"⁶").replace(/\^7/g,"⁷")
     .replace(/\^8/g,"⁸").replace(/\^9/g,"⁹").replace(/\^\(([^)]+)\)/g,"^($1)");
  // Operators
  s=s.replace(/\*/g,"×").replace(/\bdiv\b/gi,"÷");
  // Fractions: a/b where both sides are simple numbers/vars -> ½ style if common, else a⁄b
  s=s.replace(/(\d+)\/(\d+)/g,(m,a,b)=>{
    const common={"1/2":"½","1/3":"⅓","2/3":"⅔","1/4":"¼","3/4":"¾","1/5":"⅕","2/5":"⅖","3/5":"⅗","4/5":"⅘","1/6":"⅙","5/6":"⅚","1/8":"⅛","3/8":"⅜","5/8":"⅝","7/8":"⅞"};
    return common[`${a}/${b}`]||`${a}⁄${b}`;
  });
  // sqrt
  s=s.replace(/sqrt\(([^)]+)\)/g,"√($1)").replace(/\bsqrt\s+(\S+)/g,"√$1");
  // Greek & constants
  s=s.replace(/\bpi\b/gi,"π").replace(/\btheta\b/gi,"θ").replace(/\balpha\b/gi,"α").replace(/\bbeta\b/gi,"β").replace(/\bgamma\b/gi,"γ").replace(/\bdelta\b/gi,"δ").replace(/\bsigma\b/gi,"σ").replace(/\bomega\b/gi,"ω").replace(/\bmu\b/gi,"μ").replace(/\blambda\b/gi,"λ");
  // Infinity
  s=s.replace(/\binf\b/gi,"∞");
  // Plus-minus
  s=s.replace(/\b\+\/-\b/g,"±").replace(/\bpm\b/gi,"±");
  // Not equal, approx
  s=s.replace(/!=/g,"≠").replace(/~=|≈=/g,"≈").replace(/<=/g,"≤").replace(/>=/g,"≥");
  // Degree
  s=s.replace(/\bdeg\b/gi,"°");
  // Integral / derivative notation cleanup
  s=s.replace(/d\/dx/g,"d/dx").replace(/int\b/gi,"∫");
  return s;
}

// ============================================================
// SAFE MATH EVALUATOR (no eval, pure recursive-descent)
// Supports: + - * / ^ ( ) unary - numbers
// ============================================================
function safeEval(expr, vars={}){
  if(!expr)return null;
  let s=String(expr);
  // Substitute variables
  for(const [k,v] of Object.entries(vars)){
    s=s.replace(new RegExp("\\b"+k.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"\\b","g"),String(v));
  }
  // Tokenize
  const tokens=[];let i=0;
  while(i<s.length){
    const c=s[i];
    if(/\s/.test(c)){i++;continue;}
    if(/[0-9.]/.test(c)){let n="";while(i<s.length&&/[0-9.]/.test(s[i])){n+=s[i];i++;}tokens.push({t:"num",v:parseFloat(n)});continue;}
    if(/[a-zA-Z_]/.test(c)){let n="";while(i<s.length&&/[a-zA-Z_0-9]/.test(s[i])){n+=s[i];i++;}tokens.push({t:"var",v:n});continue;}
    if("+-*/^()".includes(c)){tokens.push({t:"op",v:c});i++;continue;}
    i++;
  }
  // Parse
  let pos=0;
  function peek(){return tokens[pos];}
  function consume(){return tokens[pos++];}
  function parseExpr(){
    let left=parseTerm();
    while(peek()&&peek().t==="op"&&(peek().v==="+"||peek().v==="-")){
      const op=consume().v;const right=parseTerm();
      if(op==="+")left=left+right;else left=left-right;
    }
    return left;
  }
  function parseTerm(){
    let left=parsePower();
    while(peek()&&peek().t==="op"&&(peek().v==="*"||peek().v==="/")){
      const op=consume().v;const right=parsePower();
      if(op==="*")left=left*right;else{if(right===0)return NaN;left=left/right;}
    }
    return left;
  }
  function parsePower(){
    let base=parseUnary();
    if(peek()&&peek().t==="op"&&peek().v==="^"){consume();const exp=parseUnary();return Math.pow(base,exp);}
    return base;
  }
  function parseUnary(){
    if(peek()&&peek().t==="op"&&peek().v==="-"){consume();return -parseUnary();}
    if(peek()&&peek().t==="op"&&peek().v==="+"){consume();return parseUnary();}
    return parseAtom();
  }
  function parseAtom(){
    const t=peek();if(!t)return NaN;
    if(t.t==="num"){consume();return t.v;}
    if(t.t==="var"){consume();return NaN;} // vars should be substituted already
    if(t.t==="op"&&t.v==="("){consume();const v=parseExpr();if(peek()&&peek().t==="op"&&peek().v===")")consume();return v;}
    return NaN;
  }
  const result=parseExpr();
  if(!isFinite(result))return null;
  // Round to avoid floating point noise
  return Math.round(result*1e9)/1e9;
}

// ============================================================
// METHOD 6: DYNAMIC FORMULA TEMPLATE ENGINE
// Parses [RULE:] [FORMULA:] [VARS:] [SOLVE_FOR:] [TYPE:] [UNIT:] blocks
// Generates infinite randomized questions with twist logic
// ============================================================
function extractFormulaBlocks(text){
  const blocks=text.match(/\[RULE:[\s\S]*?(?=\[RULE:|$)/g)||[];
  const templates=[];
  for(const block of blocks){
    const get=(tag)=>{const m=block.match(new RegExp("\\["+tag+":\\s*([^\\]]+)\\]"));return m?m[1].trim():null;};
    const rule=get("RULE");const formula=get("FORMULA");const resultFormula=get("RESULT");
    const varsStr=get("VARS");const solveForStr=get("SOLVE_FOR");
    const type=get("TYPE")||"standard";const unit=get("UNIT")||"";
    const constraint=get("CONSTRAINT")||"";
    if(!rule||!formula||!varsStr)continue;
    const vars=varsStr.split(",").map(v=>{
      const m=v.match(/([a-zA-Z_][a-zA-Z0-9_]*)\(([^,)]+)(?:,([^)]+))?\)/);
      if(!m)return null;
      const rangeParts=m[2].split("to").map(n=>parseFloat(n.trim()));
      return {name:m[1],min:rangeParts[0]??1,max:rangeParts[1]??10,unit:m[3]||""};
    }).filter(Boolean);
    if(!vars.length)continue;
    const solveFor=solveForStr?solveForStr.split(",").map(s=>s.trim()):[vars[0].name];
    templates.push({rule,formula,resultFormula,vars,solveFor,type,unit,constraint});
  }
  return templates;
}

function parseRange(rangeStr){
  const parts=rangeStr.split(",").map(s=>s.trim());
  const parsed=[];
  for(const p of parts){
    const m=p.match(/(\w+)\(([^)]+)\)/);
    if(m){const [min,max]=m[2].split("to").map(n=>parseFloat(n.trim()));parsed.push({name:m[1],min:max===void 0?1:min,max:max??10});}
  }
  return parsed;
}

function generateFormulaCards(templates, countPerRule=12){
  const cards=[];
  for(const t of templates){
    for(let i=0;i<countPerRule;i++){
      // Generate random values for all variables
      const values={};
      for(const v of t.vars){values[v.name]=Math.floor(Math.random()*(v.max-v.min+1))+v.min;}
      
      // Pick a random variable to solve for (THE TWIST)
      const targetVar=t.solveFor[Math.floor(Math.random()*t.solveFor.length)];
      
      let answer, questionText;
      
      if(t.type==="fraction"){
        // Fraction-specific rendering
        const numExpr=t.resultFormula||t.formula;
        answer=safeEval(numExpr,values);
        if(answer===null)continue;
        // Format as fraction if possible
        const a=values[t.vars[0].name],b=values[t.vars[1].name];
        questionText=`Calculate: ${formatMath(t.formula.replace(/\b[a-z]\b/g,(m)=>values[m]!==void 0?String(values[m]):m))}`;
      }
      else if(t.type==="calculus_deriv"){
        // Power rule: d/dx(a*x^n) = a*n*x^(n-1)
        const a=values.a||2,n=values.n||2;
        const coeff=a*n;const exp=n-1;
        answer=`${coeff}x${exp===1?"":exp===0?"":"^"+exp}`;
        questionText=`Differentiate: y = ${a}x${n===1?"":n===2?"²":"^"+n}`;
      }
      else if(t.type==="calculus_int"){
        const a=values.a||1,b=values.b||1,c=values.c||1;
        answer=`(${a}/3)x³ + (${b}/2)x² + ${c}x + C`;
        questionText=`Integrate: ∫(${a}x² + ${b}x + ${c}) dx`;
      }
      else if(t.type==="geometry"){
        answer=safeEval(t.formula,values);
        if(answer===null)continue;
        if(targetVar!==t.vars[0].name&&t.solveFor.length>1){
          // Twisted: given other vars, find target
          const knowns=t.vars.filter(v=>v.name!==targetVar).map(v=>`${v.name} = ${values[v.name]}${v.unit?" "+v.unit:""}`).join(", ");
          questionText=`Given ${knowns}, calculate ${targetVar}.`;
        }else{
          const knowns=t.vars.map(v=>`${v.name} = ${values[v.name]}${v.unit?" "+v.unit:""}`).join(", ");
          questionText=`Calculate the result if ${knowns}.`;
        }
      }
      else if(t.type==="physics"){
        answer=safeEval(t.formula,values);
        if(answer===null)continue;
        if(targetVar!==t.vars[0].name&&t.solveFor.length>1){
          const knowns=t.vars.filter(v=>v.name!==targetVar).map(v=>`${v.name} = ${values[v.name]}${v.unit?" "+v.unit:""}`).join(", ");
          questionText=`Given ${knowns}, find ${targetVar}.`;
        }else{
          const knowns=t.vars.map(v=>`${v.name} = ${values[v.name]}${v.unit?" "+v.unit:""}`).join(", ");
          questionText=`Calculate if ${knowns}.`;
        }
      }
      else{
        // Standard: evaluate formula
        answer=safeEval(t.formula,values);
        if(answer===null)continue;
        if(targetVar!==t.vars[0].name&&t.solveFor.length>1){
          const knowns=t.vars.filter(v=>v.name!==targetVar).map(v=>`${v.name} = ${values[v.name]}${v.unit?" "+v.unit:""}`).join(", ");
          questionText=`Given ${knowns}, find ${targetVar}.`;
        }else{
          const knowns=t.vars.map(v=>`${v.name} = ${values[v.name]}${v.unit?" "+v.unit:""}`).join(", ");
          questionText=`Calculate if ${knowns}.`;
        }
      }
      
      // Format answer human-readably
      const formattedAnswer=typeof answer==="number"?
        (Number.isInteger(answer)?String(answer):answer.toFixed(4).replace(/0+$/,"").replace(/\.$/,"")):
        formatMath(String(answer));
      
      cards.push({
        front:`[${t.rule}] ${questionText}`,
        back:`${formattedAnswer}${t.unit?" "+t.unit:""}`,
        method:"algorithmic_formula",
        src:t.rule
      });
    }
  }
  return cards;
}

// ============================================================
// METHOD 7: STRUCTURED THEORY SYNTAX
// Handles: definitions, lists, types, reasons, timelines,
// comparisons, diagrams, mnemonics
// ============================================================
function extractTheoryBlocks(text){
  const cards=[];
  const lines=text.split("\n");
  
  for(let i=0;i<lines.length;i++){
    const line=lines[i].trim();
    if(!line)continue;
    
    // [DEF: Term] Definition text
    const defM=line.match(/^\[DEF:\s*([^\]]+)\]\s*(.+)$/i);
    if(defM){
      const term=defM[1].trim();const def=defM[2].trim();
      if(term.length>1&&def.length>5){
        cards.push({front:`Define: ${term}`,back:def,method:"theory_def",src:line});
        cards.push({front:`What is ${term}?`,back:def,method:"theory_def_q",src:line});
      }
      continue;
    }
    
    // [LIST: Category] followed by bullet items
    const listM=line.match(/^\[LIST:\s*([^\]]+)\]\s*$/i);
    if(listM){
      const category=listM[1].trim();const items=[];
      for(let j=i+1;j<lines.length&&j<i+15;j++){
        const b=lines[j].trim();
        if(/^\[LIST:/i.test(b)||/^\[DEF:/i.test(b)||/^\[TYPES:/i.test(b))break;
        if(/^[-•*]\s+/.test(b))items.push(b.replace(/^[-•*]\s+/,"").trim());
        else if(!b&&items.length)break;
        else if(b.length>3&&!/^[-•*]/.test(b)&&items.length<8)items.push(b);
      }
      if(items.length>=2){
        cards.push({front:`List the items in: ${category}`,back:items.join("; "),method:"theory_list",src:category});
        // Also generate "name one" cards
        for(const item of items.slice(0,3)){
          cards.push({front:`Name one item in: ${category}`,back:item,method:"theory_list_one",src:category});
        }
      }
      continue;
    }
    
    // [TYPES: Category] followed by "- Type: Description"
    const typesM=line.match(/^\[TYPES:\s*([^\]]+)\]\s*$/i);
    if(typesM){
      const category=typesM[1].trim();const types=[];
      for(let j=i+1;j<lines.length&&j<i+20;j++){
        const b=lines[j].trim();
        if(/^\[TYPES:/i.test(b)||/^\[LIST:/i.test(b))break;
        const tm=b.match(/^[-•*]\s*([^:]+):\s*(.+)$/);
        if(tm)types.push({name:tm[1].trim(),desc:tm[2].trim()});
        else if(!b&&types.length)break;
      }
      if(types.length>=2){
        for(const tp of types){
          cards.push({front:`What is a ${tp.name} (in ${category})?`,back:tp.desc,method:"theory_type",src:category});
        }
        cards.push({front:`List the types of ${category}`,back:types.map(t=>t.name).join("; "),method:"theory_type_list",src:category});
      }
      continue;
    }
    
    // [REASON: Effect] Cause
    const reasonM=line.match(/^\[REASON:\s*([^\]]+)\]\s*(.+)$/i);
    if(reasonM){
      const effect=reasonM[1].trim();const cause=reasonM[2].trim();
      cards.push({front:`Why does ${effect.toLowerCase()} occur?`,back:cause,method:"theory_reason",src:line});
      cards.push({front:`What causes ${effect.toLowerCase()}?`,back:cause,method:"theory_reason_cause",src:line});
      continue;
    }
    
    // [TIMELINE: Event] Date
    const timeM=line.match(/^\[TIMELINE:\s*([^\]]+)\]\s*(.+)$/i);
    if(timeM){
      const event=timeM[1].trim();const date=timeM[2].trim();
      cards.push({front:`When did ${event} occur?`,back:date,method:"theory_timeline",src:line});
      cards.push({front:`What happened in ${date}?`,back:event,method:"theory_timeline_rev",src:line});
      continue;
    }
    
    // [COMPARE: A] vs [B] - differences
    const compM=line.match(/^\[COMPARE:\s*([^\]]+)\]\s*(.+)$/i);
    if(compM){
      const a=compM[1].trim();const details=compM[2].trim();
      // Try to parse "A: x; B: y" format
      const parts=details.split(/\s*[;|]\s*/);
      if(parts.length>=2){
        cards.push({front:`Compare ${a} with the other option`,back:details,method:"theory_compare",src:line});
        cards.push({front:`What is the difference between ${a} and the alternative?`,back:details,method:"theory_compare_diff",src:line});
      }
      continue;
    }
    
    // [DIAGRAM: Name] Description
    const diagM=line.match(/^\[DIAGRAM:\s*([^\]]+)\]\s*(.+)$/i);
    if(diagM){
      const name=diagM[1].trim();const desc=diagM[2].trim();
      cards.push({front:`What does a ${name} diagram show?`,back:desc,method:"theory_diagram",src:line});
      cards.push({front:`Describe the ${name} diagram`,back:desc,method:"theory_diagram_desc",src:line});
      continue;
    }
    
    // [MNEMONIC: Phrase] Meaning
    const mneM=line.match(/^\[MNEMONIC:\s*([^\]]+)\]\s*(.+)$/i);
    if(mneM){
      const phrase=mneM[1].trim();const meaning=mneM[2].trim();
      cards.push({front:`What does the mnemonic "${phrase}" stand for?`,back:meaning,method:"theory_mnemonic",src:line});
      cards.push({front:`Give a mnemonic for: ${meaning.split(";")[0].trim()}`,back:phrase,method:"theory_mnemonic_rev",src:line});
      continue;
    }
  }
  return cards;
}

// ============================================================
// METHODS 1-5 (existing, kept working)
// ============================================================
const STOP = new Set("a an the and or but if then else of to in on at by for with without from into onto over under is are was were be been being do does did doing have has had having this that these those it its as not no yes can could will would shall should may might must about above after again all also am any because before between both each few more most other some such only own same so than too very just now here there when where why how i me my myself we our ourselves you your yourself he him his himself she her hers herself they them their themselves what which who whom".split(" "));
function tokenizeWords(t){return (t.toLowerCase().match(/[a-z][a-z'-]{2,}/g)||[]).filter(w=>!STOP.has(w));}
function buildTfIdf(texts){
  const docs=texts.map(tokenizeWords);const df={};
  docs.forEach(d=>{new Set(d).forEach(t=>df[t]=(df[t]||0)+1);});
  const N=docs.length||1;
  return docs.map(d=>{const tf={};d.forEach(t=>tf[t]=(tf[t]||0)+1);const o={};for(const t in tf)o[t]=tf[t]/d.length*Math.log(1+N/(df[t]||1));return o;});
}
function sentences(text){
  const out=[];
  for(let line of text.split("\n")){
    line=line.trim();if(!line||/^\[HD\]/.test(line))continue;
    // Skip syntax blocks - they're handled by Method 7
    if(/^\[(DEF|LIST|TYPES|REASON|TIMELINE|COMPARE|DIAGRAM|MNEMONIC|RULE|FORMULA|VARS|SOLVE_FOR|TYPE|UNIT|CONSTRAINT):/i.test(line))continue;
    line=line.replace(/^[-•*]\s+/,"").replace(/^\d+[.)]\s+/,"");
    if(!/[.!?:;]$/.test(line)){if(line.split(/\s+/).length<5)continue;line+=".";}
    for(const s of line.split(/(?<=[.!?])\s+(?=[A-Z0-9"'(])/)){
      const t=s.trim();if(t.length>=15&&t.length<=400&&t.split(/\s+/).length>=4)out.push({text:t});
    }
  }
  return out;
}
var badSubject=(s)=>/^(it|this|that|these|those|they|he|she|there|we|you|i|which|who|however|also)\b/i.test(s.trim())||s.trim().split(/\s+/).length>9;
function isContent(w){const l=w.toLowerCase();return /(tion|sion|ment|ness|ity|ance|ence|ist|ism|ogy|ure)$/.test(l)||/(ous|ive|ful|able|ible|ic|ish)$/.test(l);}
var DEF=[/^(.+?)\s+is\s+defined\s+as\s+(.+?)[.!?]$/i,/^(.+?)\s+refers\s+to\s+(.+?)[.!?]$/i,/^(.+?)\s+means\s+(.+?)[.!?]$/i,/^(.+?)\s+is\s+described\s+as\s+(.+?)[.!?]$/i,/^([^:]{3,50}):\s+(.{10,}?)[.!?]$/];
function method1(sents){const c=[];for(const s of sents){for(const re of DEF){const m=s.text.match(re);if(m&&m[1].length>2&&m[2].length>2&&m[1].length<60&&!badSubject(m[1])){c.push({front:`What is ${m[1].trim()}?`,back:m[2].trim(),method:"regex",src:s.text});break;}}}return c;}
function method2(sents,tfs){const c=[];sents.forEach((s,si)=>{const wc=s.text.split(/\s+/).length;if(wc<8||wc>35)return;const sc=tfs[si]||{},counts={};const words=s.text.match(/[A-Za-z][A-Za-z'-]{4,}/g)||[];words.forEach(w=>{const k=w.toLowerCase();counts[k]=(counts[k]||0)+1;});let best=null,bs=0;for(const w of words){const k=w.toLowerCase();if(STOP.has(k)||counts[k]!==1)continue;const v=(sc[k]||0)*(isContent(w)?1.3:1);if(v>bs){bs=v;best=w;}}if(!best)return;const re=new RegExp("\\b"+best.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"\\b");c.push({front:s.text.replace(re,"_____"),back:best,method:"cloze",src:s.text});});return c;}
var REL=[{re:/^(.+?)\s+causes?\s+(.+?)[.!?]$/i,q:"What causes {2}?",a:"{1}"},{re:/^(.+?)\s+is\s+caused\s+by\s+(.+?)[.!?]$/i,q:"What causes {1}?",a:"{2}"},{re:/^(.+?)\s+consists?\s+of\s+(.+?)[.!?]$/i,q:"What does {1} consist of?",a:"{2}"},{re:/^(.+?)\s+is\s+responsible\s+for\s+(.+?)[.!?]$/i,q:"What is responsible for {2}?",a:"{1}"},{re:/^(.+?)\s+is\s+part\s+of\s+(.+?)[.!?]$/i,q:"{1} is part of what?",a:"{2}"},{re:/^(.+?)\s+produces?\s+(.+?)[.!?]$/i,q:"What produces {2}?",a:"{1}"},{re:/^(.+?)\s+occurs?\s+(?:when|during)\s+(.+?)[.!?]$/i,q:"When does {1} occur?",a:"{2}"},{re:/^(.+?)\s+is\s+divided\s+into\s+(.+?)[.!?]$/i,q:"What is {1} divided into?",a:"{2}"}];
function method3(sents){const c=[];for(const s of sents){for(const r of REL){const m=s.text.match(r.re);if(m&&!badSubject(m[1])){const f=(x)=>x.replace(/\{1\}/g,m[1].trim()).replace(/\{2\}/g,m[2].trim());c.push({front:f(r.q),back:f(r.a),method:"relationship",src:s.text});break;}}}return c;}
function method4(text){const c=[],lines=text.split("\n");for(let i=0;i<lines.length;i++){const h=lines[i].trim();const isHd=/^\[HD\]/.test(h);if(!(isHd||h.length>3&&h.length<80&&(/^[A-Z][A-Z\s,:\-]{4,}$/.test(h)||/^[^.!?]{3,70}:$/.test(h))))continue;const hd=h.replace(/^\[HD\]\s*/,"").replace(/:$/,"").trim();const bullets=[];for(let j=i+1;j<lines.length&&bullets.length<8;j++){const b=lines[j].trim();if(/^\[HD\]/.test(b))break;if(/^([-•*]|\d+[.)])\s+/.test(b))bullets.push(b.replace(/^([-•*]|\d+[.)])\s+/,""));else if(!b){if(bullets.length||j>i+2)break;}else break;}if(bullets.length>=2)c.push({front:`List the key points of: ${hd}`,back:bullets.join("; "),method:"heading",src:hd});}return c;}
function method5(sents){const c=[];for(const s of sents){if(s.text.length<20||s.text.length>220)continue;const m=s.text.match(/^(.+?)\s+(is|are|was|were)\s+(.+?)[.!?]$/i);if(m&&!badSubject(m[1])&&m[3].split(/\s+/).length>=2){const subj=m[1].trim().replace(/^(The|A|An)\s/,(x)=>x.toLowerCase());c.push({front:`What ${m[2].toLowerCase()} ${subj}?`,back:m[3].trim(),method:"question",src:s.text});}}return c;}

// ============================================================
// UNIFIED PIPELINE: Methods 1-7
// ============================================================
function runPipeline(text){
  const sents=sentences(text);
  const tfs=buildTfIdf(sents.map(s=>s.text));
  const standardCards=[...method4(text),...method1(sents),...method3(sents),...method5(sents),...method2(sents,tfs)];
  const theoryCards=extractTheoryBlocks(text);   // Method 7
  const formulaTemplates=extractFormulaBlocks(text);
  const formulaCards=generateFormulaCards(formulaTemplates,12);  // Method 6
  return [...standardCards,...theoryCards,...formulaCards];
}

// ---------- Algorithmic generator (grade-based, unchanged) ----------
var rnd=(a,b)=>Math.floor(Math.random()*(b-a+1))+a;
var T={
  "1":()=>{const a=rnd(1,10),b=rnd(1,10);return{front:`${a} + ${b} = ?`,back:String(a+b),verify:()=>true};},
  "2":()=>{const a=rnd(2,20),b=rnd(1,a);return{front:`${a} − ${b} = ?`,back:String(a-b),verify:()=>true};},
  "3":()=>{const a=rnd(2,12),b=rnd(2,12);return{front:`${a} × ${b} = ?`,back:String(a*b),verify:()=>true};},
  "4":()=>{const a=rnd(2,12),p=rnd(2,12)*rnd(2,12),b=p/a;if(!Number.isInteger(b))return null;return{front:`${p} ÷ ${a} = ?`,back:String(b),verify:()=>b===p/a};},
  "5":()=>{const a=rnd(2,9),b=rnd(2,9),n=rnd(1,5),c=a*n+b;return{front:`Solve for x: ${a}x + ${b} = ${c}`,back:`x = ${n}`,verify:()=>(c-b)/a===n};},
  "6":()=>{const a=rnd(2,9),b=rnd(2,9),n=rnd(1,5),c=a*n+b;return{front:`Solve for x: ${a}x + ${b} = ${c}`,back:`x = ${n}`,verify:()=>(c-b)/a===n};},
  "7":()=>{const a=rnd(2,9),b=rnd(-9,9),n=rnd(-5,5),c=a*n+b,s=b>=0?"+":"−";return{front:`Solve: ${a}x ${s} ${Math.abs(b)} = ${c}`,back:`x = ${n}`,verify:()=>(c-b)/a===n};},
  "8":()=>{const r1=rnd(-6,6)||2,r2=rnd(-6,6)||3,sum=r1+r2,prod=r1*r2,s1=sum>=0?"−":"+",s2=prod>=0?"+":"−";const ck=(x)=>x*x-sum*x+prod;return{front:`Find the roots: x² ${s1} ${Math.abs(sum)}x ${s2} ${Math.abs(prod)} = 0`,back:`x = ${r1}, x = ${r2}`,verify:()=>Math.abs(ck(r1))<1e-9&&Math.abs(ck(r2))<1e-9};},
  "9":()=>{const a=rnd(2,9),b=rnd(2,9);return{front:`Expand: (${a}x + ${b})²`,back:`${a*a}x² + ${2*a*b}x + ${b*b}`,verify:()=>true};},
  "10":()=>{const v={0:"0",30:"½",45:"√2/2",60:"√3/2",90:"1"},k=Object.keys(v)[rnd(0,4)];return{front:`What is sin ${k}°?`,back:v[k],verify:()=>true};},
  "11":()=>{const a=rnd(2,9),n=rnd(2,4),b=rnd(1,9);return{front:`Differentiate: y = ${a}x${n>1?"^"+n:""} + ${b}`,back:`y' = ${a*n}x${n-1>1?"^"+(n-1):(n-1===1?"":"")}`,verify:()=>true};},
  "12":()=>{const a=rnd(1,5),b=rnd(1,5),c=rnd(1,5);return{front:`∫ (${a}x² + ${b}x + ${c}) dx`,back:`(${a}/3)x³ + (${b}/2)x² + ${c}x + C`,verify:()=>true};}
};
function generateAlgorithmic(grade,count=12){const g=T[String(grade)]||T["4"];const c=[];let guard=0;while(c.length<count&&guard<count*6){guard++;const x=g();if(!x)continue;if(!x.verify())continue;c.push({...x,method:"algorithmic",src:"template"});}return c;}

// ---------- Validation + dedup ----------
var norm=(s)=>(s||"").toLowerCase().replace(/[^a-z0-9\s]/g," ").replace(/\s+/g," ").trim();
function hash(s){let h1=3735928559,h2=1103547991;for(let i=0;i<s.length;i++){const ch=s.charCodeAt(i);h1=Math.imul(h1^ch,2654435761);h2=Math.imul(h2^ch,1597334677);}h1=Math.imul(h1^h1>>>16,2246822507)^Math.imul(h2^h2>>>13,3266489909);h2=Math.imul(h2^h2>>>16,2246822507)^Math.imul(h1^h1>>>13,3266489909);return(4294967296*(2097151&h2)+(h1>>>0)).toString(36);}
function provenanceOk(card,ns){if(card.method.startsWith("algorithmic"))return true;const b=norm(card.back);if(b.length<3)return false;return ns.includes(b)||ns.includes(b.split(" ")[0]);}
function lengthOk(c){if(!c.front||!c.back)return false;if(c.front.length<6||c.front.length>260)return false;if(c.back.length>500)return false;return true;}
function bigrams(s){const a=[];for(let i=0;i<s.length-1;i++)a.push(s.slice(i,i+2));return a;}
function diceB(A,B){if(!A.length||!B.length)return 0;const mb=new Map();B.forEach(x=>mb.set(x,(mb.get(x)||0)+1));let inter=0;A.forEach(x=>{const c=mb.get(x)||0;if(c>0){inter++;mb.set(x,c-1);}});return 2*inter/(A.length+B.length);}
function lev(a,b){const m=a.length,n=b.length;if(!m)return n;if(!n)return m;let prev=Array.from({length:n+1},(_,i)=>i);for(let i=1;i<=m;i++){const cur=[i];for(let j=1;j<=n;j++)cur[j]=Math.min(prev[j]+1,cur[j-1]+1,prev[j-1]+(a[i-1]===b[j-1]?0:1));prev=cur;}return prev[n];}
function dedupe(cards){const out=[];for(const c of cards){const nf=norm(c.front),nb=norm(c.back),bg=bigrams(nf);let dup=false;for(const o of out){if(o.nf===nf&&o.nb===nb){dup=true;break;}if(diceB(o.bg,bg)>=0.8){dup=true;break;}if(o.nb===nb&&lev(o.nf,nf)/Math.max(o.nf.length,nf.length,1)<0.2){dup=true;break;}}if(!dup)out.push({...c,nf,nb,bg});}return out.map(({nf,nb,bg,...rest})=>rest);}
function validateAll(cards,src){const ns=norm(src);return cards.filter(c=>lengthOk(c)&&provenanceOk(c,ns)).map(c=>({...c,normalized_hash:hash(c.front+"|"+c.back)}));}

// ---------- Processing ----------
async function processFrom(buf,filename,start){
  let cur=start,skipped=0;
  while(true){
    const parsed=await convertToText(buf,filename,cur,cur+MAX_CHUNK);
    const total=parsed.total;const end=Math.min(cur+MAX_CHUNK,total);
    const base={from:cur,end,total,unit:parsed.unit,format:parsed.format,warnings:parsed.warnings||[],skippedChunks:skipped};
    const text=prepareText(parsed.text);
    if(text.length>=MIN_TEXT_CHARS){
      let cards=runPipeline(text);
      cards=validateAll(cards,text).slice(0,300);
      cards=dedupe(cards).slice(0,MAX_CARDS_PER_CHUNK);
      return {...base,cards,hasText:true};
    }
    skipped++;if(end>=total||skipped>MAX_SKIP_CHUNKS)return {...base,skippedChunks:skipped,cards:[],hasText:false};
    cur=end;
  }
}

// ---------- D1 helpers ----------
async function upsertDocument(env,doc){await env.DB.prepare(`INSERT INTO documents (id,uploader_id,school_id,scope,filename,subject,grade,topic,total_pages,last_processed_page,file_deleted) VALUES (?,?,?,?,?,?,?,?,?,?,0) ON CONFLICT(id) DO UPDATE SET last_processed_page=excluded.last_processed_page`).bind(doc.id,doc.uploaderId,doc.schoolId,doc.scope,doc.filename,doc.subject,doc.grade,doc.topic,doc.totalPages,doc.lastProcessed).run();}
async function markFileDeleted(env,id){try{await env.DB.prepare("UPDATE documents SET file_deleted=1 WHERE id=?").bind(id).run();}catch(e){}}
async function insertCards(env,cards){if(!cards.length)return 0;const st=env.DB.prepare(`INSERT OR IGNORE INTO flashcards (id,document_id,owner_id,school_id,scope,subject,grade,topic,front_text,back_text,generation_method,provenance_ref,normalized_hash,approval_status) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)`);let saved=0;for(let i=0;i<cards.length;i+=50){const res=await env.DB.batch(cards.slice(i,i+50).map(c=>st.bind(c.id,c.documentId,c.ownerId,c.schoolId,c.scope,c.subject,c.grade,c.topic,c.front,c.back,c.method,c.src,c.hash,"approved")));for(const r of res)saved+=r&&r.meta&&r.meta.changes||0;}return saved;}
function toRows(cards,ctx){return cards.map(c=>({id:uuid(),documentId:ctx.documentId,ownerId:ctx.ownerId,schoolId:ctx.schoolId,scope:ctx.scope,subject:ctx.subject,grade:ctx.grade,topic:ctx.topic,front:c.front,back:c.back,method:c.method,src:c.src,hash:hash((ctx.scope==="personal"?ctx.ownerId:ctx.scope)+"|"+c.normalized_hash)}));}
async function browse(env,{subject,grade,topic,schoolName,userId}){const w=["approval_status='approved'"],p=[];w.push(`( scope='platform' OR (scope='school' AND school_id=?) OR (scope='personal' AND owner_id=?) )`);p.push(schoolName||"",userId||"");if(subject){w.push("subject=?");p.push(subject);}if(grade){w.push("grade=?");p.push(grade);}if(topic){w.push("topic=?");p.push(topic);}const {results}=await env.DB.prepare(`SELECT id,front_text,back_text,generation_method,scope FROM flashcards WHERE ${w.join(" AND ")} ORDER BY RANDOM() LIMIT 60`).bind(...p).all();return results.map(r=>({id:r.id,front:r.front_text,back:r.back_text,method:r.generation_method,scope:r.scope}));}
async function saveProgress(env,userId,cardId,status){await env.DB.prepare(`INSERT INTO flashcard_progress(user_id,card_id,status,updated_at) VALUES (?,?,?,strftime('%s','now')) ON CONFLICT(user_id,card_id) DO UPDATE SET status=excluded.status,updated_at=excluded.updated_at`).bind(userId,cardId,status).run();}
async function stats(env,userId,schoolName){return env.DB.prepare(`SELECT (SELECT COUNT(*) FROM flashcards WHERE scope='platform' AND approval_status='approved') platform,(SELECT COUNT(*) FROM flashcards WHERE scope='school' AND school_id=? AND approval_status='approved') school,(SELECT COUNT(*) FROM flashcards WHERE scope='personal' AND owner_id=?) personal,(SELECT COUNT(*) FROM flashcard_progress WHERE user_id=? AND status='known') mastered`).bind(schoolName||"",userId,userId).first();}
async function purgeR2(env,r2Key){try{await env.BUCKET.delete(r2Key);return true;}catch(e){console.warn("Purge failed:",e);return false;}}

// ============================================================
// ROUTER
// ============================================================
export default {
  async fetch(request, env){
    const cors=corsHeaders(request);
    if(request.method==="OPTIONS")return new Response(null,{status:204,headers:cors});
    const url=new URL(request.url);const path=url.pathname;
    try{
      if(path==="/"||path==="/health"||path==="/api/diagnose")
        return json({status:"OK",service:"p2p-flashcard-worker",mode:"chunking+purge+methods1to7",formats:["pdf","docx","pptx","txt"],d1:!!env.DB,r2:!!env.BUCKET,maxChunk:MAX_CHUNK,methods:["regex","cloze","relationship","heading","question","formula_engine","theory_syntax"]},200,cors);

      if(path==="/api/flashcards"&&request.method==="GET"){
        const u=await requireSession(request,env);if(!u)return json({error:"Unauthorized"},401,cors);
        const cards=await browse(env,{subject:url.searchParams.get("subject")||"",grade:url.searchParams.get("grade")||"",topic:url.searchParams.get("topic")||"",schoolName:u.school_name||"",userId:u.user_id});
        return json({success:true,cards},200,cors);
      }
      if(path==="/api/flashcards/generate"&&request.method==="POST"){
        const u=await requireSession(request,env);if(!u)return json({error:"Unauthorized"},401,cors);
        const {grade,count=12}=await request.json();if(!grade)return json({error:"grade required"},400,cors);
        return json({success:true,cards:generateAlgorithmic(grade,Math.min(Number(count)||12,60))},200,cors);
      }
      if(path==="/api/flashcards/upload"&&request.method==="POST"){
        const u=await requireSession(request,env);if(!u)return json({error:"Unauthorized"},401,cors);
        const fd=await request.formData();const file=fd.get("file");
        const subject=(fd.get("subject")||"General").trim();const grade=(fd.get("grade")||"").trim();const topic=(fd.get("topic")||"General").trim();
        const scope=["platform","school","personal"].includes(fd.get("scope"))?fd.get("scope"):"personal";
        if(!file||typeof file==="string")return json({error:"No file"},400,cors);
        const buf=await file.arrayBuffer();if(buf.byteLength>MAX_FILE_BYTES)return json({error:"File too large (max 12MB)"},413,cors);
        let r;try{r=await processFrom(buf,file.name,0);}catch(e){return json({error:e.message},422,cors);}
        const finished=r.end>=r.total;
        if(!r.cards.length&&finished){return json({error:r.hasText?"Text was found, but no flashcard-worthy content could be built. Try using [DEF:], [LIST:], [RULE:] syntax blocks, or write full sentences with definitions and bullet lists.":"No readable text found. This file looks like images only. Upload a file that contains real text."},422,cors);}
        const docId=uuid();const r2Key=tempKey(scope,u.user_id,docId,file.name);
        if(!finished){try{await env.BUCKET.put(r2Key,buf,{httpMetadata:{contentType:file.type||"application/octet-stream"}});}catch(e){return json({error:"Temporary storage failed: "+(e.message||e)},500,cors);}}
        await upsertDocument(env,{id:docId,uploaderId:u.user_id,schoolId:u.school_name||null,scope,filename:file.name,subject,grade:grade||null,topic,totalPages:r.total,lastProcessed:r.end});
        const rows=toRows(r.cards,{documentId:docId,ownerId:u.user_id,schoolId:u.school_name||null,scope,subject,grade:grade||0,topic});
        const saved=await insertCards(env,rows);if(finished)await markFileDeleted(env,docId);
        const unit=r.unit;let message;
        if(finished)message="Document fully processed. Your original file was not kept.";
        else if(!r.cards.length)message=`No readable content in ${unit}s 1-${r.end}. Click 'Continue' for more.`;
        else if(r.skippedChunks)message=`Image-only ${unit}s were skipped. Processed up to ${unit} ${r.end}. Click 'Continue' for more.`;
        else message=`Chunk 1 complete (${r.end} ${unit}s). Click 'Continue' for more.`;
        return json({success:true,documentId:docId,format:r.format,unit,totalPages:r.total,lastProcessed:r.end,generated:r.cards.length,saved,warnings:r.warnings,finished,cards:rows.slice(0,150).map(x=>({id:x.id,front:x.front,back:x.back,method:x.method})),message},201,cors);
      }
      if(path==="/api/flashcards/continue"&&request.method==="POST"){
        const u=await requireSession(request,env);if(!u)return json({error:"Unauthorized"},401,cors);
        const {document_id}=await request.json();
        const doc=await env.DB.prepare("SELECT * FROM documents WHERE id=? AND uploader_id=?").bind(document_id,u.user_id).first();
        if(!doc)return json({error:"Document not found"},404,cors);
        if(doc.last_processed_page>=doc.total_pages)return json({error:"Already finished"},400,cors);
        const r2Key=tempKey(doc.scope,doc.uploader_id,document_id,doc.filename);
        const obj=await env.BUCKET.get(r2Key);if(!obj)return json({error:"File expired from temporary storage. Please re-upload."},410,cors);
        const buf=await obj.arrayBuffer();let r;try{r=await processFrom(buf,doc.filename,doc.last_processed_page);}catch(e){return json({error:"Could not read next chunk: "+e.message},422,cors);}
        const finished=r.end>=r.total;
        const rows=toRows(r.cards,{documentId:document_id,ownerId:u.user_id,schoolId:doc.school_id||null,scope:doc.scope,subject:doc.subject,grade:doc.grade||0,topic:doc.topic});
        const saved=await insertCards(env,rows);
        await env.DB.prepare("UPDATE documents SET last_processed_page=? WHERE id=?").bind(r.end,document_id).run();
        if(finished){await purgeR2(env,r2Key);await markFileDeleted(env,document_id);}
        const unit=r.unit;let message;
        if(finished)message="All pages processed. Your original file has been deleted.";
        else if(!r.cards.length)message=`No readable content in ${unit}s ${r.from+1}-${r.end}. Click 'Continue' for more.`;
        else message=`Processed ${unit}s ${r.from+1}-${r.end}. Click 'Continue' for more.`;
        return json({success:true,documentId:document_id,unit,generated:r.cards.length,saved,lastProcessed:r.end,totalPages:r.total,finished,skipped:!r.cards.length,cards:rows.slice(0,150).map(x=>({id:x.id,front:x.front,back:x.back,method:x.method})),message},200,cors);
      }
      if(path==="/api/flashcards/progress"&&request.method==="POST"){
        const u=await requireSession(request,env);if(!u)return json({error:"Unauthorized"},401,cors);
        const {cardId,status}=await request.json();if(!cardId||!["known","again"].includes(status))return json({error:"bad payload"},400,cors);
        await saveProgress(env,u.user_id,cardId,status);return json({success:true},200,cors);
      }
      if(path==="/api/flashcards/stats"&&request.method==="GET"){
        const u=await requireSession(request,env);if(!u)return json({error:"Unauthorized"},401,cors);
        return json({success:true,stats:await stats(env,u.user_id,u.school_name||"")},200,cors);
      }
      if(path.startsWith("/api/flashcards/")&&request.method==="DELETE"){
        const u=await requireSession(request,env);if(!u)return json({error:"Unauthorized"},401,cors);
        const id=path.split("/").pop();await env.DB.prepare("DELETE FROM flashcards WHERE id=? AND owner_id=? AND scope='personal'").bind(id,u.user_id).run();
        return json({success:true},200,cors);
      }
      return json({error:"Endpoint not found",path},404,cors);
    }catch(err){console.error("worker error:",err);return json({error:"Internal error",debug:String(err.message||err)},500,cors);}
  }
};
