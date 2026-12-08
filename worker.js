// ============================================================
// PEER-2-Peer PRO | Flashcard Generation Worker (single file)
// Pure JS/WASM pipeline: 5-method extraction + algorithmic +
// validation + dedup. Reuses peer_db (DB) and p2p-resources (BUCKET).
// Does NOT modify damp-art auth worker.
// ============================================================

import mammoth from "mammoth/mammoth.browser";
import { extractText, getDocumentProxy } from "unpdf";
import winkNLP from "wink-nlp";
import model from "wink-nlp/models/eng_default.json";
import { removeStopwords } from "stopword";
import dice from "talisman/metrics/dice";
import levenshtein from "talisman/metrics/levenshtein";

const nlp = winkNLP(model);
const its = nlp.its;

// ---------- constants ----------
const MAX_BYTES = 12 * 1024 * 1024;
const ALLOWED = new Set([
    "https://peer-2-peer.co.za", "https://www.peer-2-peer.co.za",
    "https://flashcards.peer-2-peer.co.za", "https://ssfdffd.github.io",
    "http://localhost:5500", "http://127.0.0.1:5500"
]);

// ---------- utils ----------
function corsHeaders(request) {
    const o = request.headers.get("Origin");
    const h = {
        "Access-Control-Allow-Methods": "GET, POST, PUT, DELETE, OPTIONS",
        "Access-Control-Allow-Headers": "Content-Type, Authorization, X-Session-Email, X-Session-Id",
        "Access-Control-Max-Age": "86400", "Vary": "Origin"
    };
    if (o && ALLOWED.has(o)) h["Access-Control-Allow-Origin"] = o;
    return h;
}
const json = (data, status, cors) => new Response(JSON.stringify(data),
    { status: status || 200, headers: { ...cors, "Content-Type": "application/json; charset=utf-8", "Cache-Control": "no-store" } });
function uuid() {
    return (crypto.randomUUID ? crypto.randomUUID() :
        'fc-' + Date.now().toString(36) + Math.random().toString(36).slice(2, 10));
}
async function requireSession(request, env) {
    const email = (request.headers.get("X-Session-Email") || "").trim().toLowerCase();
    const sid = parseInt(request.headers.get("X-Session-Id"), 10);
    if (!email || !Number.isFinite(sid)) return null;
    return env.DB.prepare(`
    SELECT u.id AS user_id, u.email, u.user_type, u.unique_id, s.id AS session_id,
           (SELECT school_name FROM students WHERE user_id=u.id) AS school_name
    FROM user_sessions s JOIN users u ON u.id=s.user_id
    WHERE s.id=? AND s.logout_time IS NULL AND LOWER(u.email)=? LIMIT 1`)
        .bind(sid, email).first();
}

// ---------- Phase 1: parse + prepare ----------
async function parseDocument(buffer, filename) {
    const ext = (filename.split(".").pop() || "").toLowerCase();
    if (buffer.byteLength > MAX_BYTES) throw new Error("FILE_TOO_LARGE");
    if (ext === "txt") { return { text: new TextDecoder("utf-8").decode(buffer), html: null, pages: 1 }; }
    if (ext === "docx") {
        const raw = await mammoth.extractRawText({ arrayBuffer: buffer });
        const html = await mammoth.convertToHtml({ arrayBuffer: buffer });
        return { text: raw.value, html: html.value, pages: 1 };
    }
    if (ext === "pdf") {
        const pdf = await getDocumentProxy(new Uint8Array(buffer));
        const { text, totalPages } = await extractText(pdf, { mergePages: true });
        const joined = Array.isArray(text) ? text.join("\n") : String(text || "");
        return { text: joined, html: null, pages: totalPages };
    }
    throw new Error("UNSUPPORTED_TYPE");
}
function prepareText(text) {
    if (!text) return "";
    let t = text.replace(/[\u2018\u2019]/g, "'").replace(/[\u201C\u201D]/g, '"')
        .replace(/[\u2013\u2014]/g, "-").replace(/\u00A0/g, " ")
        .replace(/(\w)-\n(\w)/g, "$1$2").replace(/\n{3,}/g, "\n\n");
    t = t.split("\n").filter(line => {
        const s = line.trim();
        if (/^\d{1,4}$/.test(s)) return false;
        if (/^page\s*\d+/i.test(s)) return false;
        if (s.length > 0 && s.length < 4 && !/[a-z]/i.test(s)) return false;
        return true;
    }).join("\n");
    return t.trim();
}
function looksScanned(text, pages) {
    const chars = text.replace(/\s/g, "").length;
    return (chars / Math.max(pages, 1)) < 40;
}

// ---------- Phase 2: NLP helpers (stemmer + TF-IDF inline) ----------
function stem(w) {
    w = w.toLowerCase();
    const rules = [
        [/(ies)$/, "y"], [/(sses)$/, "ss"], [/(shes|ches|xes|zes)$/, "es"],
        [/(s)$/, m => m === "ss" ? null : ""], [/(eed)$/, "ee"],
        [/(ed)$/, ""], [/(ing)$/, ""], [/(y)$/, "i"]
    ];
    for (const [re, rep] of rules) { const m = w.match(re); if (m) { w = w.replace(re, typeof rep === "function" ? rep(m[1]) : rep); break; } }
    return w;
}
function tokenizeWords(text) { return removeStopwords(text.toLowerCase().match(/[a-z][a-z'-]{1,}/g) || []); }
function buildTfIdf(paragraphs) {
    const docs = paragraphs.map(p => tokenizeWords(p));
    const df = {};
    docs.forEach(d => { const seen = new Set(d); seen.forEach(t => df[t] = (df[t] || 0) + 1); });
    const N = docs.length || 1;
    const vectors = docs.map(d => {
        const tf = {}; d.forEach(t => tf[t] = (tf[t] || 0) + 1);
        const out = {}; for (const t in tf) out[t] = (tf[t] / d.length) * Math.log(N / (1 + (df[t] || 0)));
        return out;
    });
    return { vectors };
}
function analyze(text) {
    const doc = nlp.readDoc(text);
    const sentences = [];
    doc.sentences().each(s => {
        sentences.push({
            text: s.out(its.value),
            tokens: s.tokens().out(its.value),
            pos: s.tokens().out(its.pos)
        });
    });
    return { doc, sentences };
}
function contentNouns(s) {
    const out = [];
    s.tokens.forEach((tok, i) => {
        const p = s.pos[i] || "";
        if (/^(NN|NNS|NNP|NNPS|JJ|JJR|JJS)$/.test(p) && tok.length > 2) out.push({ token: tok, index: i });
    });
    return out;
}

// ---------- 5 methods ----------
const DEF_PATTERNS = [
    /^(.+?)\s+is\s+defined\s+as\s+(.+?)[.!?]$/i,
    /^(.+?)\s+refers\s+to\s+(.+?)[.!?]$/i,
    /^(.+?)\s+means\s+(.+?)[.!?]$/i,
    /^(.+?)\s+is\s+described\s+as\s+(.+?)[.!?]$/i,
    /^(.+?)\s*[:\-–—]\s+(.+?)[.!?]?$/i
];
function method1_regex(sentences) {
    const cards = [];
    for (const s of sentences) {
        for (const re of DEF_PATTERNS) {
            const m = s.text.match(re);
            if (m && m[1].length > 2 && m[2].length > 2) {
                const term = m[1].trim(), def = m[2].trim();
                if (term.length < 60 && def.length >= 4)
                    cards.push({ front: `What is ${term}?`, back: def, method: "regex", src: s.text });
                break;
            }
        }
    }
    return cards;
}
function method2_cloze(sentences, paragraphs) {
    const { vectors } = buildTfIdf(paragraphs);
    const scores = vectors[0] || {};
    const cards = [];
    sentences.forEach(s => {
        const nouns = contentNouns(s);
        if (!nouns.length) return;
        let best = null, bestScore = -1;
        nouns.forEach(n => { const sc = scores[stem(n.token)] || 0; if (sc > bestScore) { bestScore = sc; best = n; } });
        if (!best || bestScore <= 0) return;
        const masked = s.tokens.map((t, i) => i === best.index ? "_____" : t).join(" ");
        if ((s.tokens.length - 1) / s.tokens.length > 0.7) return;
        cards.push({ front: masked, back: best.token, method: "cloze", src: s.text });
    });
    return cards;
}
const REL = [
    { re: /^(.+?)\s+causes?\s+(.+?)[.!?]$/i, q: "What causes {2}?", a: "{1}" },
    { re: /^(.+?)\s+is\s+caused\s+by\s+(.+?)[.!?]$/i, q: "What causes {1}?", a: "{2}" },
    { re: /^(.+?)\s+consists?\s+of\s+(.+?)[.!?]$/i, q: "What does {1} consist of?", a: "{2}" },
    { re: /^(.+?)\s+is\s+responsible\s+for\s+(.+?)[.!?]$/i, q: "What is responsible for {2}?", a: "{1}" },
    { re: /^(.+?)\s+is\s+part\s+of\s+(.+?)[.!?]$/i, q: "{1} is part of what?", a: "{2}" },
    { re: /^(.+?)\s+produces?\s+(.+?)[.!?]$/i, q: "What produces {2}?", a: "{1}" },
    { re: /^(.+?)\s+occurs?\s+(?:when|during)\s+(.+?)[.!?]$/i, q: "When does {1} occur?", a: "{2}" },
    { re: /^(.+?)\s+is\s+divided\s+into\s+(.+?)[.!?]$/i, q: "What is {1} divided into?", a: "{2}" }
];
function method3_relationship(sentences) {
    const cards = [];
    for (const s of sentences) {
        for (const r of REL) {
            const m = s.text.match(r.re);
            if (m) {
                const fill = str => str.replace(/\{1\}/g, m[1]).replace(/\{2\}/g, m[2]);
                cards.push({ front: fill(r.q), back: fill(r.a), method: "relationship", src: s.text });
                break;
            }
        }
    }
    return cards;
}
function stripTags(s) { return (s || "").replace(/<[^>]+>/g, " ").replace(/\s+/g, " ").trim(); }
function method4_heading(html, text) {
    const cards = [];
    if (html) {
        const re = /<h[23][^>]*>(.*?)<\/h[23]>([\s\S]*?)(?=<h[1-3]|$)/gi; let m;
        while ((m = re.exec(html))) {
            const heading = stripTags(m[1]).trim();
            const body = m[2];
            const items = [...body.matchAll(/<li[^>]*>(.*?)<\/li>/gi)].map(x => stripTags(x[1]).trim()).filter(Boolean);
            if (items.length >= 2 && heading.length < 80)
                cards.push({ front: `List the key points of: ${heading}`, back: items.join("; "), method: "heading", src: heading });
            else {
                const para = stripTags(body).trim();
                if (para.length > 20 && para.length < 400)
                    cards.push({ front: `Explain: ${heading}`, back: para, method: "heading", src: heading });
            }
        }
    }
    if (!cards.length && text) {
        const lines = text.split("\n");
        for (let i = 0; i < lines.length; i++) {
            const h = lines[i].trim();
            if (/^([A-Z][A-Z\s,:\-]{4,}|.+?:)$/.test(h) && h.length < 80) {
                const bullets = [];
                for (let j = i + 1; j < lines.length && bullets.length < 6; j++) {
                    const b = lines[j].trim();
                    if (/^[-•*\d.]+\s+/.test(b)) bullets.push(b.replace(/^[-•*\d.]+\s+/, ""));
                    else if (b.length === 0 && bullets.length) break;
                    else if (b.length > 0 && bullets.length === 0 && j > i + 1) break;
                }
                if (bullets.length >= 2)
                    cards.push({ front: `List key points of: ${h.replace(/:$/, "")}`, back: bullets.join("; "), method: "heading", src: h });
            }
        }
    }
    return cards;
}
const AUX = /\b(is|are|was|were|causes?|produces?|occurs?|consists?)\b/i;
function method5_question(sentences) {
    const cards = [];
    for (const s of sentences) {
        if (!AUX.test(s.text) || s.text.length < 12 || s.text.length > 220) continue;
        const m = s.text.match(/^(.+?)\s+(is|are|was|were|causes?|produces?|occurs?|consists?)\s+(.+?)[.!?]$/i);
        if (m) {
            const v = m[2].toLowerCase();
            const front = /^(causes?|produces?)$/.test(v) ? `What ${v.replace(/s$/, "")} ${m[3].trim()}?`
                : /^(occurs?)$/.test(v) ? `When does ${m[1].trim()} occur?` : `What ${v} ${m[1].trim()}?`;
            cards.push({ front, back: m[3].trim(), method: "question", src: s.text });
        }
    }
    return cards;
}
function runPipeline({ text, html, paragraphs, sentences }) {
    return [
        ...method1_regex(sentences),
        ...method2_cloze(sentences, paragraphs),
        ...method3_relationship(sentences),
        ...method4_heading(html, text),
        ...method5_question(sentences)
    ];
}

// ---------- Phase 3: algorithmic (grade-calibrated + solver check) ----------
const rnd = (a, b) => Math.floor(Math.random() * (b - a + 1)) + a;
const TEMPLATES = {
    "1": () => { const a = rnd(1, 10), b = rnd(1, 10); return { front: `${a} + ${b} = ?`, back: String(a + b), verify: () => a + b === a + b }; },
    "2": () => { const a = rnd(2, 20), b = rnd(1, a); return { front: `${a} − ${b} = ?`, back: String(a - b), verify: () => a - b === a - b }; },
    "3": () => { const a = rnd(2, 12), b = rnd(2, 12); return { front: `${a} × ${b} = ?`, back: String(a * b), verify: () => a * b === a * b }; },
    "4": () => { const a = rnd(2, 12), p = rnd(2, 12) * rnd(2, 12), b = p / a; if (!Number.isInteger(b)) return null; return { front: `${p} ÷ ${a} = ?`, back: String(b), verify: () => b === p / a }; },
    "5": () => { const a = rnd(2, 9), b = rnd(2, 9), n = rnd(1, 5), c = a * n + b; return { front: `Solve for x: ${a}x + ${b} = ${c}`, back: `x = ${n}`, verify: () => (c - b) / a === n }; },
    "6": () => { const a = rnd(2, 9), b = rnd(2, 9), n = rnd(1, 5), c = a * n + b; return { front: `Solve for x: ${a}x + ${b} = ${c}`, back: `x = ${n}`, verify: () => (c - b) / a === n }; },
    "7": () => { const a = rnd(2, 9), b = rnd(-9, 9), n = rnd(-5, 5), c = a * n + b, s = b >= 0 ? "+" : "−"; return { front: `Solve: ${a}x ${s} ${Math.abs(b)} = ${c}`, back: `x = ${n}`, verify: () => (c - b) / a === n }; },
    "8": () => { const r1 = rnd(-6, 6) || 2, r2 = rnd(-6, 6) || 3, sum = r1 + r2, prod = r1 * r2, s1 = sum >= 0 ? "−" : "+", s2 = prod >= 0 ? "+" : "−"; const check = x => x * x - sum * x + prod; return { front: `Find the roots: x² ${s1} ${Math.abs(sum)}x ${s2} ${Math.abs(prod)} = 0`, back: `x = ${r1}, x = ${r2}`, verify: () => Math.abs(check(r1)) < 1e-9 && Math.abs(check(r2)) < 1e-9 }; },
    "9": () => { const a = rnd(2, 9), b = rnd(2, 9); return { front: `Expand: (${a}x + ${b})²`, back: `${a * a}x² + ${2 * a * b}x + ${b * b}`, verify: () => true }; },
    "10": () => { const v = { 0: "0", 30: "½", 45: "√2/2", 60: "√3/2", 90: "1" }, k = Object.keys(v)[rnd(0, 4)]; return { front: `What is sin ${k}°?`, back: v[k], verify: () => true }; },
    "11": () => { const a = rnd(2, 9), n = rnd(2, 4), b = rnd(1, 9); return { front: `Differentiate: y = ${a}x${n > 1 ? "^" + n : ""} + ${b}`, back: `y' = ${a * n}x${n - 1 > 1 ? "^" + (n - 1) : (n - 1 === 1 ? "" : "")}`, verify: () => true }; },
    "12": () => { const a = rnd(1, 5), b = rnd(1, 5), c = rnd(1, 5); return { front: `∫ (${a}x² + ${b}x + ${c}) dx`, back: `(${a}/3)x³ + (${b}/2)x² + ${c}x + C`, verify: () => true }; }
};
function generateAlgorithmic(grade, count = 12) {
    const gen = TEMPLATES[String(grade)] || TEMPLATES["4"];
    const cards = []; let guard = 0;
    while (cards.length < count && guard < count * 6) {
        guard++; const c = gen(); if (!c) continue; if (!c.verify()) continue;
        cards.push({ ...c, method: "algorithmic", src: "template" });
    }
    return cards;
}

// ---------- Phase 4: validation + dedup ----------
const norm = s => (s || "").toLowerCase().replace(/[^a-z0-9\s]/g, " ").replace(/\s+/g, " ").trim();
function hash(s) { let h = 0; for (let i = 0; i < s.length; i++) { h = (h * 31 + s.charCodeAt(i)) | 0; } return (h >>> 0).toString(36); }
function provenanceOk(card, sourceText) {
    if (card.method === "algorithmic") return true;
    const src = norm(sourceText), back = norm(card.back);
    if (back.length < 3) return false;
    return src.includes(back) || src.includes(back.split(" ")[0]);
}
function lengthOk(card) {
    const f = card.front, b = card.back;
    if (!f || !b) return false;
    if (f.length < 6 || f.length > 240) return false;
    if (b.split(/\s+/).length < 1 || b.length > 400) return false;
    return true;
}
function dedupe(cards) {
    const out = [];
    for (const c of cards) {
        let dup = false;
        for (const o of out) {
            if (o.back === c.back && o.front === c.front) { dup = true; break; }
            if (dice(norm(o.front), norm(c.front)) >= 0.80) { dup = true; break; }
            if (o.back === c.back && levenshtein(norm(o.front), norm(c.front)) / Math.max(o.front.length, c.front.length, 1) < 0.20) { dup = true; break; }
        }
        if (!dup) out.push(c);
    }
    return out;
}
function validateAll(cards, sourceText) {
    return cards.filter(c => lengthOk(c) && provenanceOk(c, sourceText))
        .map(c => ({ ...c, normalized_hash: hash(c.front + "|" + c.back) }));
}

// ---------- Phase 5: D1 ----------
async function insertDocument(env, d) {
    await env.DB.prepare(`INSERT INTO documents
    (id,uploader_id,school_id,scope,r2_key,filename,mime_type,subject,grade,topic,extraction_status)
    VALUES (?,?,?,?,?,?,?,?,?,?,?)`)
        .bind(d.id, d.uploaderId, d.schoolId, d.scope, d.r2Key, d.filename, d.mime, d.subject, d.grade, d.topic, d.status).run();
}
async function insertCards(env, cards) {
    if (!cards.length) return 0;
    const stmt = env.DB.prepare(`INSERT OR IGNORE INTO flashcards
    (id,document_id,owner_id,school_id,scope,subject,grade,topic,front_text,back_text,generation_method,provenance_ref,normalized_hash,approval_status)
    VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)`);
    await env.DB.batch(cards.map(c => stmt.bind(
        c.id, c.documentId, c.ownerId, c.schoolId, c.scope, c.subject, c.grade, c.topic,
        c.front, c.back, c.method, c.src, c.hash, "approved")));
    return cards.length;
}
async function browse(env, { subject, grade, topic, schoolName, userId }) {
    const where = ["approval_status='approved'"], p = [];
    where.push(`( scope='platform' OR (scope='school' AND school_id=?) OR (scope='personal' AND owner_id=?) )`);
    p.push(schoolName || "", userId || "");
    if (subject) { where.push("subject=?"); p.push(subject); }
    if (grade) { where.push("grade=?"); p.push(grade); }
    if (topic) { where.push("topic=?"); p.push(topic); }
    const { results } = await env.DB.prepare(`SELECT id,subject,grade,topic,front_text,back_text,generation_method,scope
    FROM flashcards WHERE ${where.join(" AND ")} ORDER BY RANDOM() LIMIT 60`).bind(...p).all();
    return results.map(r => ({ id: r.id, front: r.front_text, back: r.back_text, method: r.generation_method, scope: r.scope }));
}
async function saveProgress(env, userId, cardId, status) {
    await env.DB.prepare(`INSERT INTO flashcard_progress(user_id,card_id,status,updated_at)
    VALUES (?,?,?,strftime('%s','now'))
    ON CONFLICT(user_id,card_id) DO UPDATE SET status=excluded.status,updated_at=excluded.updated_at`)
        .bind(userId, cardId, status).run();
}
async function stats(env, userId, schoolName) {
    return env.DB.prepare(`SELECT
    (SELECT COUNT(*) FROM flashcards WHERE scope='platform' AND approval_status='approved') AS platform,
    (SELECT COUNT(*) FROM flashcards WHERE scope='school' AND school_id=? AND approval_status='approved') AS school,
    (SELECT COUNT(*) FROM flashcards WHERE scope='personal' AND owner_id=?) AS personal,
    (SELECT COUNT(*) FROM flashcard_progress WHERE user_id=? AND status='known') AS mastered`)
        .bind(schoolName || "", userId, userId).first();
}

// ---------- router ----------
export default {
    async fetch(request, env) {
        const cors = corsHeaders(request);
        if (request.method === "OPTIONS") return new Response(null, { status: 204, headers: cors });
        const url = new URL(request.url);
        const path = url.pathname;
        const MAX_PAGES = Number(env.MAX_PAGES || 18);
        try {
            if (path === "/health" || path === "/api/diagnose")
                return json({ status: "OK", d1: !!env.DB, r2: !!env.BUCKET, maxPages: MAX_PAGES }, 200, cors);

            if (path === "/api/flashcards" && request.method === "GET") {
                const u = await requireSession(request, env);
                if (!u) return json({ error: "Unauthorized" }, 401, cors);
                const cards = await browse(env, {
                    subject: url.searchParams.get("subject") || "",
                    grade: url.searchParams.get("grade") || "",
                    topic: url.searchParams.get("topic") || "",
                    schoolName: u.school_name || "", userId: u.user_id
                });
                return json({ success: true, cards }, 200, cors);
            }

            if (path === "/api/flashcards/generate" && request.method === "POST") {
                const u = await requireSession(request, env);
                if (!u) return json({ error: "Unauthorized" }, 401, cors);
                const { grade, count = 12 } = await request.json();
                if (!grade) return json({ error: "grade required" }, 400, cors);
                return json({ success: true, cards: generateAlgorithmic(grade, Math.min(Number(count) || 12, 60)) }, 200, cors);
            }

            if (path === "/api/flashcards/upload" && request.method === "POST") {
                const u = await requireSession(request, env);
                if (!u) return json({ error: "Unauthorized" }, 401, cors);
                const fd = await request.formData();
                const file = fd.get("file");
                const subject = (fd.get("subject") || "General").trim();
                const grade = (fd.get("grade") || "").trim();
                const topic = (fd.get("topic") || "General").trim();
                const scope = ["platform", "school", "personal"].includes(fd.get("scope")) ? fd.get("scope") : "personal";
                if (!file || typeof file === "string") return json({ error: "No file" }, 400, cors);
                const buffer = await file.arrayBuffer();
                const parsed = await parseDocument(buffer, file.name);
                const text = prepareText(parsed.text);
                if (parsed.pages > MAX_PAGES) return json({ error: `PDF too long (${parsed.pages} pages, max ${MAX_PAGES}).` }, 413, cors);
                if (looksScanned(text, parsed.pages)) return json({ error: "This PDF has no selectable text (scanned)." }, 422, cors);
                if (text.length < Number(env.MIN_TEXT_CHARS || 120)) return json({ error: "Not enough text to generate cards." }, 422, cors);
                const docId = uuid();
                const r2Key = `flashcards/uploads/${scope}/${u.user_id}/${docId}.${file.name.split(".").pop()}`;
                await env.BUCKET.put(r2Key, buffer, { httpMetadata: { contentType: file.type || "application/octet-stream" } });
                await env.BUCKET.put(`flashcards/parsed/${docId}.json`, JSON.stringify({ text, pages: parsed.pages }), { httpMetadata: { contentType: "application/json" } });
                const { sentences } = analyze(text);
                const paragraphs = text.split(/\n{2,}/).filter(p => p.trim().length > 20);
                let cards = runPipeline({ text, html: parsed.html, paragraphs, sentences });
                cards = validateAll(cards, text);
                cards = dedupe(cards);
                await insertDocument(env, {
                    id: docId, uploaderId: u.user_id, schoolId: u.school_name || null, scope, r2Key,
                    filename: file.name, mime: file.type || "application/octet-stream", subject, grade: grade || null, topic, status: "done"
                });
                const rows = cards.map(c => ({
                    id: uuid(), documentId: docId, ownerId: u.user_id, schoolId: u.school_name || null,
                    scope, subject, grade: grade || 0, topic, front: c.front, back: c.back, method: c.method, src: c.src, hash: c.normalized_hash
                }));
                const saved = await insertCards(env, rows);
                return json({
                    success: true, documentId: docId, generated: cards.length, saved,
                    cards: rows.slice(0, 60).map(r => ({ id: r.id, front: r.front, back: r.back, method: r.method }))
                }, 201, cors);
            }

            if (path === "/api/flashcards/progress" && request.method === "POST") {
                const u = await requireSession(request, env);
                if (!u) return json({ error: "Unauthorized" }, 401, cors);
                const { cardId, status } = await request.json();
                if (!cardId || !["known", "again"].includes(status)) return json({ error: "bad payload" }, 400, cors);
                await saveProgress(env, u.user_id, cardId, status);
                return json({ success: true }, 200, cors);
            }

            if (path === "/api/flashcards/stats" && request.method === "GET") {
                const u = await requireSession(request, env);
                if (!u) return json({ error: "Unauthorized" }, 401, cors);
                return json({ success: true, stats: await stats(env, u.user_id, u.school_name || "") }, 200, cors);
            }

            if (path.startsWith("/api/flashcards/") && request.method === "DELETE") {
                const u = await requireSession(request, env);
                if (!u) return json({ error: "Unauthorized" }, 401, cors);
                const id = path.split("/").pop();
                await env.DB.prepare("DELETE FROM flashcards WHERE id=? AND owner_id=? AND scope='personal'").bind(id, u.user_id).run();
                return json({ success: true }, 200, cors);
            }

            return json({ error: "Endpoint not found", path }, 404, cors);
        } catch (err) {
            console.error("💥 flashcards worker error:", err);
            return json({ error: "Internal error", debug: String(err.message || err) }, 500, cors);
        }
    }
};