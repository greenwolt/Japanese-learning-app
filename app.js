{
const $ = s => document.querySelector(s);
const esc = s => String(s).replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const ruby = s => esc(s).replace(/\{([^|{}]+)\|([^{}]+)\}/g, "<ruby>$1<rt>$2</rt></ruby>");
const plain = s => String(s).replace(/\{([^|{}]+)\|([^{}]+)\}/g, "$1");
const rnd = n => Math.floor(Math.random() * n);
const pick = a => a[rnd(a.length)];
const shuffle = a => { a = a.slice(); for (let i = a.length - 1; i > 0; i--) { const j = rnd(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const uniq = a => [...new Set(a)];

const VOCAB = window.VOCAB || [];
const GRAMMAR = window.GRAMMAR || [];
const KANJI = window.KANJI || { lessons: [], cards: [] };
const NUM = window.NUMBERS;
const LESSONS = Array.from({ length: 25 }, (_, i) => i + 1);
const vocabOf = l => VOCAB.filter(v => v.l === l);
const gramOf = l => GRAMMAR.find(g => g.l === l);
const cardById = {}; KANJI.cards.forEach(c => cardById[c.id] = c);

// ---------- storage (convenience only) ----------
const KEY = "nihongo-study-v1";
let store = { best: {}, kbest: {}, miss: {}, furi: true };
try { store = Object.assign(store, JSON.parse(localStorage.getItem(KEY) || "{}")); } catch (e) {}
const save = () => { try { localStorage.setItem(KEY, JSON.stringify(store)); } catch (e) {} };
const markMiss = (k, ok) => { if (!k) return; const m = store.miss[k] || 0; store.miss[k] = ok ? Math.max(0, m - 1) : m + 1; if (!store.miss[k]) delete store.miss[k]; };
document.body.classList.toggle("nofuri", !store.furi);

// ---------- verbs & adjectives ----------
const ROW = { "き": ["く", "か", "いて"], "ぎ": ["ぐ", "が", "いで"], "し": ["す", "さ", "して"], "ち": ["つ", "た", "って"], "に": ["ぬ", "な", "んで"], "び": ["ぶ", "ば", "んで"], "み": ["む", "ま", "んで"], "り": ["る", "ら", "って"], "い": ["う", "わ", "って"] };
const EROW = "えけげせぜてでねへべぺめれ";
const G2_KANJI = ["見ます", "起きます", "借ります", "浴びます", "降ります", "足ります", "着ます", "居ます", "できます", "います", "みます", "あびます", "おります", "かります", "たります"];
const isKanjiOrKata = ch => /[一-鿿゠-ヿー]/.test(ch);
function verbInfo(v) {
  const kana = v.k, kj = v.j || v.k;
  if (!/ます$/.test(kana)) return null;
  if (v.g) return { v, group: v.g, kana, kj, kuru: v.g === 3 && /きます$/.test(kana) && !/します$/.test(kana) };
  if (VOCAB.some(x => x.g)) return null; // data marks every verb; unmarked ones are phrases
  const forms = [kana]; if (v.j && /ます$/.test(v.j)) forms.push(v.j);
  let group;
  if (kana === "します" || kana === "きます" && /来/.test(kj)) group = 3;
  else if (/します$/.test(kj)) {
    const pre = kj.slice(0, -3);
    group = (pre.length >= 2 && [...pre].every(isKanjiOrKata)) || kana === "します" ? 3 : 1;
  }
  if (!group) {
    if (G2_KANJI.includes(kj) || G2_KANJI.includes(kana) && !v.j) group = 2;
    else if (kana === "きます" && /着/.test(kj)) group = 2;
    else { const last = kana.slice(-3, -2); group = EROW.includes(last) ? 2 : (ROW[last] ? 1 : 0); }
  }
  if (!group) return null;
  return { v, group, kana, kj };
}
function conj(stemForm, group, form, isKuru) { // stemForm ends with ます
  const st = stemForm.slice(0, -2);
  const last = st.slice(-1), base = st.slice(0, -1);
  if (group === 3) {
    const kuru = isKuru || /来$/.test(st);
    if (kuru) { const b = st.slice(0, -1); const K = /来$/.test(st) ? "来" : "";
      const r = { dict: K ? b + "来る" : b + "くる", nai: K ? b + "来ない" : b + "こない", te: K ? b + "来て" : b + "きて", ta: K ? b + "来た" : b + "きた", nakatta: K ? b + "来なかった" : b + "こなかった", tai: st + "たい" }; return r[form]; }
    const b = st.slice(0, -1);
    return { dict: b + "する", nai: b + "しない", te: b + "して", ta: b + "した", nakatta: b + "しなかった", tai: st + "たい" }[form];
  }
  if (form === "tai") return st + "たい";
  if (group === 2) return { dict: st + "る", nai: st + "ない", te: st + "て", ta: st + "た", nakatta: st + "なかった" }[form];
  const r = ROW[last]; if (!r) return null;
  if (form === "dict") return base + r[0];
  if (form === "nai" || form === "nakatta") { if (stemForm === "あります") return form === "nai" ? "ない" : "なかった"; return base + r[1] + (form === "nai" ? "ない" : "なかった"); }
  let te = base + r[2]; if (/行きます$/.test(stemForm) || /(^|\s)いきます$/.test(stemForm)) te = base + "って";
  if (form === "te") return te;
  if (form === "ta") return te.replace(/て$/, "た").replace(/で$/, "だ");
}
function conjWrong(stemForm, group, form, right) {
  const st = stemForm.slice(0, -2), base = st.slice(0, -1), out = [];
  const ends = { te: ["て", "いて", "いで", "して", "って", "んで"], ta: ["た", "いた", "いだ", "した", "った", "んだ"], nai: ["ない", "かない", "らない", "わない", "さない"], dict: ["る", "く", "う", "ぐ", "む", "す"], nakatta: ["なかった", "かなかった", "らなかった", "わなかった"], tai: ["たい", "りたい", "いたい"] }[form] || [];
  ends.forEach(e => { out.push(base + e); out.push(st + e); });
  for (const g of [1, 2]) if (g !== group) { const x = conj(stemForm, g, form); if (x) out.push(x); }
  return shuffle(uniq(out.filter(x => x && x !== right && !x.includes("undefined")))).slice(0, 3);
}
const FORMS = [
  { f: "te", l: 14, name: "て-form" }, { f: "nai", l: 17, name: "ない-form" }, { f: "dict", l: 18, name: "dictionary form" },
  { f: "ta", l: 19, name: "た-form" }, { f: "nakatta", l: 20, name: "plain past negative (なかった)" }, { f: "tai", l: 13, name: "～たい (want to)" }];
const MASU = [
  { f: "masen", l: 4, name: "polite negative (～ません)", mk: s => s.replace(/ます$/, "ません") },
  { f: "mashita", l: 4, name: "polite past (～ました)", mk: s => s.replace(/ます$/, "ました") },
  { f: "masendeshita", l: 4, name: "polite past negative", mk: s => s.replace(/ます$/, "ませんでした") }];

function adjInfo(v) {
  if (/［な］|\[な\]/.test(v.k)) return { type: "na", stem: v.k.replace(/\s*(［な］|\[な\])/, "").trim(), stemj: (v.j || "").replace(/\s*(［な］|\[な\])/, "").trim(), v };
  if (v.pos === "i") return { type: "i", stem: v.k, stemj: v.j, v };
  return null;
}
function adjForm(a, f, useKanji) {
  const s = (useKanji && a.stemj) || a.stem;
  if (a.type === "na") return { neg: s + "じゃ ありません", past: s + "でした", pastneg: s + "じゃ ありませんでした", te: s + "で", naru: s + "に なります", noun: s + "な ～" }[f];
  let b = s.slice(0, -1); if (s === "いい") b = "よ";
  return { neg: b + "くないです", past: b + "かったです", pastneg: b + "くなかったです", te: b + "くて", naru: b + "く なります", noun: s + " ～" }[f];
}
function adjWrong(a, f, right) {
  const s = a.stem, b = s.slice(0, -1), out = [];
  if (a.type === "na") out.push(s + "くないです", s + "かったです", s + "くて", s + "く なります", s + "じゃ ありません", s + "でした", s + "で", s + "に なります", s + "の ～");
  else out.push(s + "じゃ ありません", s + "でした", s + "で", s + "に なります", b + "くないです", b + "かったです", b + "くなかったです", b + "くて", b + "く なります", s + "な ～", s + "かったです", s + "くないです");
  return shuffle(uniq(out.filter(x => x !== right))).slice(0, 3);
}
const ADJF = [
  { f: "neg", l: 8, name: "negative (present)" }, { f: "noun", l: 8, name: "before a noun" }, { f: "past", l: 12, name: "past" },
  { f: "pastneg", l: 12, name: "past negative" }, { f: "te", l: 16, name: "て-form (… and …)" }, { f: "naru", l: 19, name: "become (～なります)" }];

// ---------- numbers ----------
function numKana(n, naive) {
  const D = NUM.digits; let out = "";
  if (!(n > 0)) return "";
  const man = Math.floor(n / 10000); n %= 10000;
  if (man) out += (man === 1 ? "いち" : numKana(man, naive)) + "まん";
  const s = Math.floor(n / 1000); n %= 1000;
  if (s) out += naive ? (s === 1 ? "" : D[s]) + "せん" : NUM.sen[s];
  const h = Math.floor(n / 100); n %= 100;
  if (h) out += naive ? (h === 1 ? "" : D[h]) + "ひゃく" : NUM.hyaku[h];
  const t = Math.floor(n / 10); n %= 10;
  if (t) out += (t === 1 ? "" : D[t]) + "じゅう";
  if (n) out += D[n];
  return out;
}
function minKana(m, naive) {
  if (m === 30 && !naive) return "はん";
  const t = Math.floor(m / 10), o = m % 10;
  const P = ["", "いっぷん", "にふん", "さんぷん", "よんぷん", "ごふん", "ろっぷん", "ななふん", "はっぷん", "きゅうふん"];
  const N = ["", "いちふん", "にふん", "さんふん", "よんふん", "ごふん", "ろくふん", "ななふん", "はちふん", "きゅうふん"];
  if (!o) return (t > 1 ? NUM.digits[t] : "") + (naive ? "じゅうふん" : "じゅっぷん");
  return (t ? (t > 1 ? NUM.digits[t] : "") + "じゅう" : "") + (naive ? N : P)[o];
}
function numberQ(l) {
  const kinds = [];
  if (l >= 3) kinds.push("price");
  if (l >= 4) kinds.push("time");
  if (l >= 5) kinds.push("date");
  if (l >= 11) kinds.push("count");
  if (!kinds.length) return null;
  const k = pick(kinds);
  const opts = (right, gen) => { const s = new Set([right]); let g = 0; while (s.size < 4 && g++ < 40) { const x = gen(); if (x && x !== right) s.add(x); } return shuffle([...s]); };
  if (k === "price") {
    const n = pick([rnd(9) + 1, rnd(90) + 10, (rnd(9) + 1) * 100 + pick([0, 0, 50, rnd(100)]), (rnd(9) + 1) * 1000 + pick([0, 300, 600, 800, rnd(1000)]), (rnd(9) + 1) * 10000 + (rnd(9) + 1) * 1000]);
    const right = numKana(n) + "えん";
    return { kind: "Numbers · lesson 3", prompt: n.toLocaleString("en") + " 円", sub: "How do you read this price?", answer: right,
      options: opts(right, () => pick([numKana(n, true) + "えん", numKana(Math.max(1, n + pick([1, 10, 100, 1000, -1, -100]))) + "えん", numKana(n).replace("ろっ", "ろく").replace("はっ", "はち") + "えん"])), key: "num" };
  }
  if (k === "time") {
    const h = rnd(12) + 1, m = pick([0, 5, 10, 15, 20, 25, 30, 40, 45, 50, rnd(60)]);
    const right = NUM.hours[h] + (m ? (m === 30 ? "はん" : minKana(m)) : "");
    const wrongH = { 4: "よんじ", 7: "ななじ", 9: "きゅうじ" };
    return { kind: "Time · lesson 4", prompt: h + ":" + String(m).padStart(2, "0"), sub: "How do you say this time?", answer: right,
      options: opts(right, () => pick([(wrongH[h] || NUM.hours[h % 12 + 1]) + (m ? minKana(m, rnd(2)) : ""), NUM.hours[h] + (m ? minKana(m, true) : "ふん"), NUM.hours[(h + rnd(11)) % 12 + 1] + (m ? (m === 30 ? "はん" : minKana(m)) : "")])), key: "num" };
  }
  if (k === "date") {
    const mo = rnd(12) + 1, d = rnd(31) + 1;
    const right = NUM.months[mo] + NUM.days[d];
    const naiveDay = d === 20 ? "にじゅうにち" : d === 10 ? "じゅうにち" : d < 10 ? NUM.digits[d] + "にち" : NUM.days[(d % 31) + 1];
    return { kind: "Dates · lesson 5", prompt: mo + "月" + d + "日", sub: "How do you read this date?", answer: right,
      options: opts(right, () => pick([NUM.months[mo] + naiveDay, (mo === 4 ? "よんがつ" : mo === 9 ? "きゅうがつ" : mo === 7 ? "ななが つ".replace(" ", "") : NUM.months[mo % 12 + 1]) + NUM.days[d], NUM.months[mo] + NUM.days[(d + rnd(30)) % 31 + 1]])), key: "num" };
  }
  const n = rnd(10) + 1;
  const type = pick(["tsu", "nin", "mai", "dai"]);
  const label = { tsu: "things (general counter)", nin: "people", mai: "flat things (枚)", dai: "machines (台)" }[type];
  const make = (x, t) => t === "tsu" ? NUM.tsu[x] : t === "nin" ? NUM.nin[x].split("／")[0] : numKana(x).replace(/^$/, "") + (t === "mai" ? "まい" : "だい");
  const right = make(n, type);
  return { kind: "Counters · lesson 11", prompt: n + " " + { tsu: "個 (things)", nin: "人", mai: "枚", dai: "台" }[type], sub: "Count: " + label, answer: right,
    options: opts(right, () => pick([make((n % 10) + 1, type), make(n, pick(["tsu", "nin", "mai", "dai"])), type === "nin" && n < 3 ? NUM.digits[n] + "にん" : type === "tsu" && n < 11 ? NUM.digits[n] + "つ" : make(rnd(10) + 1, type)])), key: "num" };
}

// ---------- question generators ----------
function vocabQ(v, pool) {
  const others = pool.filter(x => x !== v && x.e !== v.e && x.k !== v.k);
  const types = ["jp2en", "en2jp"]; if (v.j && /[一-鿿]/.test(v.j)) types.push("kanji2kana");
  const t = pick(types), key = "v:" + v.k + "|" + v.e;
  const dist = (f) => shuffle(uniq(shuffle(others).map(f).filter(Boolean))).slice(0, 3);
  if (t === "jp2en") { const right = v.e; return { kind: "Vocabulary · meaning", prompt: v.j ? v.j : v.k, sub: v.j ? v.k : "", answer: right, options: shuffle([right, ...dist(x => x.e !== right ? x.e : null)]), key }; }
  if (t === "en2jp") { const right = v.k + (v.j ? "【" + v.j + "】" : ""); return { kind: "Vocabulary · Japanese word", prompt: v.e, sub: "Which word means this?", answer: right, options: shuffle([right, ...dist(x => x.k + (x.j ? "【" + x.j + "】" : ""))]), key }; }
  const kanjiOthers = others.filter(x => x.j && /[一-鿿]/.test(x.j));
  const right = v.k;
  return { kind: "Vocabulary · reading", prompt: v.j, sub: "How is this read? (" + v.e + ")", answer: right, options: shuffle([right, ...shuffle(uniq(kanjiOthers.map(x => x.k).filter(k => k !== right))).slice(0, 3)]), key };
}
function grammarQ(item, l) {
  const [q, a, w, e] = item;
  return { kind: "Grammar · lesson " + l, prompt: ruby(q).replace("＿＿", '<span style="color:var(--red)">＿＿</span>').replace("＿＿", '<span style="color:var(--red)">＿＿</span>'), html: true, sub: e, answer: plain(a), options: shuffle([plain(a), ...w.map(plain)]), key: "g:" + q };
}
function orderQ(l) {
  const g = gramOf(l); if (!g) return null;
  const exs = g.pts.flatMap(p => p.x).filter(x => /\s/.test(plain(x[0]).trim()) && !/→|…/.test(x[0]));
  if (!exs.length) return null;
  const [jp, en] = pick(exs);
  const parts = plain(jp).replace(/。$/, "").split(/\s+/).filter(Boolean);
  if (parts.length < 3 || parts.length > 7) return null;
  return { kind: "Sentence order · lesson " + l, type: "order", prompt: en, sub: "Tap the pieces in the right order.", parts, answer: parts.join(" "), key: "o:" + jp };
}
function conjQ(maxL, pool) {
  const verbs = pool.map(verbInfo).filter(Boolean);
  if (!verbs.length) return null;
  const forms = [...MASU.filter(f => f.l <= maxL), ...FORMS.filter(f => f.l <= maxL)];
  if (!forms.length) return null;
  const vi = pick(verbs), F = pick(forms), src = vi.v.j && /ます$/.test(vi.v.j) ? vi.v.j : vi.kana;
  let right, wrong;
  if (F.mk) { right = F.mk(src); wrong = MASU.filter(x => x !== F).map(x => x.mk(src)).concat([src.replace(/ます$/, "ましょう")]); }
  else { right = conj(src, vi.group, F.f, vi.kuru); if (!right) return null; wrong = conjWrong(src, vi.group, F.f, right); }
  if (!right || wrong.length < 3) return null;
  return { kind: "Verb forms", prompt: src, sub: "Give the " + F.name + "  ·  " + vi.v.e, answer: right, options: shuffle([right, ...shuffle(wrong).slice(0, 3)]), key: "c:" + vi.kana + F.f, note: "Group " + ["", "I", "II", "III"][vi.group] + " verb" };
}
function adjQ(maxL, pool) {
  const adjs = pool.map(adjInfo).filter(Boolean); if (!adjs.length) return null;
  const forms = ADJF.filter(f => f.l <= maxL); if (!forms.length) return null;
  const a = pick(adjs), F = pick(forms), right = adjForm(a, F.f);
  return { kind: "Adjective forms", prompt: a.stem + (a.type === "na" ? "［な］" : ""), sub: "Give the " + F.name + "  ·  " + a.v.e, answer: right, options: shuffle([right, ...adjWrong(a, F.f, right)]), key: "a:" + a.stem + F.f, note: a.type === "na" ? "な-adjective" : "い-adjective" };
}

// Build a quiz for a set of lessons
function buildQuiz(lessons, n, opt) {
  const maxL = Math.max(...lessons);
  const pool = VOCAB.filter(v => lessons.includes(v.l));
  const poolAll = VOCAB.filter(v => v.l <= maxL);
  const items = lessons.flatMap(l => (gramOf(l) || { q: [] }).q.map(q => ({ q, l })));
  const qs = [], seen = new Set();
  const weightMiss = opt.focus;
  let guard = 0;
  while (qs.length < n && guard++ < n * 40) {
    const r = Math.random();
    let q = null;
    if (opt.vocab && (!opt.grammar || r < 0.5)) {
      let v;
      if (weightMiss && Math.random() < 0.5) { const missed = pool.filter(x => store.miss["v:" + x.k + "|" + x.e]); v = missed.length ? pick(missed) : null; }
      v = v || pick(pool); if (v) q = vocabQ(v, pool.length >= 8 ? pool : poolAll);
    } else if (opt.grammar) {
      const g = Math.random();
      if (g < 0.5 && items.length) {
        let it;
        if (weightMiss && Math.random() < 0.5) { const missed = items.filter(x => store.miss["g:" + x.q[0]]); it = missed.length ? pick(missed) : null; }
        it = it || pick(items); q = grammarQ(it.q, it.l);
      } else if (g < 0.65) q = orderQ(pick(lessons));
      else if (g < 0.8) q = maxL >= 4 ? conjQ(maxL, poolAll) : numberQ(maxL);
      else if (g < 0.9) q = maxL >= 8 ? adjQ(maxL, poolAll) : numberQ(maxL);
      else q = numberQ(pick(lessons.filter(l => l >= 3)) || maxL);
    }
    if (!q || !q.answer || seen.has(q.key + q.answer + q.prompt)) continue;
    if (q.options && (q.options.length < 2 || uniq(q.options).length !== q.options.length)) continue;
    seen.add(q.key + q.answer + q.prompt); qs.push(q);
  }
  return qs;
}

// ---------- kanji questions ----------
const kRead = c => [...(c.kun || []), ...(c.on || [])].join("・");
function kanjiQ(c, pool) {
  const others = pool.filter(x => x !== c);
  const types = ["meaning", "meaning2k"];
  if (kRead(c)) types.push("reading");
  const words = (c.words || []).filter(w => w[0] && w[1]);
  if (words.length) types.push("word", "word", "wordMeaning");
  const t = pick(types), key = "k:" + c.id + t;
  const d3 = (arr) => shuffle(uniq(arr.filter(Boolean))).slice(0, 3);
  if (t === "meaning") { const r = c.mean; return { kind: "Kanji · meaning", prompt: c.k, huge: true, sub: "What does this kanji mean?", answer: r, options: shuffle([r, ...d3(others.map(x => x.mean !== r ? x.mean : null))]), key }; }
  if (t === "meaning2k") return { kind: "Kanji · which kanji?", prompt: c.mean, sub: kRead(c) ? "Reading: " + kRead(c) : "", answer: c.k, options: shuffle([c.k, ...d3(others.map(x => x.k))]), key, bigopts: true };
  if (t === "reading") { const r = kRead(c); return { kind: "Kanji · readings", prompt: c.k, huge: true, sub: "Which readings belong to this kanji?", answer: r, options: shuffle([r, ...d3(others.map(x => kRead(x) !== r ? kRead(x) : null))]), key }; }
  const w = pick(words);
  const allWords = others.flatMap(x => x.words || []).filter(x => x[0] && x[1]);
  if (t === "wordMeaning" && w[2]) return { kind: "Kanji word · meaning", prompt: w[0], sub: "What does this word mean?", answer: w[2], options: shuffle([w[2], ...d3(allWords.map(x => x[2] !== w[2] ? x[2] : null))]), key: key + w[0] };
  return { kind: "Kanji word · reading", prompt: w[0], sub: w[2] ? "Meaning: " + w[2] : "How is this word read?", answer: w[1], options: shuffle([w[1], ...d3(allWords.map(x => x[1] !== w[1] ? x[1] : null))]), key: key + w[0] };
}
function buildKanjiQuiz(cards, n, opt) {
  const pool = cards.length >= 6 ? cards : KANJI.cards.slice(0, Math.max(12, cards.length));
  const qs = [], seen = new Set(); let guard = 0;
  while (qs.length < n && guard++ < n * 30) {
    let c;
    if (opt.focus && Math.random() < 0.5) { const m = cards.filter(x => Object.keys(store.miss).some(k => k.startsWith("k:" + x.id))); c = m.length ? pick(m) : null; }
    c = c || pick(cards);
    let q = opt.write && Math.random() < 0.25 ? { kind: "Kanji · write it", type: "write", card: c, prompt: c.mean, sub: (kRead(c) ? "Reading: " + kRead(c) + " · " : "") + "Write the kanji, then check.", answer: c.k, key: "w:" + c.id } : kanjiQ(c, pool);
    if (!q || seen.has(q.key + q.prompt) || (q.options && uniq(q.options).length < 2)) continue;
    seen.add(q.key + q.prompt); qs.push(q);
  }
  return qs;
}

// ---------- quiz runner ----------
let quiz = null;
function startQuiz(qs, title, onAgain, bestKey) {
  quiz = { qs, i: 0, score: 0, wrong: [], title, onAgain, bestKey, answered: false };
  renderQuiz();
}
function renderQuiz() {
  const q = quiz.qs[quiz.i];
  const head = `<div class="qtop"><span>${esc(quiz.title)}</span><span>${quiz.i + 1} / ${quiz.qs.length} · ✓ ${quiz.score}</span></div><div class="bar" style="margin-bottom:12px"><i style="width:${quiz.i / quiz.qs.length * 100}%"></i></div>`;
  let body = `<div class="qkind">${esc(q.kind)}${q.note ? ' <span class="tag">' + esc(q.note) + "</span>" : ""}</div>
   <div class="qprompt${q.huge ? " huge" : ""}">${q.html ? q.prompt : esc(q.prompt)}</div>${q.sub ? `<div class="qsub">${esc(q.sub)}</div>` : ""}`;
  if (q.type === "order") {
    quiz.built = [];
    quiz.bank = shuffle(q.parts.map((p, i) => ({ p, i })));
    body += `<div class="chips" id="built"></div><div class="chips" id="bank" style="border-style:solid"></div><div class="row"><button class="btn ghost" id="undo">Undo</button><button class="btn" id="check">Check</button></div>`;
  } else if (q.type === "write") {
    body += `<div class="pad"><div class="ghost" id="ghost" style="visibility:hidden">${esc(q.card.k)}</div><canvas id="cv"></canvas></div>
     <div class="row" style="margin-top:12px;justify-content:center"><button class="btn ghost" id="clear">Clear</button><button class="btn" id="reveal">Show answer</button></div>`;
  } else {
    body += `<div class="opts">${q.options.map((o, i) => `<button class="opt" data-i="${i}" style="${q.bigopts ? "font-family:'Klee One',serif;font-size:30px;text-align:center" : ""}">${esc(o)}</button>`).join("")}</div>`;
  }
  body += `<div id="fb"></div>`;
  view(`<main><div class="wrap">${head}<div class="qcard">${body}</div><div class="row" style="margin-top:12px;justify-content:space-between"><button class="btn ghost" id="quit">End quiz</button><button class="btn" id="next" style="display:none">Next</button></div></div></main>`, quiz.title, true);
  quiz.answered = false;
  $("#quit").onclick = () => finishQuiz();
  $("#next").onclick = () => { quiz.i++; quiz.i >= quiz.qs.length ? finishQuiz() : renderQuiz(); };
  if (q.type === "order") {
    const draw = () => {
      $("#built").innerHTML = quiz.built.map(b => `<span class="chip">${esc(b.p)}</span>`).join("");
      $("#bank").innerHTML = quiz.bank.map((b, i) => `<button class="chip" data-i="${i}">${esc(b.p)}</button>`).join("");
      $("#bank").querySelectorAll("button").forEach(btn => btn.onclick = () => { quiz.built.push(quiz.bank.splice(+btn.dataset.i, 1)[0]); draw(); });
    };
    draw();
    $("#undo").onclick = () => { if (quiz.built.length) { quiz.bank.push(quiz.built.pop()); draw(); } };
    $("#check").onclick = () => { if (quiz.answered) return; const got = quiz.built.map(b => b.p).join(" "); answer(got === q.answer, q, q.answer); };
  } else if (q.type === "write") {
    setupPad($("#cv"));
    $("#clear").onclick = () => setupPad($("#cv"));
    $("#reveal").onclick = () => {
      $("#ghost").style.visibility = "visible"; $("#ghost").style.color = "var(--red)"; $("#ghost").style.opacity = ".35";
      $("#reveal").remove();
      $("#fb").innerHTML = `<div class="fb">Compare with your drawing. Strokes: ${esc(q.card.strokes || "?")}.<div class="row" style="margin-top:10px"><button class="btn" id="selfok">I got it</button><button class="btn ghost" id="selfbad">Not yet</button></div></div>`;
      $("#selfok").onclick = () => answer(true, q, q.answer, true);
      $("#selfbad").onclick = () => answer(false, q, q.answer, true);
    };
  } else {
    document.querySelectorAll(".opt").forEach(b => b.onclick = () => {
      if (quiz.answered) return;
      const ok = q.options[+b.dataset.i] === q.answer;
      document.querySelectorAll(".opt").forEach(x => { x.disabled = true; if (q.options[+x.dataset.i] === q.answer) x.classList.add("ok"); });
      if (!ok) b.classList.add("bad");
      answer(ok, q, q.answer);
    });
  }
}
function answer(ok, q, right, self) {
  quiz.answered = true;
  if (ok) quiz.score++; else quiz.wrong.push(q);
  markMiss(q.key, ok); save();
  if (!self || true) $("#fb").innerHTML = `<div class="fb ${ok ? "ok" : "bad"}">${ok ? "Correct!" : "Answer: <b>" + esc(right) + "</b>"}</div>`;
  const nx = $("#next"); nx.style.display = ""; nx.textContent = quiz.i + 1 >= quiz.qs.length ? "See results" : "Next"; nx.focus();
}
function finishQuiz() {
  const done = quiz.i + (quiz.answered ? 1 : 0), total = Math.max(1, Math.min(done, quiz.qs.length));
  const pct = Math.round(quiz.score / total * 100);
  if (quiz.bestKey && done) { const [bag, k] = quiz.bestKey; store[bag][k] = Math.max(store[bag][k] || 0, pct); save(); }
  const wrong = quiz.wrong.map(q => `<div class="card"><div class="small muted">${esc(q.kind)}</div><div>${q.html ? q.prompt : esc(q.prompt)}</div><div>→ <b>${esc(q.answer)}</b></div></div>`).join("");
  view(`<main><div class="wrap"><div class="card result"><div class="muted">${esc(quiz.title)}</div><div class="big" style="margin:10px 0">${quiz.score} / ${total}</div><div>${pct}%</div>
   <div class="row" style="justify-content:center;margin-top:16px"><button class="btn" id="again">New quiz (new questions)</button><button class="btn ghost" id="done">Done</button></div></div>
   ${wrong ? "<h3 style='margin:18px 0 10px'>To review</h3><div class='misslist'>" + wrong + "</div>" : ""}</div></main>`, "Results", true);
  $("#again").onclick = quiz.onAgain;
  $("#done").onclick = () => route(true);
}
function setupPad(cv) {
  const r = cv.getBoundingClientRect(), dpr = window.devicePixelRatio || 1;
  cv.width = r.width * dpr; cv.height = r.height * dpr;
  const g = cv.getContext("2d"); g.scale(dpr, dpr); g.lineCap = g.lineJoin = "round"; g.lineWidth = Math.max(6, r.width / 32);
  g.strokeStyle = getComputedStyle(document.body).color;
  let down = false;
  const pt = e => { const b = cv.getBoundingClientRect(); return [e.clientX - b.left, e.clientY - b.top]; };
  cv.onpointerdown = e => { down = true; cv.setPointerCapture(e.pointerId); const [x, y] = pt(e); g.beginPath(); g.moveTo(x, y); g.lineTo(x + .1, y + .1); g.stroke(); };
  cv.onpointermove = e => { if (!down) return; const [x, y] = pt(e); g.lineTo(x, y); g.stroke(); };
  cv.onpointerup = cv.onpointercancel = () => down = false;
}

// ---------- views ----------
function view(html, title, quizMode) {
  $("#app").innerHTML = (quizMode ? "" : "") + html;
  window.scrollTo(0, 0);
}
function header(title, sub, back) {
  return `<header class="top"><div class="wrap">${back ? `<button class="back" id="back">‹ ${esc(back)}</button>` : ""}<h1>${title}</h1>${sub ? `<p>${sub}</p>` : ""}</div></header>`;
}
const bestTxt = v => v != null ? "Best " + v + "%" : "Not tried yet";

function learnHome() {
  const cards = LESSONS.map(l => { const g = gramOf(l), n = vocabOf(l).length, b = store.best["l" + l];
    return `<button class="les" data-l="${l}"><span class="n">${l}</span><span class="t">${esc(g ? g.t : "")}</span><span class="s">${n} words · ${bestTxt(b)}</span><span class="bar"><i style="width:${b || 0}%"></i></span></button>`; }).join("");
  view(header("Learn <small>みんなの日本語 I</small>", "Study one lesson’s words and grammar, then quiz yourself as often as you like."), true) ;
  $("#app").innerHTML += `<main><div class="wrap"><div class="grid">${cards}</div>
   <label class="chk" style="margin-top:16px"><input type="checkbox" id="furi" ${store.furi ? "checked" : ""}> Show furigana over kanji</label></div></main>`;
  document.querySelectorAll(".les").forEach(b => b.onclick = () => location.hash = "lesson-" + b.dataset.l);
  $("#furi").onchange = e => { store.furi = e.target.checked; document.body.classList.toggle("nofuri", !store.furi); save(); };
}
let lessonTab = "vocab";
function lessonView(l) {
  const g = gramOf(l) || { t: "", pts: [], q: [] }, vs = vocabOf(l);
  let body = "";
  if (lessonTab === "vocab") {
    body = `<div class="row" style="justify-content:space-between;margin-bottom:6px"><label class="chk"><input type="checkbox" id="hide"> Hide English (tap to reveal)</label><button class="btn ghost" id="flash">Flashcards</button></div>
     <div>${vs.map(v => `<div class="vrow"><span class="k">${esc(v.k)}</span><span class="j">${esc(v.j || "")}</span><span class="e">${esc(v.e)}</span></div>`).join("") || "<p class='muted'>No words found.</p>"}</div>`;
  } else if (lessonTab === "grammar") {
    body = g.pts.map(p => `<div class="card"><h3>${ruby(p.p)}</h3><div>${ruby(p.e)}</div>${p.x.map(x => `<div class="ex"><div class="jp">${ruby(x[0])}</div><div class="muted small">${esc(x[1])}</div></div>`).join("")}</div>`).join("");
  } else {
    body = `<div class="card"><h3>Lesson ${l} quiz</h3><p class="muted">Every quiz is freshly generated: word meanings and readings, grammar fill-ins, sentence ordering, verb and adjective forms, numbers. Repeat as often as you like.</p>
      <label class="field"><span>Questions</span><select id="qn"><option>10</option><option selected>15</option><option>20</option><option>30</option></select></label>
      <label class="chk"><input type="checkbox" id="qv" checked> Vocabulary</label><label class="chk"><input type="checkbox" id="qg" checked> Grammar</label>
      <label class="chk"><input type="checkbox" id="qf"> Focus on my mistakes</label>
      <button class="btn wide" id="go" style="margin-top:10px">Start quiz</button><p class="note">${bestTxt(store.best["l" + l])}</p></div>`;
  }
  view(header(`Lesson ${l}`, esc(g.t) + " · " + vs.length + " words", "All lessons") + `<main><div class="wrap"><div class="seg">
    <button data-t="vocab" class="${lessonTab === "vocab" ? "on" : ""}">Words</button><button data-t="grammar" class="${lessonTab === "grammar" ? "on" : ""}">Grammar</button><button data-t="quiz" class="${lessonTab === "quiz" ? "on" : ""}">Quiz</button></div>${body}</div></main>`);
  $("#back").onclick = () => location.hash = "learn";
  document.querySelectorAll(".seg button").forEach(b => b.onclick = () => { lessonTab = b.dataset.t; lessonView(l); });
  if (lessonTab === "vocab") {
    $("#hide").onchange = e => document.body.classList.toggle("hideen", e.target.checked);
    document.body.classList.remove("hideen");
    document.querySelectorAll(".vrow .e").forEach(e => e.onclick = () => e.classList.toggle("show"));
    $("#flash").onclick = () => flashcards(vs, "Lesson " + l, () => lessonView(l));
  }
  if (lessonTab === "quiz") {
    const go = () => { const opt = { vocab: $("#qv") ? $("#qv").checked : quiz.opt.vocab, grammar: $("#qg") ? $("#qg").checked : quiz.opt.grammar, focus: $("#qf") ? $("#qf").checked : quiz.opt.focus };
      if (!opt.vocab && !opt.grammar) opt.vocab = true;
      const n = $("#qn") ? +$("#qn").value : quiz.qs.length;
      const run = () => { startQuiz(buildQuiz([l], n, opt), "Lesson " + l + " quiz", run, ["best", "l" + l]); quiz.opt = opt; };
      run(); };
    $("#go").onclick = go;
  }
}
function flashcards(list, title, back) {
  let order = shuffle(list), i = 0, flipped = false;
  const draw = () => {
    const v = order[i];
    view(`<main><div class="wrap"><div class="qtop"><span>${esc(title)} · flashcards</span><span>${i + 1} / ${order.length}</span></div>
     <button class="qcard" id="fc" style="width:100%;min-height:260px;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:8px;text-align:center">
      <div style="font-size:34px;font-weight:900">${esc(v.j || v.k)}</div>${v.j ? `<div class="muted" style="font-size:20px">${flipped ? esc(v.k) : "&nbsp;"}</div>` : ""}<div style="font-size:19px">${flipped ? esc(v.e) : '<span class="muted">Tap to flip</span>'}</div></button>
     <div class="row" style="margin-top:12px;justify-content:space-between"><button class="btn ghost" id="prev">Previous</button><button class="btn ghost" id="exit">Close</button><button class="btn" id="nxt">Next</button></div></div></main>`);
    $("#fc").onclick = () => { flipped = !flipped; draw(); };
    $("#nxt").onclick = () => { i = (i + 1) % order.length; flipped = false; draw(); };
    $("#prev").onclick = () => { i = (i - 1 + order.length) % order.length; flipped = false; draw(); };
    $("#exit").onclick = back;
  };
  if (order.length) draw();
}
function reviseView() {
  const r = store.rev || { upto: 5, from: 1, n: 30, vocab: true, grammar: true, focus: true };
  view(header("Revise", "Mix everything from the lessons you choose into one long quiz.") + `<main><div class="wrap"><div class="card">
   <label class="field"><span>From lesson <b id="fv">${r.from}</b> up to lesson <b id="uv">${r.upto}</b></span>
   <span class="note">From</span><input type="range" id="from" min="1" max="25" value="${r.from}" aria-label="From lesson"><span class="note">Up to</span><input type="range" id="upto" min="1" max="25" value="${r.upto}" aria-label="Up to lesson"></label>
   <label class="field"><span>Questions</span><select id="rn">${[20, 30, 50, 80].map(x => `<option ${x === r.n ? "selected" : ""}>${x}</option>`).join("")}</select></label>
   <label class="chk"><input type="checkbox" id="rv" ${r.vocab ? "checked" : ""}> Vocabulary</label>
   <label class="chk"><input type="checkbox" id="rg" ${r.grammar ? "checked" : ""}> Grammar, forms and numbers</label>
   <label class="chk"><input type="checkbox" id="rf" ${r.focus ? "checked" : ""}> Bring back questions I got wrong</label>
   <button class="btn wide" id="rgo" style="margin-top:10px">Start revision</button>
   <p class="note">${Object.keys(store.miss).filter(k => !k.startsWith("k:") && !k.startsWith("w:")).length} items marked for review. ${store.best.rev != null ? "Best revision score " + store.best.rev + "%." : ""}</p></div>
   <div class="card"><h3>Mistake list</h3><p class="muted small">Questions you have missed get mixed back in more often until you answer them correctly.</p><button class="btn ghost" id="clearmiss">Clear mistake list</button></div></div></main>`);
  const sync = () => { let f = +$("#from").value, u = +$("#upto").value; if (f > u) { if (document.activeElement === $("#from")) u = f; else f = u; $("#from").value = f; $("#upto").value = u; } $("#fv").textContent = f; $("#uv").textContent = u; };
  $("#from").oninput = sync; $("#upto").oninput = sync;
  $("#clearmiss").onclick = () => { store.miss = {}; save(); reviseView(); };
  $("#rgo").onclick = () => {
    const o = { from: +$("#from").value, upto: +$("#upto").value, n: +$("#rn").value, vocab: $("#rv").checked, grammar: $("#rg").checked, focus: $("#rf").checked };
    if (!o.vocab && !o.grammar) o.vocab = true;
    store.rev = o; save();
    const ls = LESSONS.filter(l => l >= o.from && l <= o.upto);
    const run = () => startQuiz(buildQuiz(ls, o.n, o), `Revision · lessons ${o.from}–${o.upto}`, run, ["best", "rev"]);
    run();
  };
}
// ---------- kanji views ----------
function kanjiHome() {
  const L = KANJI.lessons;
  const parts = uniq(L.map(x => x.part));
  view(header("Kanji <small>漢字 N5–N4</small>", KANJI.cards.length + " kanji from your kanji book, lesson by lesson. Study the cards, then practise readings, meanings and writing.") + `<main><div class="wrap">
   <div class="card"><h3>Revise kanji</h3><label class="field"><span>Up to lesson <b id="kuv">${store.kup || 1}</b></span><input type="range" id="kup" min="1" max="${L.length}" value="${store.kup || 1}" aria-label="Up to kanji lesson"></label>
   <p class="note" id="kupn"></p><label class="chk"><input type="checkbox" id="kw" checked> Include writing practice</label>
   <div class="row"><button class="btn" id="kgo">Start revision (30)</button></div></div>
   ${parts.map(p => `<h2 style="margin:22px 0 10px;font-size:22px">${esc(p)}</h2><div class="grid">${L.map((x, i) => [x, i]).filter(([x]) => x.part === p).map(([x, i]) => { const b = store.kbest["k" + i];
     return `<button class="les" data-i="${i}"><span class="t">${esc(x.title)}</span><span style="font-family:'Klee One',serif;font-size:22px;letter-spacing:2px">${esc(x.kanji.map(id => (cardById[id] || {}).k || "").join(""))}</span><span class="s">${bestTxt(b)}</span><span class="bar"><i style="width:${b || 0}%"></i></span></button>`; }).join("")}</div>`).join("")}
   </div></main>`);
  const upd = () => { const u = +$("#kup").value; $("#kuv").textContent = u; const n = L.slice(0, u).reduce((s, x) => s + x.kanji.length, 0); $("#kupn").textContent = `${L[u - 1] ? L[u - 1].title : ""} · ${n} kanji in total`; };
  $("#kup").oninput = upd; upd();
  $("#kgo").onclick = () => { const u = +$("#kup").value; store.kup = u; save();
    const cards = L.slice(0, u).flatMap(x => x.kanji).map(id => cardById[id]).filter(Boolean);
    const w = $("#kw").checked;
    const run = () => startQuiz(buildKanjiQuiz(cards, 30, { focus: true, write: w }), "Kanji revision · up to " + L[u - 1].title, run, null); run(); };
  document.querySelectorAll(".les").forEach(b => b.onclick = () => location.hash = "klesson-" + b.dataset.i);
}
function kLessonView(i) {
  const x = KANJI.lessons[i]; if (!x) return kanjiHome();
  const cards = x.kanji.map(id => cardById[id]).filter(Boolean);
  view(header(esc(x.title), esc(x.part) + " · " + cards.length + " kanji", "Kanji") + `<main><div class="wrap">
   <div class="kgrid">${cards.map(c => `<button class="kcell" data-id="${c.id}"><small>${c.id}</small>${esc(c.k)}</button>`).join("")}</div>
   <div class="card" style="margin-top:16px"><h3>Practice this lesson</h3><p class="muted small">New random questions every time: meanings, readings, words from the book, and writing on the pad.</p>
   <label class="chk"><input type="checkbox" id="kw2" checked> Include writing practice</label>
   <div class="row"><button class="btn" id="kq">Start practice (15)</button><button class="btn ghost" id="kf">Flashcards</button></div><p class="note">${bestTxt(store.kbest["k" + i])}</p></div></div></main>`);
  $("#back").onclick = () => location.hash = "kanji";
  document.querySelectorAll(".kcell").forEach(b => b.onclick = () => location.hash = "kcard-" + b.dataset.id);
  $("#kq").onclick = () => { const w = $("#kw2").checked; const run = () => startQuiz(buildKanjiQuiz(cards, 15, { write: w }), x.title + " · kanji", run, ["kbest", "k" + i]); run(); };
  $("#kf").onclick = () => flashcards(cards.map(c => ({ j: c.k, k: kRead(c), e: c.mean })), x.title, () => kLessonView(i));
}
function kCardView(id) {
  const c = cardById[id]; if (!c) return kanjiHome();
  const li = KANJI.lessons.findIndex(x => x.kanji.includes(c.id));
  const ids = li >= 0 ? KANJI.lessons[li].kanji : [];
  const pos = ids.indexOf(c.id);
  view(header(`<span style="font-family:'Klee One',serif">${esc(c.k)}</span> <small>No. ${c.id}</small>`, esc(c.mean), li >= 0 ? KANJI.lessons[li].title : "Kanji") + `<main><div class="wrap">
   <div class="card"><div class="khead"><div class="kbig">${esc(c.k)}</div><div>
    ${c.kun && c.kun.length ? `<div class="small muted">kun (Japanese) readings</div><div class="rd">${c.kun.map(r => `<span>${esc(r)}</span>`).join("")}</div>` : ""}
    ${c.on && c.on.length ? `<div class="small muted">on (Chinese) readings</div><div class="rd">${c.on.map(r => `<span class="on">${esc(r)}</span>`).join("")}</div>` : ""}
    <div class="small muted" style="margin-top:6px">Meaning</div><div>${esc(c.mean)}</div>
    ${c.strokes ? `<div class="small muted" style="margin-top:6px">Strokes</div><div>${esc(c.strokes)}</div>` : ""}</div></div></div>
   ${c.ex ? `<div class="card"><h3>How this kanji was formed</h3><div class="ex">${esc(c.ex)}</div></div>` : ""}
   ${c.words && c.words.length ? `<div class="card"><h3>Words</h3><table class="w">${c.words.map(w => `<tr><td>${esc(w[0])}</td><td>${esc(w[1] || "")}</td><td>${esc(w[2] || "")}</td></tr>`).join("")}</table></div>` : ""}
   <div class="card"><h3>Write it</h3><p class="muted small">Trace over the grey model, then clear and try from memory.</p>
    <div class="pad"><div class="ghost" id="ghost">${esc(c.k)}</div><canvas id="cv"></canvas></div>
    <div class="row" style="justify-content:center;margin-top:10px"><button class="btn ghost" id="clr">Clear</button><button class="btn ghost" id="tg">Hide model</button></div></div>
   <div class="row" style="justify-content:space-between"><button class="btn ghost" id="pv" ${pos > 0 ? "" : "disabled"}>‹ Previous</button><button class="btn ghost" id="nx" ${pos >= 0 && pos < ids.length - 1 ? "" : "disabled"}>Next ›</button></div>
   </div></main>`);
  $("#back").onclick = () => location.hash = li >= 0 ? "klesson-" + li : "kanji";
  setupPad($("#cv"));
  $("#clr").onclick = () => setupPad($("#cv"));
  $("#tg").onclick = e => { const g = $("#ghost"); const h = g.style.visibility === "hidden"; g.style.visibility = h ? "visible" : "hidden"; e.target.textContent = h ? "Hide model" : "Show model"; };
  if (pos > 0) $("#pv").onclick = () => location.hash = "kcard-" + ids[pos - 1];
  if (pos >= 0 && pos < ids.length - 1) $("#nx").onclick = () => location.hash = "kcard-" + ids[pos + 1];
}

// ---------- routing ----------
function route(force) {
  const h = location.hash.slice(1) || "learn";
  const tab = h.startsWith("k") ? "kanji" : h.startsWith("revise") ? "revise" : "learn";
  document.querySelectorAll("nav.tabs a").forEach(a => a.classList.toggle("on", a.id === "t-" + tab));
  let m;
  if ((m = h.match(/^lesson-(\d+)$/))) lessonView(+m[1]);
  else if ((m = h.match(/^klesson-(\d+)$/))) kLessonView(+m[1]);
  else if ((m = h.match(/^kcard-(\d+)$/))) kCardView(+m[1]);
  else if (h === "revise") reviseView();
  else if (h === "kanji") kanjiHome();
  else learnHome();
}
window.addEventListener("hashchange", () => { lessonTab = /^lesson-/.test(location.hash.slice(1)) ? lessonTab : "vocab"; route(); });
document.querySelectorAll("nav.tabs a").forEach(a => a.addEventListener("click", () => { if (location.hash === a.getAttribute("href")) route(); }));
route();
}
