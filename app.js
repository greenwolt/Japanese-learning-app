{
const $ = s => document.querySelector(s);
const esc = s => String(s).replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const ruby = s => esc(s).replace(/\{([^|{}]+)\|([^{}]+)\}/g, "<ruby>$1<rt>$2</rt></ruby>");
const plain = s => String(s).replace(/\{([^|{}]+)\|([^{}]+)\}/g, "$1");
// furigana: put the kana reading over each kanji run of a word (食べます + たべます -> 食[た]べます)
const KJR = /[一-鿿々〆ヶ]+/g;
function furi(j, k) {
  if (!j) return esc(k || "");
  if (!k || !/[一-鿿々]/.test(j)) return esc(j);
  // several spellings in one entry (早く、速く / 夫／主人): align each part on its own
  const SEP = /([、／])/;
  if (SEP.test(j)) {
    const jp = j.split(SEP), kp = k.split(SEP);
    if (kp.length === jp.length) return jp.map((p, i) => i % 2 ? esc(p) : furi(p, kp[i])).join("");
    if (kp.length === 1) return jp.map(p => SEP.test(p) ? esc(p) : furi(p, k)).join("");
  }
  const parts = j.split(/([一-鿿々〆ヶ]+)/).filter(x => x !== "");
  const reEsc = s => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  try {
    const re = new RegExp("^" + parts.map(p => /^[一-鿿々〆ヶ]+$/.test(p) ? "(.+?)" : reEsc(p)).join("") + "$");
    const m = k.match(re);
    if (m) {
      let g = 1;
      return parts.map(p => /^[一-鿿々〆ヶ]+$/.test(p) ? `<ruby>${esc(p)}<rt>${esc(m[g++])}</rt></ruby>` : esc(p)).join("");
    }
  } catch (e) {}
  return `<ruby>${esc(j)}<rt>${esc(k)}</rt></ruby>`;
}
const vfuri = v => furi(v.j, v.k);
const rnd = n => Math.floor(Math.random() * n);
const pick = a => a[rnd(a.length)];
const shuffle = a => { a = a.slice(); for (let i = a.length - 1; i > 0; i--) { const j = rnd(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const uniq = a => [...new Set(a)];

const VOCAB = window.VOCAB || []; VOCAB.forEach((v, i) => v.i = i);
const GRAMMAR = window.GRAMMAR || [];
const KANJI = window.KANJI || { lessons: [], cards: [] };
const NUM = window.NUMBERS;
const LESSONS = Array.from({ length: 25 }, (_, i) => i + 1);
const vocabOf = l => VOCAB.filter(v => v.l === l);
const gramOf = l => GRAMMAR.find(g => g.l === l);
const cardById = {}; KANJI.cards.forEach(c => cardById[c.id] = c);

// ---------- storage (convenience only) ----------
const KEY = "nihongo-study-v1";
let store = { best: {}, kbest: {}, miss: {}, furi: true, lang: "en" };
try { store = Object.assign(store, JSON.parse(localStorage.getItem(KEY) || "{}")); } catch (e) {}
const save = () => { try { localStorage.setItem(KEY, JSON.stringify(store)); } catch (e) {} };
const markMiss = (k, ok) => { if (!k) return; const m = store.miss[k] || 0; store.miss[k] = ok ? Math.max(0, m - 1) : m + 1; if (!store.miss[k]) delete store.miss[k]; };
// Azerbaijani: data/az.js holds translations; tr() falls back to English when one is missing
const AZ = window.AZ || {};
// Azerbaijani ordinal ending follows the last spoken number word: 1-ci, 3-cü, 6-cı, 9-cu, 10-cu, 40-cı …
const azOrd = n => { n = +n; const one = n % 10, ten = Math.floor(n % 100 / 10);
  const suf = one ? ["", "ci", "ci", "cü", "cü", "ci", "cı", "ci", "ci", "cu"][one] : ["", "cu", "ci", "cu", "cı", "ci", "cı", "ci", "ci", "cı"][ten] || "ci"; return n + "-" + suf; };
const T = (s, ...a) => String((store.lang === "az" && AZ.ui && AZ.ui[s]) || s).replace(/\{(\d)(:o)?\}/g, (m, i, o) => o ? azOrd(a[i]) : a[i]);
const ve = v => tr(v.e, "v", v.i);
const tr = (en, kind, id) => (store.lang === "az" && AZ[kind] && AZ[kind][id] != null && AZ[kind][id] !== "") ? AZ[kind][id] : en;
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
  return shuffle(uniq(out.filter(x => x && x !== right && !x.includes("undefined") && !/(^|\s)[んっゃゅょ]/.test(x)))).slice(0, 3);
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
// wrong options are the SAME form built with a typical mistake (い-adj treated as な-adj, い kept, etc.)
function adjWrong(a, f, right) {
  const s = a.stem, b = s.slice(0, -1);
  const W = a.type === "na" ? {
    neg: [s + "くないです", s + "ないです", s + "な じゃ ありません", s + "じゃ ないでした"],
    past: [s + "かったです", s + "だったでした", s + "なでした", s + "でしたです"],
    pastneg: [s + "くなかったです", s + "じゃ ありませんだった", s + "な じゃ ありませんでした", s + "じゃ ないでした"],
    te: [s + "くて", s + "なで", s + "て", s + "だって"],
    naru: [s + "く なります", s + "な なります", s + "で なります", s + "に なるます"],
    noun: [s + " ～", s + "の ～", s + "い ～", s + "に ～"] } : {
    neg: [s + "くないです", s + "じゃ ありません", b + "いじゃ ないです", s + "ないです"],
    past: [s + "でした", s + "かったです", b + "かったでした", s + "だったです"],
    pastneg: [s + "じゃ ありませんでした", s + "くなかったです", b + "くないでした", b + "くなかったでした"],
    te: [s + "くて", s + "で", s + "て", b + "って"],
    naru: [s + "に なります", s + "く なります", b + "に なります", b + "くて なります"],
    noun: [s + "な ～", s + "の ～", b + "な ～", b + "く ～"] };
  let out = W[f] || [];
  if (s === "いい") out = { neg: ["いくないです", "いいくないです", "いいじゃ ありません"], past: ["いかったです", "いいかったです", "いいでした"], pastneg: ["いくなかったです", "いいくなかったです", "いいじゃ ありませんでした"],
    te: ["いくて", "いいくて", "いいで"], naru: ["いく なります", "いいく なります", "いいに なります"], noun: ["いいな ～", "よい な ～", "いいの ～"] }[f] || out;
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
  // wrong options = the right reading with one typical mistake in it, so they all look alike
  const opts = (right, alsoRight, near) => {
    const bad = uniq(numMutants(right)).filter(x => x !== right && !(alsoRight || []).includes(x));
    const pickd = shuffle(bad).slice(0, 3);
    for (const x of shuffle(near)) if (pickd.length < 3 && x !== right && !pickd.includes(x) && !(alsoRight || []).includes(x)) pickd.push(x);
    return shuffle([right, ...pickd]);
  };
  if (k === "price") {
    const n = pick([rnd(90) + 10, (rnd(9) + 1) * 100 + pick([0, 50, rnd(100)]), (rnd(9) + 1) * 1000 + pick([0, 300, 600, 800, rnd(1000)]), (rnd(9) + 1) * 1000 + (rnd(9) + 1) * 100, (rnd(9) + 1) * 10000 + (rnd(9) + 1) * 1000]);
    const right = numKana(n) + "えん";
    return { kind: T("Numbers · lesson 3"), prompt: "¥" + n.toLocaleString("en"), sub: T("How do you say this price?"), answer: right,
      options: opts(right, [], [numKana(n, true), ...[1, -1, 10, -10, 100, -100, 1000, -1000].map(d => numKana(n + d))].filter(Boolean).map(x => x + "えん")), key: "num" };
  }
  if (k === "time") {
    const h = rnd(12) + 1, m = pick([0, 1, 3, 4, 6, 8, 10, 15, 20, 30, 40, 45, 50, 5 + rnd(55)]);
    const right = NUM.hours[h] + (m ? minKana(m) : "");
    const alt = m === 30 ? [NUM.hours[h] + "さんじゅっぷん", NUM.hours[h] + "さんじっぷん"] : [];
    return { kind: T("Time · lesson 4"), prompt: h + ":" + String(m).padStart(2, "0"), sub: T("How do you say this time?"), answer: right,
      options: opts(right, alt, [NUM.hours[h % 12 + 1] + (m ? minKana(m) : ""), NUM.hours[(h + 10) % 12 + 1] + (m ? minKana(m) : ""), m ? NUM.hours[h] + minKana(m, true) : NUM.hours[(h + 1) % 12 + 1], m && m < 59 ? NUM.hours[h] + minKana(m + 1) : NUM.hours[h] + "はん"]), key: "num" };
  }
  if (k === "date") {
    const MON = ["", "January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"].map(m => T(m));
    const mo = rnd(12) + 1, d = Math.min([0, 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][mo], pick([rnd(31) + 1, rnd(10) + 1, pick([14, 20, 24, 19, 17])]));
    const right = NUM.months[mo] + NUM.days[d];
    return { kind: T("Dates · lesson 5"), prompt: store.lang === "az" ? d + " " + MON[mo] : MON[mo] + " " + d, sub: T("How do you say this date in Japanese?"), answer: right,
      options: opts(right, [], [NUM.months[mo] + NUM.days[d % 28 + 1], NUM.months[mo % 12 + 1] + NUM.days[d], NUM.months[mo] + NUM.days[(d + 9) % 28 + 1], NUM.months[(mo + 10) % 12 + 1] + NUM.days[d]]), key: "num" };
  }
  const n = rnd(10) + 1;
  const type = pick(["tsu", "nin", "mai", "dai"]);
  const label = T({ tsu: "things", nin: "people", mai: "sheets (flat things: paper, stamps, shirts)", dai: "machines (cars, computers)" }[type]);
  const make = (x, t) => t === "tsu" ? NUM.tsu[x] : t === "nin" ? NUM.nin[x].split("／")[0] : numKana(x) + (t === "mai" ? "まい" : "だい");
  const right = make(n, type);
  return { kind: T("Counters · lesson 11"), prompt: n + " " + label.split(" (")[0], sub: T("How do you count these?") + (label.includes("(") ? " " + label.slice(label.indexOf("(")) : ""), answer: right,
    options: opts(right, type === "nin" ? NUM.nin[n].split("／") : [], [make(n % 10 + 1, type), make(n, type === "mai" ? "dai" : "mai"), make((n + 8) % 10 + 1, type), make(n, type === "tsu" ? "nin" : "tsu")]), key: "num" };
}
// one-mistake variants of a number reading (sound changes learners mix up)
const NUM_SWAPS = [["さんびゃく", "さんひゃく"], ["ろっぴゃく", "ろくひゃく"], ["はっぴゃく", "はちひゃく"], ["ひゃく", "びゃく"], ["さんぜん", "さんせん"], ["はっせん", "はちせん"], ["せん", "ぜん"], ["よん", "し"], ["きゅう", "く"],
  ["いっぷん", "いちふん"], ["さんぷん", "さんふん"], ["よんぷん", "よんふん"], ["ろっぷん", "ろくふん"], ["はっぷん", "はちふん"], ["じゅっぷん", "じゅうふん"], ["にふん", "にぷん"], ["ごふん", "ごぷん"], ["ななふん", "ななぷん"], ["きゅうふん", "きゅうぷん"],
  [/^よじ/, "よんじ"], [/^しちじ/, "ななじ"], [/^くじ/, "きゅうじ"], ["はん", "さんじゅう"], ["しがつ", "よんがつ"], ["しちがつ", "ななが" + "つ"], ["くがつ", "きゅうがつ"],
  ["ついたち", "いちにち"], ["ふつか", "ににち"], ["みっか", "さんにち"], ["よっか", "よんにち"], ["いつか", "ごにち"], ["むいか", "ろくにち"], ["なのか", "ななにち"], ["ようか", "はちにち"], ["ここのか", "きゅうにち"], ["とおか", "じゅうにち"], ["はつか", "にじゅうにち"],
  ["ようか", "よっか"], ["よっか", "ようか"], ["みっか", "むいか"], ["むいか", "みっか"], ["いつか", "いっか"], ["ここのか", "このか"],
  ["ひとつ", "いちつ"], ["ふたつ", "につ"], ["みっつ", "さんつ"], ["よっつ", "よんつ"], ["いつつ", "ごつ"], ["むっつ", "ろくつ"], ["ななつ", "しちつ"], ["やっつ", "はちつ"], ["ここのつ", "きゅうつ"], ["とお", "じゅうつ"],
  ["ひとり", "いちにん"], ["ふたり", "ににん"], ["よにん", "よんにん"], ["ひとり", "ひとにん"], ["ふたり", "ふたにん"], ["きゅうにん", "くにん"]];
function numMutants(s) {
  const out = [];
  NUM_SWAPS.forEach(([a, b]) => { if (a instanceof RegExp) { if (a.test(s)) out.push(s.replace(a, b)); return; } let i = s.indexOf(a); while (i >= 0) { out.push(s.slice(0, i) + b + s.slice(i + a.length)); i = s.indexOf(a, i + 1); } });
  return out;
}

// ---------- question generators ----------
// what kind of entry a word is, so wrong answers are always the same kind (a sentence never sits among single words)
const isKata = s => /^[゠-ヿー［］～\s]+$/.test(s);
function vkind(v) {
  if (v._kind) return v._kind;
  let c;
  if (/[。？！?]/.test(v.k) || /\S\s+\S/.test(v.k.replace(/［[^］]*］/g, ""))) c = "phrase";
  else if (/^～|～$/.test(v.k)) c = "affix";
  else if (v.g) c = "verb";
  else if (v.pos === "i") c = "iadj";
  else if (/［な］/.test(v.k)) c = "naadj";
  else if (/^(who|what|where|when|how|which|why|whose)\b/i.test(v.e)) c = "qword";
  else if (/[0-9]/.test(v.j || "") || /^(one|two|three|four|five|six|seven|eight|nine|ten)\b/.test(v.e) && /つ$|り$|とお$/.test(v.k)) c = "num";
  else if (/^(yes|no|oh|ah|well|um|er|hey|right|o\.?k)\b/i.test(v.e) && bare(v.k).length <= 4) c = "interj";
  else c = "noun";
  return (v._kind = c);
}
// English senses of a meaning, for spotting two options that would both be right
const senses = e => e.toLowerCase().replace(/\([^)]*\)|\[[^\]]*\]/g, "").split(/[,;\/]/).map(s => s.replace(/[.!?~]/g, "").replace(/^\s*(to|a|an|the)\s+/, "").trim()).filter(Boolean);
const STOP = new Set(["a", "an", "the", "to", "of", "in", "on", "at", "and", "or", "one", "one's", "is", "it", "be", "for", "with", "this", "that", "do", "does", "you", "i", "my", "your", "e.g."]);
const words = e => new Set(e.toLowerCase().replace(/\([^)]*\)/g, "").split(/[^a-z']+/).filter(w => w.length > 2 && !STOP.has(w)));
function sameMeaning(a, b) {
  if (a.e === b.e || a.k === b.k) return true;
  const sa = senses(a.e), sb = senses(b.e);
  if (sa.some(s => sb.includes(s))) return true;
  const wa = words(a.e), wb = words(b.e); let shared = 0; wa.forEach(w => wb.has(w) && shared++);
  return shared > 0 && (shared >= Math.min(wa.size, wb.size) || shared >= 2);
}
const bare = k => k.replace(/［[^］]*］|～|\s/g, "");
// pick the 3 most confusable words: same kind first, then same script, similar length, same first sound, nearby lesson
function similarWords(v, pool, avoid) {
  const kind = vkind(v), kb = bare(v.k), kata = isKata(v.k);
  const fallback = { affix: "noun", num: "noun", qword: "noun", interj: "noun", naadj: "iadj", iadj: "naadj", noun: "affix" }[kind];
  const score = x => {
    const xb = bare(x.k); let s = Math.random() * 2.5;
    if (vkind(x) === kind) s += 10; else if (vkind(x) === fallback) s += 4; else if (kind === "phrase" || vkind(x) === "phrase" || kind === "verb" || vkind(x) === "verb") return -99;
    if (isKata(x.k) === kata) s += 3;
    const d = Math.abs(xb.length - kb.length); s += d === 0 ? 2 : d === 1 ? 1.5 : d <= 2 ? 0.7 : 0;
    if (xb[0] === kb[0]) s += 1.5;
    if (kind === "verb" && x.g === v.g) s += 0.8;
    if (Math.abs(x.l - v.l) <= 2) s += 1;
    if (avoid && avoid.has(x.k)) s -= 3;
    return s;
  };
  const out = [];
  for (const x of pool.map(x => [x, score(x)]).filter(a => a[1] > 0).sort((a, b) => b[1] - a[1]).map(a => a[0])) {
    if (out.length === 3) break;
    if (x === v || sameMeaning(x, v) || out.some(o => sameMeaning(o, x) || bare(o.k) === bare(x.k))) continue;
    out.push(x);
  }
  return out;
}
// translation questions, both ways, in kana only (kanji have their own section)
function vocabQ(v, pool, avoid, dir) {
  const others = similarWords(v, pool.length >= 40 ? pool : VOCAB.filter(x => x.l <= Math.max(v.l, 6)), avoid);
  if (others.length < 3) return null;
  const t = dir || pick(["jp2en", "en2jp"]), key = "v:" + v.k + "|" + v.e;
  if (t === "jp2en") return { kind: T("Vocabulary · meaning"), prompt: v.k, sub: T("What does this mean?"), answer: ve(v), options: shuffle([v, ...others].map(ve)), key, word: v };
  return { kind: T("Vocabulary · Japanese word"), prompt: ve(v), sub: T("Which word means this?"), answer: v.k, options: shuffle([v, ...others].map(x => x.k)), key, word: v };
}
function grammarQ(item, l) {
  const [q, a, w, e0] = item, e = tr(e0, "gq", l + "." + gramOf(l).q.indexOf(item));
  const oh = {}; [a, ...w].forEach(x => oh[plain(x)] = ruby(x));
  return { kind: T("Grammar · lesson {0}", l), prompt: ruby(q).replace("＿＿", '<span style="color:var(--red)">＿＿</span>').replace("＿＿", '<span style="color:var(--red)">＿＿</span>'), html: true, sub: e, answer: plain(a), options: shuffle([plain(a), ...w.map(plain)]), oh, key: "g:" + q };
}
function orderQ(l) {
  const g = gramOf(l); if (!g) return null;
  const exs = g.pts.flatMap((p, i) => p.x.map((x, j) => [x[0], tr(x[1], "gx", l + "." + i + "." + j)])).filter(x => /\s/.test(plain(x[0]).trim()) && !/→|…/.test(x[0]));
  if (!exs.length) return null;
  const [jp, en] = pick(exs);
  const parts = jp.replace(/。$/, "").split(/\s+/).filter(Boolean);  // keep {漢字|かな} so the pieces show furigana
  if (parts.length < 3 || parts.length > 7) return null;
  return { kind: T("Sentence order · lesson {0}", l), type: "order", prompt: en, sub: T("Tap the pieces in the right order."), parts, answer: parts.map(plain).join(" "), key: "o:" + jp };
}
// furigana for conjugated forms: reuse the kanji readings of the ます-form (来 changes: く/こ/き)
function formFuri(text, src, kanaSrc) {
  const m = String(furi(src, kanaSrc)).matchAll(/<ruby>([^<]+)<rt>([^<]+)<\/rt><\/ruby>/g);
  const map = {}; for (const x of m) map[x[1]] = x[2];
  return esc(text).replace(KJR, run => {
    let r = map[run];
    if (run === "来") r = /来(る|れ)/.test(text) ? "く" : /来(な|よ)/.test(text) ? "こ" : "き";
    return r ? `<ruby>${run}<rt>${esc(r)}</rt></ruby>` : run;
  });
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
  const options = shuffle([right, ...shuffle(wrong).slice(0, 3)]), oh = {};
  options.forEach(o => oh[o] = formFuri(o, src, vi.kana));
  return { kind: T("Verb forms"), prompt: formFuri(src, src, vi.kana), html: true, sub: T("Give the {0}", T(F.name)) + "  ·  " + ve(vi.v), answer: right, options, oh, key: "c:" + vi.kana + F.f, word: vi.v, note: T("Group {0} verb", ["", "I", "II", "III"][vi.group]), explain: F.mk ? "" : ruleText(vi, src, F.f) };
}
// short explanation of how the form is made, shown after answering
function ruleText(vi, src, f) {
  const end = { te: "て", ta: "た", nai: "ない", dict: "る", nakatta: "なかった", tai: "たい" }[f];
  if (f === "tai") return T("Any group: drop ます, add たい.");
  if (vi.group === 3) return T(vi.kuru ? "Irregular: 来ます → 来る (くる) / 来ない (こない) / 来て, 来た (きて, きた)." : "Irregular: します → する / しない / して / した.");
  if (vi.group === 2) return T("Group II: drop ます, add {0}.", end);
  const last = src.replace(/ます$/, "").slice(-1);
  const r = ROW[last]; if (!r) return "";
  if (f === "te" || f === "ta") {
    if (/行きます$|(^|\s)いきます$/.test(src)) return T("Exception: 行きます → 行って / 行った.");
    const e = r[2], e2 = f === "ta" ? e.replace(/て$/, "た").replace(/で$/, "だ") : e;
    return T("Group I") + `: ${last}ます → ${e2}`;
  }
  if (f === "dict") return T("Group I") + `: ${last} (${T("i-row")}) → ${r[0]} (${T("u-row")})`;
  return T("Group I") + `: ${last} (${T("i-row")}) → ${r[1]} (${T("a-row")}) + ${f === "nai" ? "ない" : "なかった"}${last === "い" ? " (い → わ)" : ""}`;
}
// a drill on one verb form, using every verb from lesson 4 up to `maxL`
function drillQuiz(maxL, form, n) {
  const verbs = VOCAB.filter(v => v.l <= maxL).map(verbInfo).filter(Boolean);
  const F = FORMS.find(x => x.f === form);
  const qs = [], seen = new Set(); let guard = 0;
  while (qs.length < n && guard++ < n * 20) {
    const vi = pick(verbs), src = vi.v.j && /ます$/.test(vi.v.j) ? vi.v.j : vi.kana;
    if (seen.has(src) && seen.size < verbs.length) continue;
    const right = conj(src, vi.group, form, vi.kuru); if (!right) continue;
    const wrong = conjWrong(src, vi.group, form, right); if (wrong.length < 3) continue;
    seen.add(src);
    const options = shuffle([right, ...wrong.slice(0, 3)]), oh = {};
    options.forEach(o => oh[o] = formFuri(o, src, vi.kana));
    qs.push({ kind: T("{0} drill", T(F.name)), prompt: formFuri(src, src, vi.kana), html: true, sub: ve(vi.v), answer: right, options, oh,
      key: "c:" + vi.kana + form, note: T("Group {0} verb", ["", "I", "II", "III"][vi.group]), explain: ruleText(vi, src, form) });
  }
  return qs;
}
function adjQ(maxL, pool) {
  const adjs = pool.map(adjInfo).filter(Boolean); if (!adjs.length) return null;
  const forms = ADJF.filter(f => f.l <= maxL); if (!forms.length) return null;
  const a = pick(adjs), F = pick(forms), right = adjForm(a, F.f);
  return { kind: T("Adjective forms"), prompt: a.stem + (a.type === "na" ? "［な］" : ""), sub: T("Give the {0}", T(F.name)) + "  ·  " + ve(a.v), answer: right, options: shuffle([right, ...adjWrong(a, F.f, right)]), key: "a:" + a.stem + F.f, word: a.v, note: T(a.type === "na" ? "な-adjective" : "い-adjective") };
}

// Build a quiz for a set of lessons
function buildQuiz(lessons, n, opt) {
  const maxL = Math.max(...lessons);
  const pool = VOCAB.filter(v => lessons.includes(v.l));
  const poolAll = VOCAB.filter(v => v.l <= maxL);
  const items = lessons.flatMap(l => (gramOf(l) || { q: [] }).q.map(q => ({ q, l })));
  const qs = [], seen = new Set(), usedWords = new Set();
  const weightMiss = opt.focus;
  // each word is asked once per quiz, in one direction only (no "same word in reverse" later on)
  const fresh = () => pool.filter(x => !usedWords.has(x.k) && !usedWords.has(x.e));
  let guard = 0;
  const lpool = opt.listen ? LISTEN.filter(x => x.L <= maxL) : [];
  const lshare = !lpool.length ? 0 : (opt.vocab || opt.grammar) ? 0.2 : 1;
  while (qs.length < n && guard++ < n * 40) {
    let q = null;
    if (Math.random() < lshare) {
      q = listenQ(pick(lpool), lpool);
      if (q && !seen.has(q.key) && new Set(q.options).size === 4) { seen.add(q.key); qs.push(q); }
      continue;
    }
    const r = Math.random();
    if (opt.vocab && (!opt.grammar || r < 0.5)) {
      let v; const left = fresh();
      if (!left.length) { if (!opt.grammar) break; continue; }
      if (weightMiss && Math.random() < 0.5) { const missed = left.filter(x => store.miss["v:" + x.k + "|" + x.e]); v = missed.length ? pick(missed) : null; }
      v = v || pick(left);
      q = vocabQ(v, poolAll, usedWords);
      if (!q) { usedWords.add(v.k); continue; }
      usedWords.add(v.k); usedWords.add(v.e);
    } else if (opt.grammar) {
      const g = Math.random();
      if (g < 0.5 && items.length) {
        let it;
        if (weightMiss && Math.random() < 0.5) { const missed = items.filter(x => store.miss["g:" + x.q[0]]); it = missed.length ? pick(missed) : null; }
        it = it || pick(items); q = grammarQ(it.q, it.l);
      } else if (g < 0.65) q = orderQ(pick(lessons));
      else if (g < 0.8) q = maxL >= 4 ? conjQ(maxL, poolAll.filter(v => !usedWords.has(v.k))) : numberQ(maxL);
      else if (g < 0.9) q = maxL >= 8 ? adjQ(maxL, poolAll.filter(v => !usedWords.has(v.k))) : numberQ(maxL);
      else q = numberQ(pick(lessons.filter(l => l >= 3)) || maxL);
    }
    if (!q || !q.answer || seen.has(q.key + q.answer + q.prompt)) continue;
    if (q.options && (q.options.length < 2 || uniq(q.options).length !== q.options.length)) continue;
    seen.add(q.key + q.answer + q.prompt); qs.push(q);
    if (q.word) { usedWords.add(q.word.k); usedWords.add(q.word.e); }
  }
  return qs;
}

// ---------- kanji questions ----------
const km = c => tr(c.mean, "km", c.id);
const kw = (c, w) => w[2] ? tr(w[2], "kw", c.id + "." + (c.words || []).indexOf(w)) : w[2];
const kRead = c => [...(c.kun || []), ...(c.on || [])].join("・");
function kanjiQ(c, pool) {
  const others = pool.filter(x => x !== c);
  const types = ["meaning", "meaning2k"];
  if (kRead(c)) types.push("reading");
  const words = (c.words || []).filter(w => w[0] && w[1]);
  if (words.length) types.push("word", "word", "wordMeaning");
  const t = pick(types), key = "k:" + c.id + t;
  const d3 = (arr) => shuffle(uniq(arr.filter(Boolean))).slice(0, 3);
  if (t === "meaning") { const r = km(c); return { kind: T("Kanji · meaning"), prompt: c.k, huge: true, sub: T("What does this kanji mean?"), answer: r, options: shuffle([r, ...d3(others.map(x => km(x) !== r ? km(x) : null))]), key }; }
  if (t === "meaning2k") return { kind: T("Kanji · which kanji?"), prompt: km(c), sub: kRead(c) ? T("Reading: {0}", kRead(c)) : "", answer: c.k, options: shuffle([c.k, ...d3(others.map(x => x.k))]), key, bigopts: true };
  if (t === "reading") {
    // one reading per option, same script as the right one (kun = hiragana, on = katakana)
    const mine = [...(c.kun || []), ...(c.on || [])];
    const r = pick(mine), isOn = (c.on || []).includes(r);
    const cand = others.flatMap(x => isOn ? x.on || [] : x.kun || []).filter(x => !mine.includes(x));
    return { kind: T("Kanji · reading"), prompt: c.k, huge: true, sub: T("Which of these is a reading of this kanji?"), answer: r, options: shuffle([r, ...d3(cand)]), key };
  }
  const w0 = pick(words), w = [w0[0], w0[1], kw(c, w0)];
  const allWords = others.flatMap(x => (x.words || []).map(y => [y[0], y[1], kw(x, y)])).filter(x => x[0] && x[1]);
  if (t === "wordMeaning" && w[2]) return { kind: T("Kanji word · meaning"), prompt: furi(w[0], w[1]), html: true, sub: T("What does this word mean?"), answer: w[2], options: shuffle([w[2], ...d3(allWords.map(x => x[2] !== w[2] && !sameMeaning({ e: x[2], k: x[1] }, { e: w[2], k: w[1] }) ? x[2] : null))]), key: key + w[0] };
  // reading of a word: near-miss readings (voicing, small っ, long vowels) so you have to really know it
  const valid = new Set((c.words || []).filter(x => x[0] === w[0]).map(x => x[1]));
  const near = shuffle(uniq(kanaMutants(w[1]))).filter(x => !valid.has(x));
  const sameLen = shuffle(allWords.filter(x => x[1] && Math.abs(x[1].length - w[1].length) <= 1 && !valid.has(x[1])).map(x => x[1]));
  const opts = uniq([...near.slice(0, 3), ...sameLen]).filter(x => x !== w[1]).slice(0, 3);
  return { kind: T("Kanji word · reading"), prompt: w[0], sub: w[2] ? T("Meaning: {0}", w[2]) : T("How is this word read?"), answer: w[1], options: shuffle([w[1], ...opts]), key: key + w[0] };
}
// small changes learners get wrong in readings
const DAK = { か: "が", き: "ぎ", く: "ぐ", け: "げ", こ: "ご", さ: "ざ", し: "じ", す: "ず", せ: "ぜ", そ: "ぞ", た: "だ", ち: "ぢ", つ: "づ", て: "で", と: "ど", は: "ば", ひ: "び", ふ: "ぶ", へ: "べ", ほ: "ぼ" };
const UNDAK = Object.fromEntries(Object.entries(DAK).map(([a, b]) => [b, a]));
function kanaMutants(s) {
  const out = [], ch = [...s];
  ch.forEach((c, i) => {
    const rep = x => out.push(ch.slice(0, i).join("") + x + ch.slice(i + 1).join(""));
    if (DAK[c] && c !== "ち" && c !== "つ") rep(DAK[c]);
    if (UNDAK[c] && c !== "ぢ" && c !== "づ") rep(UNDAK[c]);
    if (c === "っ") rep(""), rep("つ");
    if (c === "う" && i > 0 && /[おこそとのほもよろょごぞどぼぽ]/.test(ch[i - 1])) rep("");
    if (c === "ゅ") rep("ょ"); if (c === "ょ") rep("ゅ");
    if (/[ゅょ]/.test(c) && ch[i + 1] !== "う") rep(c + "う");
    if (i > 0 && i < ch.length - 1 && /[かきくけこさしすせそたちつてとぱぴぷぺぽ]/.test(c) && /[いきくちつ]/.test(ch[i - 1]) && ch[i - 1] !== "っ") out.push(ch.slice(0, i - 1).join("") + "っ" + ch.slice(i).join(""));
  });
  return out.filter(x => x && x !== s && !/^[っゃゅょ]/.test(x));
}
function buildKanjiQuiz(cards, n, opt) {
  const pool = cards.length >= 6 ? cards : KANJI.cards.slice(0, Math.max(12, cards.length));
  const qs = [], seen = new Set(); let guard = 0, used = new Set(), last = null;
  while (qs.length < n && guard++ < n * 30) {
    // every kanji once before any kanji comes back (and never twice in a row)
    if (cards.every(x => used.has(x.id))) used = new Set();
    const left = cards.filter(x => !used.has(x.id) && (cards.length < 2 || x.id !== last));
    let c;
    if (opt.focus && Math.random() < 0.5) { const m = left.filter(x => Object.keys(store.miss).some(k => k.startsWith("k:" + x.id))); c = m.length ? pick(m) : null; }
    c = c || pick(left.length ? left : cards);
    let q = opt.write && Math.random() < 0.25 ? { kind: T("Kanji · write it"), type: "write", card: c, prompt: km(c), sub: (kRead(c) ? T("Reading: {0}", kRead(c)) + " · " : "") + T("Write the kanji."), answer: c.k, key: "w:" + c.id } : kanjiQ(c, pool);
    if (!q || seen.has(q.key + q.prompt) || (q.options && (q.options.length < 3 || uniq(q.options).length !== q.options.length))) continue;
    seen.add(q.key + q.prompt); qs.push(q); used.add(c.id); last = c.id;
  }
  return qs;
}

// ---------- sounds (made in code, no audio files) ----------
let actx = null;
function tone(freq, start, dur, type, vol, slideTo) {
  const t0 = actx.currentTime + start;
  const o = actx.createOscillator(), g = actx.createGain();
  o.type = type || "sine"; o.frequency.setValueAtTime(freq, t0);
  if (slideTo) o.frequency.exponentialRampToValueAtTime(slideTo, t0 + dur);
  g.gain.setValueAtTime(0.0001, t0);
  g.gain.exponentialRampToValueAtTime(vol || 0.18, t0 + 0.015);
  g.gain.exponentialRampToValueAtTime(0.0001, t0 + dur);
  o.connect(g).connect(actx.destination); o.start(t0); o.stop(t0 + dur + 0.02);
}
function sfx(kind) {
  if (store.sound === false) return;
  try {
    actx = actx || new (window.AudioContext || window.webkitAudioContext)();
    if (actx.state === "suspended") actx.resume();
    if (kind === "tap") tone(520, 0, 0.06, "triangle", 0.08);
    if (kind === "ok") { tone(784, 0, 0.12, "sine", 0.2); tone(1175, 0.09, 0.22, "sine", 0.18); tone(1568, 0.09, 0.18, "triangle", 0.05); }
    if (kind === "bad") { tone(220, 0, 0.16, "square", 0.06, 180); tone(160, 0.12, 0.22, "square", 0.06, 120); }
    if (kind === "streak") { [880, 1109, 1319, 1760].forEach((f, i) => tone(f, i * 0.06, 0.14, "sine", 0.14)); }
    if (kind === "done") { [523, 659, 784, 1047].forEach((f, i) => tone(f, i * 0.12, 0.3, "triangle", 0.16)); tone(1047, 0.5, 0.6, "sine", 0.14); tone(1319, 0.5, 0.6, "sine", 0.1); }
  } catch (e) {}
  if (kind === "bad" && navigator.vibrate) try { navigator.vibrate(80); } catch (e) {}
}
const PRAISE = ["Nice!", "Great job!", "Excellent!", "Correct!", "You got it!", "Amazing!", "Well done!"];
const praise = () => T(pick(PRAISE));
const SPK = on => `<svg width="22" height="22" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><path d="M4 9h4l5-4v14l-5-4H4z" fill="currentColor"/>${on ? '<path d="M16 9a4 4 0 0 1 0 6M18.5 6.5a8 8 0 0 1 0 11"/>' : '<path d="M17 9l5 6M22 9l-5 6"/>'}</svg>`;
const reduced = () => window.matchMedia && matchMedia("(prefers-reduced-motion: reduce)").matches;

// ---------- quiz runner ----------
let quiz = null;
function startQuiz(qs, title, onAgain, bestKey) {
  quiz = { qs, i: 0, score: 0, wrong: [], title, onAgain, bestKey, answered: false, streak: 0, best: 0 };
  renderQuiz();
}
const optHtml = (q, o) => q.oh && q.oh[o] ? q.oh[o] : esc(o);
function renderQuiz() {
  const q = quiz.qs[quiz.i];
  const pctBefore = quiz.i / quiz.qs.length * 100;
  const head = `<div class="qtop"><button class="xbtn" id="quit" aria-label="End quiz">✕</button><div class="bar qbar"><i id="qbar" style="width:${pctBefore}%"></i></div>
    <button class="xbtn" id="snd" aria-label="Sound on or off">${SPK(store.sound !== false)}</button></div>
    <div class="qmeta"><span>${esc(quiz.title)}</span><span>${quiz.i + 1} / ${quiz.qs.length}</span></div>`;
  let body = `<div class="qkind">${esc(q.kind)}${q.note ? ' <span class="tag">' + esc(q.note) + "</span>" : ""}</div>
   <div class="qprompt${q.huge ? " huge" : ""}">${q.html ? q.prompt : esc(q.prompt)}</div>${q.sub ? `<div class="qsub">${esc(q.sub)}</div>` : ""}`;
  if (q.type === "listen") body += `<div class="listenrow"><button class="playbig" id="play" aria-label="Play the recording">${SPK(true)}</button><button class="btn ghost" id="slow">🐢 ${T("Slower")}</button></div>
     <div class="credit small muted">${credit(q.item)}</div><div id="aerr" class="small" style="color:var(--badtext)"></div>`;
  if (q.type === "order") {
    quiz.built = [];
    quiz.bank = shuffle(q.parts.map((p, i) => ({ p, i })));
    body += `<div class="chips" id="built"></div><div class="chips bank" id="bank"></div><div class="row"><button class="btn ghost" id="undo">${T("Undo")}</button><button class="btn" id="check">${T("Check")}</button></div>`;
  } else if (q.type === "write") {
    body += `<div class="spad" id="swq"></div><p class="muted small" id="wq" style="text-align:center">${T("Write it stroke by stroke. Two misses on a stroke shows a hint.")}</p>
     <div class="row" style="justify-content:center"><button class="btn ghost" id="giveup">${T("Show me")}</button></div>`;
  } else {
    body += `<div class="opts">${q.options.map((o, i) => `<button class="opt" data-i="${i}" style="${q.bigopts ? "font-family:'Klee One',serif;font-size:30px;text-align:center" : ""}">${optHtml(q, o)}</button>`).join("")}</div>`;
  }
  view(`<main class="quizmain"><div class="wrap">${head}<div class="qcard enter" id="qcard">${body}</div></div></main><div id="sheet" class="sheet"></div><div id="pop" class="pop"></div>`, quiz.title, true);
  document.body.classList.add("inquiz");
  quiz.answered = false;
  $("#quit").onclick = () => finishQuiz();
  $("#snd").onclick = () => { store.sound = store.sound === false; save(); $("#snd").innerHTML = SPK(store.sound !== false); sfx("tap"); };
  if (q.type === "listen") {
    const go = async slow => { const ok = await playClip(q.audio, slow); $("#aerr") && ($("#aerr").textContent = ok ? "" : T("Couldn't play the recording – listening needs an internet connection the first time.")); };
    $("#play").onclick = () => go(false); $("#slow").onclick = () => go(true);
    go(false);
  }
  if (q.type === "order") {
    const draw = () => {
      $("#built").innerHTML = quiz.built.map((b, i) => `<button class="chip in" data-i="${i}">${ruby(b.p)}</button>`).join("");
      $("#bank").innerHTML = quiz.bank.map((b, i) => `<button class="chip" data-i="${i}">${ruby(b.p)}</button>`).join("");
      $("#bank").querySelectorAll("button").forEach(btn => btn.onclick = () => { if (quiz.answered) return; sfx("tap"); quiz.built.push(quiz.bank.splice(+btn.dataset.i, 1)[0]); draw(); });
      $("#built").querySelectorAll("button").forEach(btn => btn.onclick = () => { if (quiz.answered) return; sfx("tap"); quiz.bank.push(quiz.built.splice(+btn.dataset.i, 1)[0]); draw(); });
    };
    draw();
    $("#undo").onclick = () => { if (!quiz.answered && quiz.built.length) { quiz.bank.push(quiz.built.pop()); draw(); } };
    $("#check").onclick = () => { if (quiz.answered || !quiz.built.length) return; const got = quiz.built.map(b => plain(b.p)).join(" "); answer(got === q.answer, q); };
  } else if (q.type === "write") {
    // graded automatically: every stroke is checked; more than 2 misses counts as wrong
    const wb = strokeBoard($("#swq"), q.card.k, { ghost: false });
    if (wb) {
      wb.practice(miss => { $("#giveup").disabled = true; q.explain = miss ? T("{0} stroke(s) needed another try.", miss) : T("Every stroke right!"); answer(miss <= 2, q); },
        (ok, i) => { $("#wq").textContent = ok ? T("Stroke {0} of {1}", i, wb.count) + " ✓" : T("Not that stroke – try again."); });
      $("#giveup").onclick = () => { if (quiz.answered) return; $("#giveup").disabled = true; wb.animate(); q.explain = T("Watch the stroke order, then try it on the kanji's card."); answer(false, q); };
    }
  } else {
    document.querySelectorAll(".opt").forEach(b => b.onclick = () => {
      if (quiz.answered) return;
      const ok = q.options[+b.dataset.i] === q.answer;
      document.querySelectorAll(".opt").forEach(x => { x.disabled = true; if (q.options[+x.dataset.i] === q.answer) x.classList.add("ok"); });
      if (!ok) b.classList.add("bad");
      answer(ok, q);
    });
  }
}
function answer(ok, q) {
  quiz.answered = true;
  if (ok) { quiz.score++; quiz.streak++; quiz.best = Math.max(quiz.best, quiz.streak); } else { quiz.wrong.push(q); quiz.streak = 0; }
  markMiss(q.key, ok); save();
  const bar = $("#qbar"); if (bar) bar.style.width = ((quiz.i + 1) / quiz.qs.length * 100) + "%";
  const last = quiz.i + 1 >= quiz.qs.length;
  const right = q.type === "order" ? q.parts.map(ruby).join(" ") : q.type === "write" ? esc(q.answer) : optHtml(q, q.answer);
  $("#sheet").className = "sheet show " + (ok ? "ok" : "bad");
  $("#sheet").innerHTML = `<div class="wrap"><div class="sheetmsg"><span class="badge">${ok ? "✓" : "✕"}</span><div><b>${ok ? praise() : T("Correct answer:")}</b>
     ${ok ? "" : `<div class="sheetans">${right}</div>`}${q.explain ? `<div class="sheetexp">${esc(q.explain)}</div>` : ""}${q.explainHtml ? `<div class="sheetexp">${q.explainHtml}</div>` : ""}</div></div>
     <button class="btn ${ok ? "" : "red"} wide" id="next">${last ? T("See results") : T("Continue")}</button></div>`;
  $("#next").onclick = () => { quiz.i++; quiz.i >= quiz.qs.length ? finishQuiz() : renderQuiz(); };
  $("#next").focus({ preventScroll: true });
  if (ok) {
    sfx("ok");
    if (quiz.streak >= 3 && (quiz.streak === 3 || quiz.streak % 5 === 0)) {
      setTimeout(() => sfx("streak"), 250);
      const p = $("#pop"); p.textContent = T("{0} in a row!", quiz.streak); p.className = "pop show";
    }
  } else {
    sfx("bad");
    const c = $("#qcard"); if (c) { c.classList.remove("shake"); void c.offsetWidth; c.classList.add("shake"); }
  }
}
function confetti() {
  if (reduced()) return;
  const cv = document.createElement("canvas"); cv.className = "confetti"; document.body.appendChild(cv);
  const W = cv.width = innerWidth, H = cv.height = innerHeight, g = cv.getContext("2d");
  const cols = ["#58cc02", "#1cb0f6", "#ffc800", "#ff4b4b", "#ce82ff", "#ff9600"];
  const ps = Array.from({ length: 140 }, () => ({ x: W / 2 + (Math.random() - .5) * 80, y: H * 0.35, vx: (Math.random() - .5) * 14, vy: -Math.random() * 14 - 4,
    r: Math.random() * 6 + 4, a: Math.random() * 6, va: (Math.random() - .5) * .4, c: pick(cols) }));
  let t = 0;
  (function step() {
    g.clearRect(0, 0, W, H);
    ps.forEach(p => { p.vy += .35; p.vx *= .99; p.x += p.vx; p.y += p.vy; p.a += p.va;
      g.save(); g.translate(p.x, p.y); g.rotate(p.a); g.fillStyle = p.c; g.fillRect(-p.r / 2, -p.r / 4, p.r, p.r / 2); g.restore(); });
    if (++t < 160) requestAnimationFrame(step); else cv.remove();
  })();
}
function finishQuiz() {
  document.body.classList.remove("inquiz");
  const done = quiz.i + (quiz.answered ? 1 : 0), total = Math.max(1, Math.min(done, quiz.qs.length));
  const pct = Math.round(quiz.score / total * 100);
  if (quiz.bestKey && done) { const [bag, k] = quiz.bestKey; store[bag][k] = Math.max(store[bag][k] || 0, pct); save(); }
  const wrong = quiz.wrong.map(q => `<div class="card"><div class="small muted">${esc(q.kind)}</div><div>${q.type === "listen" ? q.explainHtml : q.html ? q.prompt : esc(q.prompt)}</div><div>→ <b>${q.type === "order" ? q.parts.map(ruby).join(" ") : optHtml(q, q.answer)}</b></div></div>`).join("");
  const title = T(pct === 100 ? "Perfect!" : pct >= 80 ? "Great work!" : pct >= 50 ? "Good effort!" : "Keep practising!");
  view(`<main><div class="wrap"><div class="card result pop-in"><div class="restitle">${title}</div><div class="muted">${esc(quiz.title)}</div>
   <div class="stats"><div class="stat g"><span>${T("Score")}</span><b id="cnt">0</b><small>${T("of {0}", total)}</small></div><div class="stat b"><span>${T("Accuracy")}</span><b>${pct}%</b></div><div class="stat y"><span>${T("Best streak")}</span><b>${quiz.best}</b></div></div>
   <div class="row" style="justify-content:center;margin-top:16px"><button class="btn" id="again">${T("New quiz (new questions)")}</button><button class="btn ghost" id="done">${T("Done")}</button></div></div>
   ${wrong ? "<h3 style='margin:18px 0 10px'>" + T("To review") + "</h3><div class='misslist'>" + wrong + "</div>" : ""}</div></main>`, "Results", true);
  if (done) { sfx("done"); if (pct >= 50) confetti(); }
  let n = 0; const target = quiz.score, el = $("#cnt");
  const tick = () => { el.textContent = n; if (n < target) { n++; setTimeout(tick, reduced() ? 0 : Math.max(25, 500 / (target || 1))); } };
  tick();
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
const bestTxt = v => v != null ? T("Best {0}%", v) : T("Not tried yet");

function learnHome() {
  const cards = LESSONS.map(l => { const g = gramOf(l), n = vocabOf(l).length, b = store.best["l" + l];
    return `<button class="les" data-l="${l}"><span class="n">${l}</span><span class="t">${esc(g ? tr(g.t, "gt", l) : "")}</span><span class="s">${T("{0} words", n)} · ${bestTxt(b)}</span><span class="bar"><i style="width:${b || 0}%"></i></span></button>`; }).join("");
  view(header(T("Learn") + " <small>みんなの日本語 I</small>", T("Study one lesson’s words and grammar, then quiz yourself as often as you like.")) + langSwitch(), true) ;
  $("#app").innerHTML += `<main><div class="wrap"><div class="grid">${cards}</div>
   <label class="chk" style="margin-top:16px"><input type="checkbox" id="furi" ${store.furi ? "checked" : ""}> ${T("Show furigana over kanji")}</label></div></main>`;
  document.querySelectorAll(".les").forEach(b => b.onclick = () => location.hash = "lesson-" + b.dataset.l);
  bindLang(learnHome);
  $("#furi").onchange = e => { store.furi = e.target.checked; document.body.classList.toggle("nofuri", !store.furi); save(); };
}
let lessonTab = "vocab";
function lessonView(l) {
  const g = gramOf(l) || { t: "", pts: [], q: [] }, vs = vocabOf(l);
  let body = "";
  if (lessonTab === "vocab") {
    body = `<div class="row" style="justify-content:space-between;margin-bottom:6px"><label class="chk"><input type="checkbox" id="hide"> ${T("Hide meanings (tap to reveal)")}</label><button class="btn ghost" id="flash">${T("Flashcards")}</button></div>
     <div>${vs.map(v => `<div class="vrow"><span class="k">${vfuri(v)}</span><span class="e">${esc(ve(v))}</span></div>`).join("") || "<p class='muted'>" + T("No words found.") + "</p>"}</div>`;
  } else if (lessonTab === "grammar") {
    body = g.pts.map((p, i) => `<div class="card"><h3>${ruby(p.p)}</h3><div>${ruby(tr(p.e, "gp", l + "." + i))}</div>${p.x.map((x, j) => `<div class="ex"><div class="jp">${ruby(x[0])}</div><div class="muted small">${esc(tr(x[1], "gx", l + "." + i + "." + j))}</div></div>`).join("")}</div>`).join("");
  } else if (lessonTab === "listen") {
    const n = LISTEN.filter(x => x.L <= l).length, nNew = LISTEN.filter(x => x.L === l).length;
    body = `<div class="card"><h3>${T("Listening")}</h3><p class="muted">${T("Real recordings by native speakers. You hear a sentence, then pick what you heard or what it means. Every sentence only uses words up to this lesson (or very nearly).")}</p>
      <p class="note">${T("{0} recordings available up to lesson {1}", n, l)}${nNew ? " · " + T("{0} new in this lesson", nNew) : ""}.</p>
      ${n >= 4 ? `<button class="btn wide" id="lgo">${T("Start listening (10)")}</button><p class="note">${bestTxt(store.best["h" + l])}</p>` : `<p class="muted">${T("Not enough recordings this early yet: try from lesson 2.")}</p>`}
      <p class="small muted" style="margin-top:10px">${T("Recordings from Tatoeba contributors (yomi, huizi99, Mizu, fal), used under their Creative Commons licences. Needs internet the first time; each clip is then kept for offline use.")} <a href="https://tatoeba.org" target="_blank" rel="noopener">tatoeba.org</a></p></div>`;
  } else {
    body = `<div class="card"><h3>${T("Lesson {0} quiz", l)}</h3><p class="muted">${T("Every quiz is freshly generated: word translations both ways (each word once per quiz), grammar fill-ins, sentence ordering, verb and adjective forms, numbers. Repeat as often as you like.")}</p>
      <label class="field"><span>${T("Questions")}</span><select id="qn"><option>10</option><option selected>15</option><option>20</option><option>30</option></select></label>
      <label class="chk"><input type="checkbox" id="qv" checked> ${T("Vocabulary")}</label><label class="chk"><input type="checkbox" id="qg" checked> ${T("Grammar")}</label>
      <label class="chk"><input type="checkbox" id="qf"> ${T("Focus on my mistakes")}</label>
      <button class="btn wide" id="go" style="margin-top:10px">${T("Start quiz")}</button><p class="note">${bestTxt(store.best["l" + l])}</p></div>`;
    const drills = FORMS.filter(f => f.l === l);
    const nv = VOCAB.filter(v => v.l <= l).map(verbInfo).filter(Boolean).map(x => x.kana);
    if (drills.length) body += drills.map(f => `<div class="card drillcard"><h3>${esc(T("{0} practice", T(f.name)))}</h3>
      <p class="muted">${T("Every verb from lessons 4–{0} ({1} verbs), one after another, with the rule shown after each answer. Endless: start a new round whenever you like.", l, uniq(nv).length)}</p>
      <button class="btn wide" data-drill="${f.f}">${esc(T("Practise the {0}", T(f.name)))}</button><p class="note">${bestTxt(store.best["d" + l + f.f])}</p></div>`).join("");
  }
  view(header(T("Lesson {0}", l), esc(tr(g.t, "gt", l)) + " · " + T("{0} words", vs.length), T("All lessons")) + `<main><div class="wrap"><div class="seg">
    <button data-t="vocab" class="${lessonTab === "vocab" ? "on" : ""}">${T("Words")}</button><button data-t="grammar" class="${lessonTab === "grammar" ? "on" : ""}">${T("Grammar")}</button><button data-t="listen" class="${lessonTab === "listen" ? "on" : ""}">${T("Listen")}</button><button data-t="quiz" class="${lessonTab === "quiz" ? "on" : ""}">${T("Quiz")}</button></div>${body}</div></main>`);
  $("#back").onclick = () => location.hash = "learn";
  document.querySelectorAll(".seg button").forEach(b => b.onclick = () => { lessonTab = b.dataset.t; lessonView(l); });
  if (lessonTab === "vocab") {
    $("#hide").onchange = e => document.body.classList.toggle("hideen", e.target.checked);
    document.body.classList.remove("hideen");
    document.querySelectorAll(".vrow .e").forEach(e => e.onclick = () => e.classList.toggle("show"));
    $("#flash").onclick = () => flashcards(vs, T("Lesson {0}", l), () => lessonView(l));
  }
  if (lessonTab === "listen" && $("#lgo")) {
    const run = () => startQuiz(buildListenQuiz(l, 10), T("Lesson {0} listening", l), run, ["best", "h" + l]);
    $("#lgo").onclick = run;
  }
  if (lessonTab === "quiz") {
    const go = () => { const opt = { vocab: $("#qv") ? $("#qv").checked : quiz.opt.vocab, grammar: $("#qg") ? $("#qg").checked : quiz.opt.grammar, focus: $("#qf") ? $("#qf").checked : quiz.opt.focus };
      if (!opt.vocab && !opt.grammar) opt.vocab = true;
      const n = $("#qn") ? +$("#qn").value : quiz.qs.length;
      const run = () => { startQuiz(buildQuiz([l], n, opt), T("Lesson {0} quiz", l), run, ["best", "l" + l]); quiz.opt = opt; };
      run(); };
    $("#go").onclick = go;
    document.querySelectorAll("[data-drill]").forEach(b => b.onclick = () => {
      const f = b.dataset.drill, F = FORMS.find(x => x.f === f);
      const run = () => startQuiz(drillQuiz(l, f, 20), T("{0} practice", T(F.name)), run, ["best", "d" + l + f]);
      run();
    });
  }
}
// ---------- answer checking for typed flashcards ----------
const ROMA = ("a あ i い u う e え o お ka か ki き ku く ke け ko こ sa さ shi し si し su す se せ so そ ta た chi ち ti ち tsu つ tu つ te て to と na な ni に nu ぬ ne ね no の ha は hi ひ fu ふ hu ふ he へ ho ほ " +
  "ma ま mi み mu む me め mo も ya や yu ゆ yo よ ra ら ri り ru る re れ ro ろ wa わ wo を ga が gi ぎ gu ぐ ge げ go ご za ざ ji じ zi じ zu ず ze ぜ zo ぞ da だ di ぢ du づ de で do ど " +
  "ba ば bi び bu ぶ be べ bo ぼ pa ぱ pi ぴ pu ぷ pe ぺ po ぽ kya きゃ kyu きゅ kyo きょ sha しゃ shu しゅ sho しょ sya しゃ syu しゅ syo しょ cha ちゃ chu ちゅ cho ちょ tya ちゃ tyu ちゅ tyo ちょ " +
  "nya にゃ nyu にゅ nyo にょ hya ひゃ hyu ひゅ hyo ひょ mya みゃ myu みゅ myo みょ rya りゃ ryu りゅ ryo りょ gya ぎゃ gyu ぎゅ gyo ぎょ ja じゃ ju じゅ jo じょ jya じゃ jyu じゅ jyo じょ " +
  "bya びゃ byu びゅ byo びょ pya ぴゃ pyu ぴゅ pyo ぴょ fa ふぁ fi ふぃ fe ふぇ fo ふぉ she しぇ je じぇ che ちぇ wi うぃ we うぇ di でぃ").split(" ");
const R2K = {}; for (let i = 0; i < ROMA.length; i += 2) if (!R2K[ROMA[i]]) R2K[ROMA[i]] = ROMA[i + 1];
function romaji2kana(s) {
  s = s.toLowerCase(); let out = "", i = 0;
  while (i < s.length) {
    const c = s[i], n = s[i + 1];
    if (c === "n" && (n === "n" || n === "'")) { out += "ん"; i += 2; continue; }
    if (c === "n" && (!n || !/[aiueoy]/.test(n))) { out += "ん"; i++; continue; }
    if (c === n && /[bcdfghjkmpqrstvwxyz]/.test(c)) { out += "っ"; i++; continue; }
    if (c === "-") { out += "ー"; i++; continue; }
    let hit = false;
    for (const L of [3, 2, 1]) { const k = R2K[s.substr(i, L)]; if (k) { out += k; i += L; hit = true; break; } }
    if (!hit) { out += c; i++; }
  }
  return out;
}
const VOWEL = {}; for (let i = 0; i < ROMA.length; i += 2) { const k = ROMA[i + 1]; VOWEL[k.slice(-1)] = VOWEL[k.slice(-1)] || { a: "あ", i: "い", u: "う", e: "え", o: "お" }[ROMA[i].slice(-1)]; }
const kata2hira = s => s.replace(/[ァ-ヶ]/g, c => String.fromCharCode(c.charCodeAt(0) - 0x60));
// compare kana: hiragana = katakana, long mark ー = the vowel it stretches, no spaces/punctuation
function normJP(s) {
  s = kata2hira(String(s).replace(/\s|[～〜~。、，,.？?！!・「」…]/g, ""));
  return s.replace(/ー/g, (m, i) => VOWEL[s[i - 1]] || "");
}
function jpForms(v) {
  const out = new Set();
  [v.k, v.j].filter(Boolean).forEach((str, si) => [str, ...str.split(si ? /[／、]/ : "／")].forEach(part => {
    const base = part.replace(/（[^）]*）/g, "");
    [base.replace(/［[^］]*］/g, ""), base.replace(/[［］]/g, "")].forEach(x => out.add(normJP(x)));
    (part.match(/（([^）]*)）/g) || []).forEach(p => out.add(normJP(p.slice(1, -1))));
  }));
  out.delete(""); return out;
}
const enNorm = s => String(s).toLowerCase().replace(/\([^)]*\)|\[[^\]]*\]/g, " ").replace(/[^\p{L}\p{N}' ]/gu, " ").replace(/^\s*(to|a|an|the)\s+/, "").replace(/\s+/g, " ").trim();
function lev(a, b) {
  const d = Array.from({ length: a.length + 1 }, (_, i) => [i]);
  for (let j = 1; j <= b.length; j++) d[0][j] = j;
  for (let i = 1; i <= a.length; i++) for (let j = 1; j <= b.length; j++) d[i][j] = Math.min(d[i - 1][j] + 1, d[i][j - 1] + 1, d[i - 1][j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1));
  return d[a.length][b.length];
}
function checkEN(input, e) {
  const x = enNorm(input); if (!x) return false;
  const opts = uniq([enNorm(e), ...e.split(/[,;\/]/).map(enNorm)]).filter(Boolean);
  return opts.some(o => o === x || (o.length >= 5 && lev(o, x) <= (o.length >= 10 ? 2 : 1)));
}
function checkJP(input, forms) {
  const raw = String(input).trim(); if (!raw) return { ok: false };
  const x = normJP(/[a-z]/i.test(raw) ? romaji2kana(raw.replace(/\s+/g, "")) : raw);
  if (forms.has(x)) return { ok: true };
  const loose = s => s.replace(/っ/g, "").replace(/([おこそとのほもよろごぞどぼぽょ])う/g, "$1").replace(/(.)\1/g, "$1");
  const close = [...forms].some(f => loose(f) === loose(x));
  return { ok: false, close };
}

// ---------- flashcards: random direction, flip or type, then go over the misses ----------
function flashcards(list, title, back, kanjiMode) {
  if (!list.length) return;
  const mk = l => shuffle(l).map(v => ({ v, dir: Math.random() < 0.5 ? "jp" : "en" }));
  let deck = mk(list), i = 0, flipped = false, res = [], checked = null, given = "";
  const mode = () => store.fcMode === "type" ? "type" : "flip";
  const restart = l => { deck = mk(l); i = 0; flipped = false; res = []; checked = null; given = ""; draw(); };
  const big = s => `<span style="font-family:'Klee One',serif;font-size:72px;line-height:1.2">${esc(s)}</span>`;
  const faces = c => {
    const v = c.v;
    if (kanjiMode) return c.dir === "jp"
      ? { front: big(v.j), back: `<div style="font-size:22px">${esc(v.k)}</div><div>${esc(v.e)}</div>`, ask: T("Type the meaning (or a reading)"), plainAns: v.e + "  ·  " + v.k }
      : { front: esc(v.e), back: big(v.j) + `<div class="muted">${esc(v.k)}</div>`, ask: T("Type the kanji (or its reading)"), plainAns: v.j + "  ·  " + v.k };
    return c.dir === "jp"
      ? { front: esc(v.k), back: esc(ve(v)), ask: T("Type the meaning"), plainAns: ve(v) }
      : { front: esc(ve(v)), back: esc(v.k), ask: T("Type it in Japanese (kana or romaji)"), plainAns: v.k };
  };
  const judge = (c, txt) => {
    const v = c.v;
    if (kanjiMode) {
      const rd = new Set(String(v.k).split("・").map(r => normJP(r.replace(/[().]/g, ""))).filter(Boolean));
      const ok = checkJP(txt, rd).ok || (c.dir === "jp" ? checkEN(txt, v.e) : txt.includes(v.j));
      return { ok };
    }
    // the same word can appear in two lessons with different glosses (おしえます: teach / tell): accept any of them
    const twins = VOCAB.filter(x => x === v || (c.dir === "jp" ? bare(x.k) === bare(v.k) : enNorm(ve(x)) === enNorm(ve(v))));
    if (c.dir === "jp") return { ok: twins.some(x => checkEN(txt, ve(x))) };
    const forms = new Set(); twins.forEach(x => jpForms(x).forEach(f => forms.add(f)));
    return checkJP(txt, forms);
  };
  const record = ok => { const c = deck[i]; res.push({ c, ok, given }); if (!kanjiMode) markMiss("v:" + c.v.k + "|" + c.v.e, ok); save(); };
  const next = () => { i++; flipped = false; checked = null; given = ""; i >= deck.length ? summary() : draw(); };
  function draw() {
    const c = deck[i], f = faces(c), m = mode();
    const head = `<div class="qtop"><button class="xbtn" id="exit" aria-label="Close">✕</button><div class="bar qbar"><i style="width:${i / deck.length * 100}%"></i></div><span class="muted small">${i + 1}/${deck.length}</span></div>
      <div class="seg" style="position:static;margin:8px 0 12px"><button data-m="flip" class="${m === "flip" ? "on" : ""}">${T("Flip cards")}</button><button data-m="type" class="${m === "type" ? "on" : ""}">${T("Type answers")}</button></div>`;
    const showBack = m === "flip" ? flipped : !!checked;
    let below = "";
    if (m === "flip") below = flipped ? `<div class="row" style="margin-top:12px"><button class="btn red" id="no" style="flex:1">✕ ${T("Didn’t know")}</button><button class="btn" id="yes" style="flex:1">✓ ${T("Knew it")}</button></div>`
      : `<p class="muted small" style="text-align:center;margin-top:10px">${T("Think of the answer, then tap the card.")}</p>`;
    else if (!checked) below = `<form id="tf" style="margin-top:12px" autocomplete="off"><input class="ans" id="ti" lang="${c.dir === "jp" && !kanjiMode ? (store.lang === "az" ? "az" : "en") : "ja"}" placeholder="${esc(f.ask)}" autocapitalize="off" autocorrect="off" spellcheck="false" enterkeyhint="done">
        <div class="row" style="margin-top:10px"><button type="button" class="btn ghost" id="idk" style="flex:1">${T("I don’t know")}</button><button class="btn" style="flex:1">${T("Check")}</button></div></form>`;
    else below = `<div class="fb ${checked.ok ? "ok" : "bad"}"><b>${checked.ok ? praise() : checked.close ? T("Almost! Check long vowels and small っ.") : T("Not quite.")}</b>
        ${given ? `<div class="small">${T("You wrote:")} ${esc(given)}</div>` : ""}${checked.ok ? "" : `<div>${T("Answer:")} <b>${esc(f.plainAns)}</b></div>`}</div>
        <div class="row" style="margin-top:10px">${checked.ok ? "" : `<button class="btn ghost" id="mine" style="flex:1">${T("I was right")}</button>`}<button class="btn" id="nx" style="flex:1">${i + 1 >= deck.length ? T("See results") : T("Next")}</button></div>`;
    view(`<main class="quizmain"><div class="wrap">${head}
      <button class="qcard flip${showBack ? " back" : ""}" id="fc" style="width:100%;min-height:230px;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:10px;text-align:center">
       <div class="small muted">${T(c.dir === "jp" ? (kanjiMode ? "Kanji → meaning" : "Japanese → meaning") : (kanjiMode ? "Meaning → kanji" : "Meaning → Japanese"))}</div>
       <div style="font-size:32px;font-weight:700;line-height:1.5">${f.front}</div>
       <div style="font-size:20px;min-height:1.6em">${showBack ? f.back : m === "flip" ? '<span class="muted">${T("Tap to flip")}</span>' : ""}</div></button>${below}</div></main>`, title, true);
    document.body.classList.add("inquiz");
    $("#exit").onclick = () => { if (res.length) return summary(); document.body.classList.remove("inquiz"); back(); };
    document.querySelectorAll("[data-m]").forEach(b => b.onclick = () => { store.fcMode = b.dataset.m; save(); restart(list); });
    if (m === "flip") {
      $("#fc").onclick = () => { if (!flipped) sfx("tap"); flipped = true; draw(); };
      if (flipped) { $("#yes").onclick = () => { sfx("ok"); record(true); next(); }; $("#no").onclick = () => { sfx("bad"); record(false); next(); }; }
    } else if (!checked) {
      $("#ti").focus();
      $("#tf").onsubmit = ev => { ev.preventDefault(); given = $("#ti").value.trim(); if (!given) return; checked = judge(c, given); sfx(checked.ok ? "ok" : "bad"); record(checked.ok); draw(); };
      $("#idk").onclick = () => { given = ""; checked = { ok: false }; sfx("bad"); record(false); draw(); };
    } else {
      $("#nx").onclick = next; $("#nx").focus();
      if ($("#mine")) $("#mine").onclick = () => { const r = res[res.length - 1]; r.ok = true; if (!kanjiMode) markMiss("v:" + c.v.k + "|" + c.v.e, true); save(); next(); };
    }
  }
  function summary() {
    document.body.classList.remove("inquiz");
    const miss = res.filter(r => !r.ok), good = res.length - miss.length;
    const pct = res.length ? Math.round(good / res.length * 100) : 0;
    view(`<main><div class="wrap"><div class="card result pop-in"><div class="restitle">${T(pct === 100 ? "Perfect!" : pct >= 80 ? "Great work!" : "Keep going!")}</div><div class="muted">${esc(title)} · ${T("flashcards")}</div>
      <div class="stats"><div class="stat g"><span>${T("Knew")}</span><b>${good}</b><small>${T("of {0}", res.length)}</small></div><div class="stat b"><span>${T("Accuracy")}</span><b>${pct}%</b></div><div class="stat y"><span>${T("To review")}</span><b>${miss.length}</b></div></div>
      <div class="row" style="justify-content:center;margin-top:16px">${miss.length ? `<button class="btn" id="redo">${T("Practise my mistakes ({0})", miss.length)}</button>` : ""}<button class="btn ${miss.length ? "ghost" : ""}" id="all">${T("New round (all cards)")}</button><button class="btn ghost" id="done">${T("Done")}</button></div></div>
      ${miss.length ? `<h3 style="margin:18px 0 10px">${T("Your mistakes")}</h3><div class="misslist">${miss.map(r => { const f = faces(r.c); return `<div class="card"><div style="font-size:20px">${f.front}</div><div>→ <b>${esc(f.plainAns)}</b></div>${r.given ? `<div class="small muted">${T("You wrote:")} ${esc(r.given)}</div>` : ""}</div>`; }).join("")}</div>` : ""}</div></main>`, "Results", true);
    if (res.length) { sfx("done"); if (pct >= 80) confetti(); }
    if ($("#redo")) $("#redo").onclick = () => restart(uniq(miss.map(r => r.c.v)));
    $("#all").onclick = () => restart(list);
    $("#done").onclick = back;
  }
  draw();
}
function reviseView() {
  const r = store.rev || { upto: 5, from: 1, n: 30, vocab: true, grammar: true, focus: true };
  view(header(T("Revise"), T("Mix everything from the lessons you choose into one long quiz.")) + langSwitch() + `<main><div class="wrap"><div class="card">
   <label class="field"><span>${T("From lesson {0} up to lesson {1}", `<b id="fv">${r.from}</b>`, `<b id="uv">${r.upto}</b>`)}</span>
   <span class="note">${T("From")}</span><input type="range" id="from" min="1" max="25" value="${r.from}" aria-label="From lesson"><span class="note">${T("Up to")}</span><input type="range" id="upto" min="1" max="25" value="${r.upto}" aria-label="Up to lesson"></label>
   <label class="field"><span>${T("Questions")}</span><select id="rn">${[20, 30, 50, 80].map(x => `<option ${x === r.n ? "selected" : ""}>${x}</option>`).join("")}</select></label>
   <label class="chk"><input type="checkbox" id="rv" ${r.vocab ? "checked" : ""}> ${T("Vocabulary")}</label>
   <label class="chk"><input type="checkbox" id="rg" ${r.grammar ? "checked" : ""}> ${T("Grammar, forms and numbers")}</label>
   <label class="chk"><input type="checkbox" id="rl" ${r.listen ? "checked" : ""}> ${T("Listening (real recordings)")}</label>
   <label class="chk"><input type="checkbox" id="rf" ${r.focus ? "checked" : ""}> ${T("Bring back questions I got wrong")}</label>
   <button class="btn wide" id="rgo" style="margin-top:10px">${T("Start revision")}</button>
   <p class="note">${T("{0} items marked for review.", Object.keys(store.miss).filter(k => !k.startsWith("k:") && !k.startsWith("w:")).length)} ${store.best.rev != null ? T("Best revision score {0}%.", store.best.rev) : ""}</p></div>
   <div class="card"><h3>${T("Mistake list")}</h3><p class="muted small">${T("Questions you have missed get mixed back in more often until you answer them correctly.")}</p><button class="btn ghost" id="clearmiss">${T("Clear mistake list")}</button></div></div></main>`);
  const sync = () => { let f = +$("#from").value, u = +$("#upto").value; if (f > u) { if (document.activeElement === $("#from")) u = f; else f = u; $("#from").value = f; $("#upto").value = u; } $("#fv").textContent = f; $("#uv").textContent = u; };
  bindLang(reviseView);
  $("#from").oninput = sync; $("#upto").oninput = sync;
  $("#clearmiss").onclick = () => { store.miss = {}; save(); reviseView(); };
  $("#rgo").onclick = () => {
    const o = { from: +$("#from").value, upto: +$("#upto").value, n: +$("#rn").value, vocab: $("#rv").checked, grammar: $("#rg").checked, listen: $("#rl").checked, focus: $("#rf").checked };
    if (!o.vocab && !o.grammar && !o.listen) o.vocab = true;
    store.rev = o; save();
    const ls = LESSONS.filter(l => l >= o.from && l <= o.upto);
    const run = () => startQuiz(buildQuiz(ls, o.n, o), T("Revision · lessons {0}–{1}", o.from, o.upto), run, ["best", "rev"]);
    run();
  };
}
// ---------- listening (native-speaker recordings from Tatoeba) ----------
const LISTEN = window.LISTEN || [];
const clipUrl = a => "https://api.tatoeba.org/v1/audios/" + a + "/file";
const clips = new Map();
let audioNow = null;
// fetch() (not <audio src>) so the service worker can keep each clip for offline use once heard
async function playClip(a, slow) {
  try {
    if (!clips.has(a)) clips.set(a, fetch(clipUrl(a)).then(r => { if (!r.ok) throw new Error(r.status); return r.blob(); }).then(b => URL.createObjectURL(b)));
    const url = await clips.get(a);
    if (audioNow) audioNow.pause();
    audioNow = new Audio(url); audioNow.playbackRate = slow ? 0.7 : 1; if ("preservesPitch" in audioNow) audioNow.preservesPitch = true;
    await audioNow.play(); return true;
  } catch (e) { clips.delete(a); return false; }
}
const bigrams = s => { const o = new Set(); for (let i = 0; i < s.length - 1; i++) o.add(s.slice(i, i + 2)); return o; };
const kanaOnly = s => s.replace(/[。、？！?!「」\s]/g, "");
function similarSentences(it, pool, n) {
  const a = bigrams(kanaOnly(it.k)), al = kanaOnly(it.k).length;
  return pool.filter(x => x !== it && kanaOnly(x.k) !== kanaOnly(it.k) && x.e.toLowerCase() !== it.e.toLowerCase())
    .map(x => { const b = bigrams(kanaOnly(x.k)); let sh = 0; b.forEach(g => a.has(g) && sh++);
      return [x, sh / Math.max(1, Math.min(a.size, b.size)) * 3 - Math.abs(kanaOnly(x.k).length - al) / 6 + Math.random()]; })
    .sort((p, q) => q[1] - p[1]).slice(0, n).map(p => p[0]);
}
function listenQ(it, pool) {
  const others = similarSentences(it, pool.length >= 12 ? pool : LISTEN.filter(x => x.L <= Math.max(it.L, 8)), 3);
  if (others.length < 3) return null;
  const t = pick(["hear", "hear", "mean"]);
  const base = { type: "listen", audio: it.a, item: it, key: "l:" + it.id, explainHtml: `${ruby(it.r)}<div class="small">${esc(tr(it.e, "l", it.id))}</div>` };
  if (t === "hear") return { ...base, kind: T("Listening · what did you hear?"), prompt: "", sub: T("Listen, then pick the sentence you heard."), answer: it.k, options: shuffle([it, ...others].map(x => x.k)) };
  return { ...base, kind: T("Listening · what does it mean?"), prompt: "", sub: T("Listen, then pick the meaning."), answer: tr(it.e, "l", it.id), options: shuffle([it, ...others].map(x => tr(x.e, "l", x.id))) };
}
function buildListenQuiz(maxL, n) {
  const all = LISTEN.filter(x => x.L <= maxL);
  const recent = shuffle(all.filter(x => x.L >= maxL - 3)), older = shuffle(all.filter(x => x.L < maxL - 3));
  const qs = [];
  for (const it of [...recent, ...older]) { if (qs.length >= n) break; const q = listenQ(it, all); if (q && new Set(q.options).size === 4) qs.push(q); }
  return shuffle(qs);
}
const credit = it => `${T("Recording")}: <a href="https://tatoeba.org/user/profile/${encodeURIComponent(it.by)}" target="_blank" rel="noopener">${esc(it.by)}</a> · <a href="https://tatoeba.org/sentences/show/${it.id}" target="_blank" rel="noopener">Tatoeba #${it.id}</a> · ${esc(it.lic)}`;

// ---------- stroke order (KanjiVG data) ----------
const STROKES = window.STROKES || {};
const SVGNS = "http://www.w3.org/2000/svg";
const svgEl = (tag, attrs, parent) => { const e = document.createElementNS(SVGNS, tag); for (const k in attrs) e.setAttribute(k, attrs[k]); if (parent) parent.appendChild(e); return e; };
// a square board with the kanji's strokes; animate() draws them in order, practice() lets you write them
function strokeBoard(host, k, opt = {}) {
  const data = STROKES[k]; if (!data) { host.innerHTML = `<div class="kbig">${esc(k)}</div>`; return null; }
  host.innerHTML = "";
  const svg = svgEl("svg", { viewBox: "0 0 109 109", class: "sboard" }, host);
  svgEl("path", { d: "M54.5 2V107M2 54.5H107", class: "sgrid" }, svg);
  const ghost = svgEl("g", { class: "sghost" }, svg);
  const drawn = svgEl("g", { class: "sdrawn" }, svg);
  const nums = svgEl("g", { class: "snums" }, svg);
  const live = svgEl("path", { class: "slive", d: "" }, svg);
  data.p.forEach(d => svgEl("path", { d }, ghost));
  ghost.style.visibility = opt.ghost === false ? "hidden" : "visible";
  let run = 0;
  const wait = ms => new Promise(r => setTimeout(r, ms));
  const drawStroke = (i, cls, dur) => new Promise(res => {
    const p = svgEl("path", { d: data.p[i], class: cls || "" }, drawn);
    const len = p.getTotalLength();
    if (!dur || reduced()) return res(p);
    if (dur === "auto") dur = 250 + len * 9;
    p.style.strokeDasharray = len; p.style.strokeDashoffset = len;
    const dot = svgEl("circle", { r: 3.2, class: "sdot" }, drawn);
    const t0 = performance.now();
    (function step(t) {
      const f = Math.min(1, (t - t0) / dur), e = f < .5 ? 2 * f * f : 1 - Math.pow(-2 * f + 2, 2) / 2;
      p.style.strokeDashoffset = len * (1 - e);
      const pt = p.getPointAtLength(len * e); dot.setAttribute("cx", pt.x); dot.setAttribute("cy", pt.y);
      if (f < 1) requestAnimationFrame(step); else { dot.remove(); p.style.strokeDasharray = ""; res(p); }
    })(t0);
  });
  const num = i => { const n = data.n[i]; if (!n || opt.numbers === false) return; const t = svgEl("text", { x: n[0], y: n[1] }, nums); t.textContent = i + 1; };
  const api = {
    clear() { run++; drawn.innerHTML = ""; nums.innerHTML = ""; live.setAttribute("d", ""); },
    async animate(from = 0) {
      api.clear(); const my = run;
      for (let i = 0; i < data.p.length; i++) {
        if (my !== run) return;
        num(i);
        await drawStroke(i, "", i < from ? 0 : "auto");
        if (my !== run) return;
        drawn.lastChild && drawn.lastChild.classList.add("sdone");
        await wait(reduced() ? 0 : 160);
      }
    },
    async step(i) { if (i === 0) api.clear(); num(i); await drawStroke(i, "sdone", 500); },
    showGhost(on) { ghost.style.visibility = on ? "visible" : "hidden"; },
    count: data.p.length,
    // guided writing: each stroke you draw is compared with the real one (position, shape and direction)
    practice(onDone, onStroke) {
      api.clear(); const my = run;
      let i = 0, miss = 0, missHere = 0, pts = null;
      const at = e => { const r = svg.getBoundingClientRect(); return [(e.clientX - r.left) / r.width * 109, (e.clientY - r.top) / r.height * 109]; };
      const sample = (arr, n) => { // resample a polyline to n points spaced evenly along its length
        const seg = [0]; for (let j = 1; j < arr.length; j++) seg.push(seg[j - 1] + Math.hypot(arr[j][0] - arr[j - 1][0], arr[j][1] - arr[j - 1][1]));
        const L = seg[seg.length - 1] || 1, out = [];
        for (let s = 0; s < n; s++) { const want = L * s / (n - 1); let j = 1; while (j < seg.length - 1 && seg[j] < want) j++;
          const a = arr[j - 1], b = arr[j] || a, f = seg[j] - seg[j - 1] ? (want - seg[j - 1]) / (seg[j] - seg[j - 1]) : 0; out.push([a[0] + (b[0] - a[0]) * f, a[1] + (b[1] - a[1]) * f]); }
        return { pts: out, len: L };
      };
      const ref = j => { const p = svgEl("path", { d: data.p[j] }, svg); const L = p.getTotalLength(), out = [];
        for (let s = 0; s < 12; s++) { const q = p.getPointAtLength(L * s / 11); out.push([q.x, q.y]); } p.remove(); return { pts: out, len: L }; };
      const hint = async () => { const p = await drawStroke(i, "shint", 600); setTimeout(() => p.remove(), 700); };
      svg.onpointerdown = e => { if (my !== run || i >= data.p.length) return; e.preventDefault(); svg.setPointerCapture(e.pointerId); pts = [at(e)]; live.setAttribute("d", ""); };
      svg.onpointermove = e => { if (!pts) return; pts.push(at(e)); live.setAttribute("d", "M" + pts.map(p => p[0].toFixed(1) + " " + p[1].toFixed(1)).join("L")); };
      svg.onpointerup = svg.onpointercancel = async () => {
        if (!pts) return; const u = pts; pts = null;
        const R = ref(i), U = sample(u.length > 1 ? u : [u[0], u[0]], 12);
        const avg = R.pts.reduce((s, p, j) => s + Math.hypot(p[0] - U.pts[j][0], p[1] - U.pts[j][1]), 0) / 12;
        const tol = Math.max(11, Math.min(18, R.len * 0.3));
        const ok = avg < tol && Math.hypot(R.pts[0][0] - U.pts[0][0], R.pts[0][1] - U.pts[0][1]) < tol * 1.6 && (R.len < 12 || U.len > R.len * 0.4);
        live.setAttribute("d", "");
        if (ok) { sfx("tap"); num(i); await drawStroke(i, "sdone", 160); i++; missHere = 0; onStroke && onStroke(true, i);
          if (i >= data.p.length) { svg.onpointerdown = null; onDone && onDone(miss); } }
        else { sfx("bad"); miss++; missHere++; onStroke && onStroke(false, i); svg.classList.remove("shake"); void svg.getBoundingClientRect(); svg.classList.add("shake"); if (missHere >= 2) hint(); }
      };
      return { hint, get stroke() { return i; } };
    }
  };
  return api;
}

// ---------- kanji views ----------
function kanjiHome() {
  const L = KANJI.lessons;
  const parts = uniq(L.map(x => x.part));
  view(header(T("Kanji") + " <small>漢字 N5–N4</small>", T("{0} kanji from your kanji book, lesson by lesson. Study the cards, then practise readings, meanings and writing.", KANJI.cards.length)) + langSwitch() + `<main><div class="wrap">
   <div class="card"><h3>${T("Revise kanji")}</h3><label class="field"><span>${T("Up to lesson {0}", `<b id="kuv">${store.kup || 1}</b>`)}</span><input type="range" id="kup" min="1" max="${L.length}" value="${store.kup || 1}" aria-label="Up to kanji lesson"></label>
   <p class="note" id="kupn"></p><label class="chk"><input type="checkbox" id="kw" checked> ${T("Include writing practice")}</label>
   <div class="row"><button class="btn" id="kgo">${T("Start revision (30)")}</button></div></div>
   ${parts.map(p => `<h2 style="margin:22px 0 10px;font-size:22px">${esc(T(p))}</h2><div class="grid">${L.map((x, i) => [x, i]).filter(([x]) => x.part === p).map(([x, i]) => { const b = store.kbest["k" + i];
     return `<button class="les" data-i="${i}"><span class="t">${esc(ktitle(x, i))}</span><span style="font-family:'Klee One',serif;font-size:22px;letter-spacing:2px">${esc(x.kanji.map(id => (cardById[id] || {}).k || "").join(""))}</span><span class="s">${bestTxt(b)}</span><span class="bar"><i style="width:${b || 0}%"></i></span></button>`; }).join("")}</div>`).join("")}
   </div></main>`);
  const upd = () => { const u = +$("#kup").value; $("#kuv").textContent = u; const n = L.slice(0, u).reduce((s, x) => s + x.kanji.length, 0); $("#kupn").textContent = `${L[u - 1] ? ktitle(L[u - 1], u - 1) : ""} · ${T("{0} kanji in total", n)}`; };
  bindLang(kanjiHome);
  $("#kup").oninput = upd; upd();
  $("#kgo").onclick = () => { const u = +$("#kup").value; store.kup = u; save();
    const cards = L.slice(0, u).flatMap(x => x.kanji).map(id => cardById[id]).filter(Boolean);
    const w = $("#kw").checked;
    const run = () => startQuiz(buildKanjiQuiz(cards, 30, { focus: true, write: w }), T("Kanji revision · up to {0}", ktitle(L[u - 1], u - 1)), run, null); run(); };
  document.querySelectorAll(".les").forEach(b => b.onclick = () => location.hash = "klesson-" + b.dataset.i);
}
function kLessonView(i) {
  const x = KANJI.lessons[i]; if (!x) return kanjiHome();
  const cards = x.kanji.map(id => cardById[id]).filter(Boolean);
  view(header(esc(ktitle(x, i)), esc(T(x.part)) + " · " + T("{0} kanji", cards.length), T("Kanji")) + `<main><div class="wrap">
   <div class="kgrid">${cards.map(c => `<button class="kcell" data-id="${c.id}"><small>${c.id}</small>${esc(c.k)}</button>`).join("")}</div>
   <div class="card" style="margin-top:16px"><h3>${T("Practice this lesson")}</h3><p class="muted small">${T("New random questions every time: meanings, readings, words from the book, and writing with stroke checking.")}</p>
   <label class="chk"><input type="checkbox" id="kw2" checked> ${T("Include writing practice")}</label>
   <div class="row"><button class="btn" id="kq">${T("Start practice (15)")}</button><button class="btn ghost" id="kf">${T("Flashcards")}</button></div><p class="note">${bestTxt(store.kbest["k" + i])}</p></div></div></main>`);
  $("#back").onclick = () => location.hash = "kanji";
  document.querySelectorAll(".kcell").forEach(b => b.onclick = () => location.hash = "kcard-" + b.dataset.id);
  $("#kq").onclick = () => { const w = $("#kw2").checked; const run = () => startQuiz(buildKanjiQuiz(cards, 15, { write: w }), ktitle(x, i) + " · " + T("kanji"), run, ["kbest", "k" + i]); run(); };
  $("#kf").onclick = () => flashcards(cards.map(c => ({ j: c.k, k: kRead(c), e: km(c) })), ktitle(x, i), () => kLessonView(i), true);
}
function kCardView(id) {
  const c = cardById[id]; if (!c) return kanjiHome();
  const li = KANJI.lessons.findIndex(x => x.kanji.includes(c.id));
  const ids = li >= 0 ? KANJI.lessons[li].kanji : [];
  const pos = ids.indexOf(c.id);
  view(header(`<span style="font-family:'Klee One',serif">${esc(c.k)}</span> <small>No. ${c.id}</small>`, esc(km(c)), li >= 0 ? ktitle(KANJI.lessons[li], li) : T("Kanji")) + `<main><div class="wrap">
   <div class="card"><div class="khead"><div class="kbig">${esc(c.k)}</div><div>
    ${c.kun && c.kun.length ? `<div class="small muted">${T("kun (Japanese) readings")}</div><div class="rd">${c.kun.map(r => `<span>${esc(r)}</span>`).join("")}</div>` : ""}
    ${c.on && c.on.length ? `<div class="small muted">${T("on (Chinese) readings")}</div><div class="rd">${c.on.map(r => `<span class="on">${esc(r)}</span>`).join("")}</div>` : ""}
    <div class="small muted" style="margin-top:6px">${T("Meaning")}</div><div>${esc(km(c))}</div>
    ${c.strokes ? `<div class="small muted" style="margin-top:6px">${T("Strokes")}</div><div>${esc(c.strokes)}</div>` : ""}</div></div></div>
   ${c.ex ? `<div class="card"><h3>${T("How this kanji was formed")}</h3><div class="ex">${esc(tr(c.ex, "ke", c.id))}</div></div>` : ""}
   ${c.words && c.words.length ? `<div class="card"><h3>${T("Words")}</h3><table class="w">${c.words.map(w => `<tr><td>${furi(w[0], w[1])}</td><td>${esc(w[1] || "")}</td><td>${esc(kw(c, w) || "")}</td></tr>`).join("")}</table></div>` : ""}
   <div class="card"><h3>${T("Stroke order")} <small class="muted">(${T("{0} strokes", STROKES[c.k] ? STROKES[c.k].p.length : "?")})</small></h3>
    <div class="spad" id="sorder"></div>
    <div class="row" style="justify-content:center;margin-top:10px"><button class="btn ghost" id="replay">▶ ${T("Replay")}</button><button class="btn ghost" id="stepb">${T("Stroke by stroke")}</button></div></div>
   <div class="card"><h3>${T("Write it")}</h3><p class="muted small" id="wmsg"></p>
    <div class="spad" id="swrite"></div>
    <div class="seg" style="position:static;margin:10px 0 0"><button data-w="trace" class="on">${T("Trace")}</button><button data-w="memory">${T("From memory")}</button></div></div>
   <div class="row" style="justify-content:space-between"><button class="btn ghost" id="pv" ${pos > 0 ? "" : "disabled"}>‹ ${T("Previous")}</button><button class="btn ghost" id="nx" ${pos >= 0 && pos < ids.length - 1 ? "" : "disabled"}>${T("Next")} ›</button></div>
   </div></main>`);
  $("#back").onclick = () => location.hash = li >= 0 ? "klesson-" + li : "kanji";
  const player = strokeBoard($("#sorder"), c.k);
  $("#wmsg").textContent = T("Trace each stroke in order. A wrong stroke shakes; miss twice and you get a hint.");
  if (player) {
    player.animate();
    let st = -1;
    $("#replay").onclick = () => { st = -1; player.animate(); };
    $("#stepb").onclick = () => { st = (st + 1) % player.count; if (st === 0) player.clear(); player.step(st); $("#stepb").textContent = st + 1 < player.count ? T("Next stroke ({0}/{1})", st + 2, player.count) : T("Start again"); };
    const startWrite = mode => {
      const w = strokeBoard($("#swrite"), c.k, { ghost: mode === "trace" });
      $("#wmsg").textContent = T(mode === "trace" ? "Trace each stroke in order. A wrong stroke shakes; miss twice and you get a hint." : "Write it from memory, stroke by stroke. Miss a stroke twice and you get a hint.");
      w.practice(miss => { sfx("done"); $("#wmsg").innerHTML = `<b>${miss ? T("Done!") + " " + T("{0} stroke(s) needed another try.", miss) : T("Perfect, every stroke right!")}</b> <button class="btn ghost" id="again2" style="margin-left:6px">${T("Again")}</button>`; $("#again2").onclick = () => startWrite(mode); });
    };
    document.querySelectorAll("[data-w]").forEach(b => b.onclick = () => { document.querySelectorAll("[data-w]").forEach(x => x.classList.toggle("on", x === b)); startWrite(b.dataset.w); });
    startWrite("trace");
  }
  if (pos > 0) $("#pv").onclick = () => location.hash = "kcard-" + ids[pos - 1];
  if (pos >= 0 && pos < ids.length - 1) $("#nx").onclick = () => location.hash = "kcard-" + ids[pos + 1];
}

// ---------- language switch (English / Azerbaijani meanings) ----------
const ktitle = (x, i) => tr(x.title, "kt", i);
const langSwitch = () => `<div class="wrap"><div class="langsw" role="group" aria-label="Language"><span>${T("Meanings in")}</span><button data-lang="en" class="${store.lang !== "az" ? "on" : ""}">English</button><button data-lang="az" class="${store.lang === "az" ? "on" : ""}">Azərbaycanca</button></div></div>`;
function bindLang(redraw) {
  document.querySelectorAll("[data-lang]").forEach(b => b.onclick = () => { store.lang = b.dataset.lang; save(); setNav(); redraw(); });
}
function setNav() {
  document.documentElement.lang = store.lang === "az" ? "az" : "en";
  [["t-learn", "Learn"], ["t-revise", "Revise"], ["t-kanji", "Kanji"]].forEach(([id, w]) => { const a = document.getElementById(id); if (a) a.lastChild.textContent = T(w); });
}
setNav();

// ---------- routing ----------
function route(force) {
  document.body.classList.remove("inquiz");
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
if (/[?&]debug\b/.test(location.search)) window._dbg = { buildQuiz, buildKanjiQuiz, vocabQ, numberQ, adjQ, conjQ, furi, vkind, sameMeaning, checkJP, checkEN, jpForms, romaji2kana, normJP, VOCAB, KANJI, GRAMMAR, plain };
}
