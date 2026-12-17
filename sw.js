// Offline support: app files are cached on first visit; Google Fonts are cached as they are used.
const CACHE = "nihongo-103a3305a8";
const SHELL = ["./", "index.html", "app.js", "data/grammar.js", "data/vocab.js", "data/kanji.js", "data/strokes.js", "data/listen.js", "data/az.js", "manifest.webmanifest", "icon-192.png", "icon-512.png", "apple-touch-icon.png", "icon-maskable.png"];
self.addEventListener("install", e => { e.waitUntil(caches.open(CACHE).then(c => c.addAll(SHELL)).then(() => self.skipWaiting())); });
const FONT_CSS = "https://fonts.googleapis.com/css2?family=M+PLUS+Rounded+1c:wght@400;700;800&family=Klee+One:wght@600&display=swap";
async function warmFonts() {
  try {
    const c = await caches.open("nihongo-fonts");
    if (await c.match("warm-done:" + FONT_CSS)) return;
    const res = await fetch(FONT_CSS); const css = await res.clone().text(); await c.put(FONT_CSS, res);
    const urls = [...css.matchAll(/url\((https:[^)]+)\)/g)].map(m => m[1]);
    for (let i = 0; i < urls.length; i += 8) await Promise.all(urls.slice(i, i + 8).map(u => c.match(u).then(h => h || fetch(u).then(r => c.put(u, r))).catch(() => {})));
    await c.put("warm-done:" + FONT_CSS, new Response("1"));
  } catch (e) {}
}
self.addEventListener("message", e => { if (e.data === "warm") e.waitUntil(warmFonts()); });
self.addEventListener("activate", e => { e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k.startsWith("nihongo-") && k !== CACHE && k !== "nihongo-fonts" && k !== "nihongo-audio").map(k => caches.delete(k)))).then(() => self.clients.claim())); });
self.addEventListener("fetch", e => {
  const u = new URL(e.request.url);
  if (e.request.method !== "GET") return;
  if (u.origin === location.origin) {
    e.respondWith(caches.match(e.request, { ignoreSearch: true }).then(r => r || fetch(e.request).then(res => { const c = res.clone(); caches.open(CACHE).then(x => x.put(e.request, c)); return res; })).catch(() => caches.match("index.html")));
  } else if (u.hostname === "fonts.googleapis.com" || u.hostname === "fonts.gstatic.com") {
    e.respondWith(caches.open("nihongo-fonts").then(c => c.match(e.request).then(r => r || fetch(e.request).then(res => { c.put(e.request, res.clone()); return res; }))));
  } else if (u.hostname === "api.tatoeba.org" && u.pathname.includes("/audios/")) {
    // listening clips: keep each recording once it has been heard, so it plays offline later
    e.respondWith(caches.open("nihongo-audio").then(c => c.match(e.request).then(r => r || fetch(e.request).then(res => { if (res.ok) c.put(e.request, res.clone()); return res; }))));
  }
});
