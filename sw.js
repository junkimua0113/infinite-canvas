// オフライン対応：つながる時は最新版を使い、つながらない時だけ保存した版で開く
// 更新するときは V を index.html の app.js?v= と同じ値にする
const V='20270102-1',NAME='mugen-'+V,FILES=['./','index.html','app.js?v='+V];
addEventListener('install',e=>{skipWaiting();e.waitUntil(caches.open(NAME).then(c=>c.addAll(FILES.map(f=>new Request(f,{cache:'reload'})))))});
addEventListener('activate',e=>e.waitUntil(caches.keys().then(k=>Promise.all(k.filter(n=>n.startsWith('mugen-')&&n!==NAME).map(n=>caches.delete(n)))).then(()=>clients.claim())));
addEventListener('fetch',e=>{const r=e.request;if(r.method!=='GET'||new URL(r.url).origin!==location.origin)return;
  const saved=()=>caches.match(r).then(m=>m||(r.mode==='navigate'?caches.match('index.html'):undefined));
  e.respondWith(new Promise((ok,ng)=>{let done=false;const give=v=>{if(!done&&v){done=true;ok(v)}};
    const t=setTimeout(()=>saved().then(give),4000);
    fetch(r).then(v=>{clearTimeout(t);give(v)},x=>{clearTimeout(t);saved().then(v=>v?give(v):ng(x))})}))});
