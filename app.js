{
const $=i=>document.getElementById(i),cv=$('cv'),g=cv.getContext('2d'),base=document.createElement('canvas'),bg=base.getContext('2d');
let W=0,H=0,dpr=1,D=0;
const P=Math.pow,L2=Math.log2,clamp=(v,a,b)=>Math.min(b,Math.max(a,v));

/* ── 無限の座標 ── 位置は BigInt の固定小数点（値 = x·2^-e）、拡大率は 2 の対数 z。
   どれだけ潜っても e が増えるだけなので、桁が尽きない。線は描いた時の画面座標＋原点で持つ。 */
const big=n=>BigInt(Math.round(n)),shl=(v,n)=>n>=0?v<<BigInt(n):v>>BigInt(-n);
function diff(a,ae,b,be,z){ // (a-b)·2^z を普通の数で
  const E=Math.max(ae,be);let d=shl(a,E-ae)-shl(b,E-be),s=z-E,n=Number(d);
  while(!isFinite(n)){d>>=512n;s+=512;n=Number(d)}
  return n*P(2,s/2)*P(2,s/2)}
const E=z=>Math.floor(z)+52;
function norm(c){const e=E(c.z);if(e!==c.e){c.x=shl(c.x,e-c.e);c.y=shl(c.y,e-c.e);c.e=e}return c}
function move(c,dx,dy){const k=P(2,c.e-c.z);c.x+=big(dx*k);c.y+=big(dy*k);return c}
function zoomAt(c,sx,sy,dz){move(c,sx,sy);c.z+=dz;norm(c);return move(c,-sx,-sy)}
const copy=c=>({...c});
let cam={x:0n,y:0n,e:52,z:0,r:0},hw=0,hh=0; // r = 紙の傾き（ラジアン）
const rot=(x,y,a=-cam.r)=>{const c=Math.cos(a),s=Math.sin(a);return[x*c-y*s,x*s+y*c]}; // 画面のずれ → 紙の上のずれ
// 操作の設定（端末ごとに保存）
const O0={none:'zoom',shift:'pan',alt:'turn',speed:'1',panRev:false,zoomRev:false,turn:true,tap:true,snap:true,smooth:'2',shape:true},O={...O0};
try{const v=JSON.parse(localStorage.getItem('mugen-ops'))||{};for(const k in O0)if(typeof v[k]===typeof O0[k])O[k]=v[k];for(const k of['none','shift','alt'])if(!['zoom','pan','turn'].includes(O[k]))O[k]=O0[k];if(!['0.5','1','2'].includes(O.speed))O.speed='1';if(!['0','1','2','3'].includes(O.smooth))O.smooth='2'}catch{}
const wrap=a=>a-2*Math.PI*Math.round(a/(2*Math.PI)),snap=(a,t)=>{if(!O.snap)return wrap(a);const q=Math.PI/2,n=Math.round(a/q)*q;return Math.abs(a-n)<t?wrap(n):wrap(a)};
const at=(x,y)=>move(copy(cam),...rot(x-W/2,y-H/2)); // 画面の点 → 紙の上の位置
function setR(a,sx,sy){const u=rot(sx,sy);cam.r=a;const v=rot(sx,sy);move(cam,u[0]-v[0],u[1]-v[1])}
const extent=()=>{const c=Math.abs(Math.cos(cam.r)),s=Math.abs(Math.sin(cam.r));hw=(W*c+H*s)/2;hh=(W*s+H*c)/2};
const view=k=>{k.setTransform(dpr,0,0,dpr,0,0);k.translate(W/2,H/2);k.rotate(cam.r);k.translate(-W/2,-H/2)};

/* ── 線 ── */
function prep(s){ // 点列 → なめらかな二次曲線 [x,y,r]×3
  const p=s.p,w=s.q,n=p.length/2,R=i=>(w?w[i]/100:1)*s.w/2,Q=[];
  const pt=i=>[p[2*i],p[2*i+1],R(i)],mid=(a,b)=>a.map((v,i)=>(v+b[i])/2);
  if(n===1){const a=pt(0);Q.push(...a,...a,...a)}
  else if(n===2){const a=pt(0),b=pt(1);Q.push(...a,...mid(a,b),...b)}
  else{let a=pt(0);for(let i=1;i<n-1;i++){const c=pt(i),b=i===n-2?pt(n-1):mid(c,pt(i+1));Q.push(...a,...c,...b);a=b}}
  s.Q=Float64Array.from(Q);let x0=1/0,y0=1/0,x1=-1/0,y1=-1/0,r=0;
  for(let i=0;i<n;i++){x0=Math.min(x0,p[2*i]);x1=Math.max(x1,p[2*i]);y0=Math.min(y0,p[2*i+1]);y1=Math.max(y1,p[2*i+1]);r=Math.max(r,R(i))}
  s.r=r;s.b=[x0-r,y0-r,x1+r,y1+r];return s}
function sdf(Q,idx,x,y,out){ // 線の縁までの符号付き距離
  let best=1/0;
  for(const i of idx){const v=t=>{const u=1-t,a=u*u,b=2*u*t,c=t*t,px=a*Q[i]+b*Q[i+3]+c*Q[i+6],py=a*Q[i+1]+b*Q[i+4]+c*Q[i+7];
      return Math.hypot(x-px,y-py)-(a*Q[i+2]+b*Q[i+5]+c*Q[i+8])};
    let bt=0,bv=1/0;for(let k=0;k<=8;k++){const d=v(k/8);if(d<bv){bv=d;bt=k/8}}
    let lo=Math.max(0,bt-.125),hi=Math.min(1,bt+.125);for(let k=0;k<26;k++){const a=lo+(hi-lo)*.382,b=lo+(hi-lo)*.618;if(v(a)<v(b))hi=b;else lo=a}
    const t=(lo+hi)/2;for(const q of[t,lo,hi,bt]){const d=v(q);if(d<best){best=d;if(out){const u=1-q;out[0]=u*u*Q[i]+2*u*q*Q[i+3]+q*q*Q[i+6];out[1]=u*u*Q[i+1]+2*u*q*Q[i+4]+q*q*Q[i+7]}}}}
  return best}
// 画面との関係を調べる。null=見えない / {cover}=画面を覆う / 描き方
function plan(s,c){
  const dz=c.z-s.z,bw=Math.max(s.b[2]-s.b[0],s.b[3]-s.b[1]);
  if(dz<-60||bw*P(2,dz)<.25)return null;
  const cx=diff(c.x,c.e,s.x,s.e,s.z),cy=diff(c.y,c.e,s.y,s.e,s.z),f=P(2,dz),m=s.b;
  if(cx+hw/f<m[0]||cx-hw/f>m[2]||cy+hh/f<m[1]||cy-hh/f>m[3])return null;
  const o={cx,cy,f,s};
  if(s.r*f>4*D){const Q=s.Q,idx=[],lim=dz>38?0:D/f;
    for(let i=0;i<Q.length;i+=9){const r=Math.max(Q[i+2],Q[i+5],Q[i+8]);
      const dx=Math.max(Math.min(Q[i],Q[i+3],Q[i+6])-cx,0,cx-Math.max(Q[i],Q[i+3],Q[i+6])),dy=Math.max(Math.min(Q[i+1],Q[i+4],Q[i+7])-cy,0,cy-Math.max(Q[i+1],Q[i+4],Q[i+7]));
      if(Math.hypot(dx,dy)-r<=lim)idx.push(i)}
    if(!idx.length)return null;const near=[0,0],d=sdf(Q,idx,cx,cy,near);
    if(dz>38)return d<0?{cover:1,s}:null;
    if(d*f>D)return null;if(d*f<-D)return{cover:1,s};
    o.idx=idx;o.near=near;o.d=d}
  return o}
const tmp=document.createElement('canvas'),tg=tmp.getContext('2d');
function paintSoft(k,o){ // 太さの変わる半透明の線：別の紙に濃く描いてから、まとめて薄く重ねる
  const s=o.s,m=k.getTransform(),cw=k.canvas.width,ch=k.canvas.height,lim=v=>clamp(v,-1e6,1e6);if(tmp.width!==cw||tmp.height!==ch){tmp.width=cw;tmp.height=ch}
  let x0=1/0,y0=1/0,x1=-1/0,y1=-1/0;for(const i of[0,2])for(const j of[1,3]){const x=lim((s.b[i]-o.cx)*o.f+W/2),y=lim((s.b[j]-o.cy)*o.f+H/2),X=m.a*x+m.c*y+m.e,Y=m.b*x+m.d*y+m.f;x0=Math.min(x0,X);x1=Math.max(x1,X);y0=Math.min(y0,Y);y1=Math.max(y1,Y)}
  x0=Math.max(0,Math.floor(x0)-2);y0=Math.max(0,Math.floor(y0)-2);x1=Math.min(cw,Math.ceil(x1)+2);y1=Math.min(ch,Math.ceil(y1)+2);if(x1<=x0||y1<=y0)return;
  tg.setTransform(1,0,0,1,0,0);tg.clearRect(x0,y0,x1-x0,y1-y0);tg.setTransform(m);paint(tg,{...o,s:{...s,a:1}});
  k.save();k.setTransform(1,0,0,1,0,0);k.globalAlpha=s.a;k.globalCompositeOperation='source-over';k.drawImage(tmp,x0,y0,x1-x0,y1-y0,x0,y0,x1-x0,y1-y0);k.restore()}
function paint(k,o){const s=o.s;if(s.q&&s.a<1&&!s.er&&!o.cover&&!o.idx&&o.f>=.3)return paintSoft(k,o);
  k.globalCompositeOperation=s.er?'destination-out':'source-over';k.globalAlpha=s.er?1:s.a;k.strokeStyle=k.fillStyle=s.c;
  if(o.cover){k.fillRect(W/2-D,H/2-D,2*D,2*D);return}
  const{cx,cy,f}=o,Q=s.Q,X=x=>(x-cx)*f+W/2,Y=y=>(y-cy)*f+H/2;
  if(o.idx){ // 縁がほぼ直線に見えるほど拡大した時：縁を数値的にたどる
    let nx=cx-o.near[0],ny=cy-o.near[1];const l=Math.hypot(nx,ny)||1;nx/=l;ny/=l;const ux=-ny,uy=nx;k.beginPath();
    for(let i=-16;i<=16;i++){const a=i/16*D*1.1;let h=-o.d*f;for(let j=0;j<4;j++)h=clamp(h-sdf(Q,o.idx,cx+(ux*a+nx*h)/f,cy+(uy*a+ny*h)/f)*f,-3*D,3*D);
      k.lineTo(W/2+ux*a+nx*h,H/2+uy*a+ny*h)}
    for(const a of[1.1,-1.1])k.lineTo(W/2+ux*a*D-nx*4*D,H/2+uy*a*D-ny*4*D);k.fill();return}
  const wpx=2*s.r*f,bx=(s.b[2]-s.b[0])*f,by=(s.b[3]-s.b[1])*f;
  if(Math.max(bx,by)<1.5){k.fillRect(X(s.b[0]),Y(s.b[1]),bx,by);return}
  k.lineCap=k.lineJoin='round';
  if(s.p.length===2||bx-wpx<.01&&by-wpx<.01){k.beginPath();k.arc(X(Q[0]),Y(Q[1]),Q[2]*f,0,7);k.fill();return}
  if(f<=4&&(!s.q||f<.3)){k.lineWidth=s.q?wpx*.6:wpx;k.beginPath();k.moveTo(X(Q[0]),Y(Q[1]));
    if(f<.15){const st=9*Math.max(1,Math.min(8,Math.floor(.15/f)));for(let i=0;i<Q.length;i+=st)k.lineTo(X(Q[i+3]),Y(Q[i+4]));k.lineTo(X(Q[Q.length-3]),Y(Q[Q.length-2]))}
    else for(let i=0;i<Q.length;i+=9)k.quadraticCurveTo(X(Q[i+3]),Y(Q[i+4]),X(Q[i+6]),Y(Q[i+7]));k.stroke();return}
  // 見えている部分だけを必要な細かさまで割る
  const vx0=cx-hw/f,vx1=cx+hw/f,vy0=cy-hh/f,vy1=cy+hh/f;let lx=NaN,ly=NaN;if(!s.q){k.lineWidth=wpx;k.beginPath()}
  const rec=(a,b,r0,c,d,r1,e,h,r2,n)=>{const r=Math.max(r0,r1,r2);if(!(r<1e300))return;
    if(Math.max(a,c,e)+r<vx0||Math.min(a,c,e)-r>vx1||Math.max(b,d,h)+r<vy0||Math.min(b,d,h)-r>vy1)return;
    if(n>40||(Math.hypot(a-2*c+e,b-2*d+h)*f<1&&Math.abs(r2-r0)*f<.8&&Math.hypot(e-a,h-b)*f<3000)){
      const x0=X(a),y0=Y(b),x1=X(e),y1=Y(h);
      if(s.q){k.lineWidth=Math.max(.4,(r0+r2)*f);k.beginPath();k.moveTo(x0,y0);k.lineTo(x1,y1);k.stroke()}
      else{if(x0!==lx||y0!==ly)k.moveTo(x0,y0);k.lineTo(x1,y1);lx=x1;ly=y1}return}
    const ac=(a+c)/2,bd=(b+d)/2,q0=(r0+r1)/2,ce=(c+e)/2,dh=(d+h)/2,q1=(r1+r2)/2,mx=(ac+ce)/2,my=(bd+dh)/2,mr=(q0+q1)/2;
    rec(a,b,r0,ac,bd,q0,mx,my,mr,n+1);rec(mx,my,mr,ce,dh,q1,e,h,r2,n+1)};
  for(let i=0;i<Q.length;i+=9)rec(Q[i],Q[i+1],Q[i+2],Q[i+3],Q[i+4],Q[i+5],Q[i+6],Q[i+7],Q[i+8],0);
  if(!s.q)k.stroke()}

/* ── レイヤー ── 線は l にレイヤーの番号札を持つ。LS は下から順。消しゴムは同じレイヤーの中だけに効く */
let solo=false,LS=[{id:'a',name:'レイヤー1',hide:0,lock:0,op:1}],LI=new Map([['a',0]]),act='a',split=null;
const li=s=>LI.get(s.l)??0,off=n=>solo?LS[n].id!==act:!!LS[n].hide,shown=s=>!off(li(s)),free=s=>!LS[li(s)].lock,byLayer=(a,b)=>li(a)-li(b)||a.t-b.t;
function cleanLS(v){const u=new Set,o=(Array.isArray(v)?v:[]).filter(l=>l&&/^[a-z0-9]{1,16}$/.test(l.id)&&!u.has(l.id)&&u.add(l.id)).slice(0,20).map(l=>({id:l.id,name:String(l.name||'レイヤー').slice(0,20),hide:l.hide?1:0,lock:l.lock?1:0,op:clamp(l.op===undefined?1:+l.op||1,.05,1)}));return o.length?o:[{id:'a',name:'レイヤー1',hide:0,lock:0,op:1}]}
function useLS(){LS=cleanLS(work.ls);LI=new Map(LS.map((l,i)=>[l.id,i]));if(!LI.has(act))act=LS[LS.length-1].id}
const sheet=()=>document.createElement('canvas').getContext('2d'),wipe=k=>{const c=k.canvas;if(c.width!==cv.width||c.height!==cv.height){c.width=cv.width;c.height=cv.height}k.setTransform(1,0,0,1,0,0);k.globalAlpha=1;k.globalCompositeOperation='source-over';k.clearRect(0,0,c.width,c.height)};
const lg=sheet(),parts=[sheet(),sheet(),sheet()];
const lay=(k,c,a=1)=>{k.save();k.setTransform(1,0,0,1,0,0);k.globalAlpha=a;k.globalCompositeOperation='source-over';k.drawImage(c,0,0);k.restore()};
function collect(keep,all){const R=[];let c=null,skip=-1; // 上から順に、見える線だけをレイヤーごとに集める
  for(let i=strokes.length-1;i>=0;i--){const s=strokes[i],n=li(s);if(n===skip||!all&&off(n)||!keep(n))continue;const o=plan(s,cam);if(!o)continue;
    if(o.cover&&s.er){skip=n;continue}if(!c||c.n!==n)R.push(c={n,l:[],er:0});c.l.push(o);if(s.er)c.er=1;if(o.cover&&s.a===1){if(c.er||LS[n].op<1)skip=n;else break}}
  return R}
function paintAll(k,R,raw){for(let j=R.length-1;j>=0;j--){const l=R[j].l,a=raw?1:LS[R[j].n].op,own=a<1||R[j].er&&j<R.length-1,q=own?lg:k;if(own){wipe(lg);view(lg)}for(let i=l.length-1;i>=0;i--)paint(q,l[i]);if(own)lay(k,lg.canvas,a)}}
// レイヤー n だけの縮小画。今の画面のうち、上下のバーに隠れない範囲を写す
function thumb(c,n){extent();const top=60,h=Math.max(80,H-top-166),f=Math.min(72/W,56/h),q=Math.min(3,Math.max(2,devicePixelRatio||1)),k=c.getContext('2d');
  c.width=Math.round(W*f*q);c.height=Math.round(h*f*q);c.style.width=c.width/q+'px';c.style.height=c.height/q+'px';
  k.setTransform(f*q,0,0,f*q,0,-top*f*q);k.translate(W/2,H/2);k.rotate(cam.r);k.translate(-W/2,-H/2);paintAll(k,collect(m=>m===n,true),true)}
let thT=0;const thumbs=()=>{clearTimeout(thT);thT=setTimeout(()=>{if(!$('pLay').hidden)for(const c of $('lays').querySelectorAll('canvas'))thumb(c,+c.dataset.n)},120)};
// 描きかけの線を、上のレイヤーの下に挟む必要があるか
function needSplit(er){const n=LI.get(act);return LS[n].op<1||LS.length>1&&strokes.some(s=>{const m=li(s);return !off(m)&&(m>n||er&&m<n)})}
function frameSplit(o){const n=LI.get(act);if(split!==live){split=live;[m=>m<n,m=>m===n,m=>m>n].forEach((f,i)=>{wipe(parts[i]);view(parts[i]);paintAll(parts[i],collect(f),i===1)})}
  wipe(lg);lg.drawImage(parts[1].canvas,0,0);view(lg);paint(lg,o);g.setTransform(1,0,0,1,0,0);g.clearRect(0,0,cv.width,cv.height);lay(g,parts[0].canvas);lay(g,lg.canvas,LS[n].op);lay(g,parts[2].canvas)}

/* ── 画面 ── */
let strokes=[],baseCam=null,cost=0,last=0,live=null,req=0,dirty=true;
function renderBase(){const t=performance.now();bg.setTransform(dpr,0,0,dpr,0,0);bg.globalCompositeOperation='source-over';bg.clearRect(0,0,W,H);extent();view(bg);
  paintAll(bg,collect(()=>true));
  baseCam=copy(cam);dirty=false;last=performance.now();cost=last-t}
const same=(a,b)=>a&&a.z===b.z&&a.r===b.r&&a.e===b.e&&a.x===b.x&&a.y===b.y;
function frame(){req=0;extent();const moved=!same(baseCam,cam);
  if(dirty||moved&&(cost<14||performance.now()-last>Math.max(160,cost*3)))renderBase();
  g.setTransform(1,0,0,1,0,0);g.globalAlpha=1;g.globalCompositeOperation='source-over';g.clearRect(0,0,cv.width,cv.height);
  if(same(baseCam,cam))g.drawImage(base,0,0);
  else{const k=P(2,cam.z-baseCam.z),dx=diff(baseCam.x,baseCam.e,cam.x,cam.e,cam.z),dy=diff(baseCam.y,baseCam.e,cam.y,cam.e,cam.z);
    view(g);g.translate(W/2+dx,H/2+dy);g.scale(k,k);g.rotate(-baseCam.r);g.drawImage(base,-W/2,-H/2,W,H);ask()}
  if(live&&live.p.length){const o=plan(prep(live),cam);if(o){if(live.sp)frameSplit(o);else{view(g);paint(g,o)}}}else split=null;
  if(tool==='select')drawSel();
  const dg=Math.round(cam.r*180/Math.PI);$('mag').textContent=mag(cam.z)+(dg?` ${dg}°`:'');$('lvl').firstChild.style.transform=`rotate(${dg}deg)`}
const ask=()=>{if(!req)req=requestAnimationFrame(frame)};
const redraw=()=>{dirty=true;ask()};
function size(){const r=cv.getBoundingClientRect();if(!r.width||!r.height)return;W=r.width;H=r.height;D=Math.hypot(W,H)/2+2;dpr=Math.min(2,devicePixelRatio||1);
  for(const c of[cv,base]){c.width=Math.round(W*dpr);c.height=Math.round(H*dpr)}redraw()}
const ro=new ResizeObserver(size);ro.observe(cv);
function mag(z){const l=Math.abs(z)*Math.LOG10E*Math.LN2;let t;
  if(l<4)t=(v=>v<9.95?String(+v.toFixed(1)):Math.round(v).toLocaleString())(P(10,l));
  else if(l<24){const k=Math.floor(l/4),v=P(10,l-4*k);t=(v<10?+v.toFixed(1):Math.round(v))+'万億兆京垓'[k-1]}
  else t='10の'+Math.floor(l)+'乗';return z<-.01&&t!=='1'?t+'分の1':t+'倍'}

/* ── カメラの移動 ── */
let fly=0;const calm=matchMedia('(prefers-reduced-motion:reduce)');
function goTo(t,ms){cancelAnimationFrame(fly);fly=0;const c0=copy(cam),b=c0.z-t.z;t=norm(copy(t));t.r=t.r||0;const dr=wrap(t.r-c0.r);
  const lo=Math.min(c0.z,t.z),px=diff(c0.x,c0.e,t.x,t.e,lo),py=diff(c0.y,c0.e,t.y,t.e,lo);
  if(calm.matches||!isFinite(px+py)){cam=t;ask();return}
  const T=ms||clamp(600+Math.abs(b)*60,700,3000),s0=performance.now();
  const step=n=>{const k=Math.min(1,(n-s0)/T),q=k*k*(3-2*k);if(k>=1){fly=0;cam=t;ask();return}
    const z=c0.z-b*q;
    if(Math.abs(b)<1e-3){cam=norm({...t,z});move(cam,px*(1-q),py*(1-q))}
    else if(b>0){const d=1-P(2,-b);cam=zoomAt(copy(c0),px/d,py/d,z-c0.z)}
    else{const u=(1-P(2,z-t.z))/(1-P(2,b));cam=norm({...t,z});move(cam,px*u,py*u)}
    cam.r=c0.r+dr*q;
    ask();fly=requestAnimationFrame(step)};fly=requestAnimationFrame(step)}
function fit(list){list=list.filter(s=>!s.er);if(!list.length)return{x:0n,y:0n,e:52,z:0,r:0};
  const r=list.reduce((a,b)=>b.z<a.z?b:a);let x0=1/0,y0=1/0,x1=-1/0,y1=-1/0;
  for(const s of list){const k=P(2,r.z-s.z),x=diff(s.x,s.e,r.x,r.e,r.z),y=diff(s.y,s.e,r.y,r.e,r.z);
    x0=Math.min(x0,x+s.b[0]*k);x1=Math.max(x1,x+s.b[2]*k);y0=Math.min(y0,y+s.b[1]*k);y1=Math.max(y1,y+s.b[3]*k)}
  const c=norm({x:r.x,y:r.y,e:r.e,z:r.z,r:0});move(c,(x0+x1)/2,(y0+y1)/2);
  c.z+=L2(Math.min(W*.9/Math.max(x1-x0,1),Math.max(120,H-240)*.95/Math.max(y1-y0,1)));norm(c);return move(c,0,30)}
function dive(){const a=strokes.filter(s=>!s.er&&shown(s));if(!a.length)return;const m=a.reduce((v,s)=>Math.max(v,s.z),-1/0),t=fit(a.filter(s=>s.z>m-.5));
  const go=()=>goTo(t,clamp((t.z-cam.z)*480,1500,40000));if(t.z-cam.z<2){cam=fit(a);ask();setTimeout(go,500)}else go()}

/* ── 保存：端末（IndexedDB）にすぐ、アカウント（db）に少し遅れて ── */
let idb=null,remote=null,uid=null,works=[],work={id:'sample',name:'見本：瞳の奥'},chunks=new Map(),cur=null,undos=[],redos=[];
const openIdb=new Promise(r=>{try{const q=indexedDB.open('mugen-canvas',1);q.onupgradeneeded=()=>q.result.createObjectStore('kv');q.onsuccess=()=>r(q.result);q.onerror=q.onblocked=()=>r(null)}catch{r(null)}});
const kv=(mode,f)=>new Promise(r=>{if(!idb)return r();try{const t=idb.transaction('kv',mode),q=f(t.objectStore('kv'));t.oncomplete=()=>r(q.result);t.onerror=t.onabort=()=>r()}catch{r()}});
const put=(k,v)=>kv('readwrite',s=>s.put(v,k)),get=k=>kv('readonly',s=>s.get(k)),drop=k=>kv('readwrite',s=>s.delete(k));
const range=p=>IDBKeyRange.bound(p,p+'\uffff'),all=p=>kv('readonly',s=>s.getAll(range(p))).then(v=>v||[]);
const enc=s=>{const p=[];let a=0,b=0;for(let i=0;i<s.p.length;i+=2){const x=Math.round(s.p[i]*32),y=Math.round(s.p[i+1]*32);p.push(x-a,y-b);a=x;b=y}
  const o={t:s.t,x:String(s.x),y:String(s.y),e:s.e,z:s.z,w:s.w,p:p.join(' ')};if(s.er)o.er=1;else{o.c=s.c;o.a=s.a}if(s.q)o.q=s.q.join(' ');if(s.l&&s.l!=='a')o.l=s.l;if(s.gr)o.g=s.gr;return o};
function dec(o){const d=String(o.p).split(' ').map(Number),p=[];let a=0,b=0;for(let i=0;i+1<d.length;i+=2){a+=d[i];b+=d[i+1];p.push(a/32,b/32)}
  const s={t:+o.t,l:/^[a-z0-9]{1,16}$/.test(o.l)?o.l:'a',gr:/^[a-z0-9]{1,16}$/.test(o.g)?o.g:'',x:BigInt(o.x),y:BigInt(o.y),e:o.e|0,z:+o.z,w:+o.w,p,er:!!o.er,c:/^#[0-9a-f]{6}$/i.test(o.c)?o.c:'#000000',a:clamp(+o.a||1,.02,1)};
  if(o.q)s.q=String(o.q).split(' ').map(Number);if(!p.length||![s.t,s.z,s.w,...p,...(s.q||[])].every(isFinite)||(s.q&&s.q.length*2!==p.length))throw 0;return prep(s)}
const decAll=l=>(l||[]).flatMap(o=>{try{return[dec(o)]}catch{return[]}});
const col=id=>remote.collection('data/users/'+uid+'/'+id+'/chunks');
const plain=c=>({id:c.id,w:c.w,s:c.s.map(s=>s.j||(s.j=enc(s)))});
const queue=new Map();let busy=false,timer=0;
function status(t){$('st').textContent=t||(remote?queue.size?'保存中…':'端末とアカウントに保存済み。別の端末で開いても続きが描けます。':'この端末のブラウザだけに保存しています。大事な作品は書き出しておいてください。')}
function saveChunk(c){c.d=1;put('c/'+c.w+'/'+c.id,{...plain(c),d:1});push('c/'+c.w+'/'+c.id,()=>c.s.length?col(c.w).doc(c.id).set(plain(c)):col(c.w).doc(c.id).delete(),()=>{c.d=0;put('c/'+c.w+'/'+c.id,{...plain(c),d:0})})}
function saveWork(w){w.d=1;const k='w/'+w.id,b=()=>({id:w.id,name:w.name,up:w.up||0,ls:cleanLS(w.ls)});put(k,{...b(),d:1});push(k,()=>remote.collection('data/users/'+uid).doc(w.id).set(b()),()=>{w.d=0;put(k,{...b(),d:0})})}
function push(k,run,ok){if(!remote){queue.set(k,{run,ok});status();return}queue.set(k,{run,ok});status();clearTimeout(timer);timer=setTimeout(flush,1500)}
async function flush(){if(!remote||busy)return;busy=true;let fail=0;
  while(queue.size&&!fail){const[k,j]=queue.entries().next().value;queue.delete(k);
    try{await j.run();if(!queue.has(k))j.ok()}catch(e){if(!queue.has(k))queue.set(k,j);fail=e?.code||'unavailable'}}
  busy=false;if(!fail)status();else if(fail==='quota_exceeded')status('アカウント側の容量がいっぱいです。この端末には保存しています。');
  else{status('アカウントに保存できていません。この端末には保存済みで、あとで再送します。');if(fail!=='invalid_argument'&&fail!=='revoked')timer=setTimeout(flush,15000)}}
function rebuild(){useLS();strokes=[...(work.id==='sample'?sample():[])];for(const c of chunks.values())strokes.push(...c.s);strokes.sort(byLayer);pickNone();redraw()}
const mk=c=>{for(const s of c.s)s.ch=c;c.n=c.s.reduce((a,s)=>a+weight(s),0);return c};
const buttons=()=>{$('undo').disabled=!undos.length;$('redo').disabled=!redos.length};
let loadNo=0;
async function open(w,fresh){const no=++loadNo;saveCam();cancelAnimationFrame(fly);fly=0;work=w;chunks=new Map();cur=null;undos=[];redos=[];live=null;act='';solo=false;buttons();rebuild();
  put('last',w.id);$('hint').hidden=w.id!=='sample';
  if(fresh){cam={x:0n,y:0n,e:52,z:0,r:0};redraw();draw();return} // 白紙はすぐ描き始められるように、待たずに位置を決める
  if(!fresh){for(const c of await all('c/'+w.id+'/'))if(no===loadNo&&!chunks.has(c.id))chunks.set(c.id,mk({id:c.id,w:w.id,s:decAll(c.s),d:c.d}));if(no!==loadNo)return;rebuild()}
  const c=await get('cam/'+w.id);if(no!==loadNo)return;if(c&&LI.has(c.l))act=c.l;cam=c?norm({x:BigInt(c.x),y:BigInt(c.y),e:c.e,z:c.z,r:c.r||0}):strokes.length?fit(strokes.filter(s=>w.id!=='sample'||s.z===0)):{x:0n,y:0n,e:52,z:0,r:0};redraw();draw();
  if(remote&&!fresh)await pull(no,!c&&!strokes.length)}
async function pull(no,refit){const w=work;try{const q=await col(w.id).get();if(no!==loadNo)return;const seen=new Set;
    for(const d of q.docs){seen.add(d.id);const l=chunks.get(d.id);if(l&&(l.d||l===cur))continue;const v=d.data(),c=mk({id:d.id,w:w.id,s:decAll(v.s),d:0});chunks.set(d.id,c);put('c/'+w.id+'/'+d.id,{...v,d:0})}
    if(!q.metadata.fromCache)for(const[id,c]of chunks)if(!seen.has(id)&&!c.d&&c!==cur){chunks.delete(id);drop('c/'+w.id+'/'+id)}
    for(const c of chunks.values())if(c.d)saveChunk(c);
    const ok=u=>[...u.add,...u.del].every(s=>chunks.get(s.ch.id)===s.ch);undos=undos.filter(ok);redos=redos.filter(ok);buttons();rebuild();if(refit&&strokes.length){cam=fit(strokes);ask()}}catch{}}
function saveCam(){if(baseCam)put('cam/'+work.id,{x:String(cam.x),y:String(cam.y),e:cam.e,z:cam.z,r:cam.r,l:act})}
let camT=0;const camSoon=()=>{if(!$('pLay').hidden)thumbs();clearTimeout(camT);camT=setTimeout(saveCam,600)};
addEventListener('pagehide',()=>{saveCam();flush()});document.addEventListener('visibilitychange',()=>{if(document.hidden){saveCam();flush()}});
const weight=s=>(s.j||(s.j=enc(s))).p.length+(s.j.q?.length||0)+160;
// すべての編集は「del を消して add を足す」。取り消しはその逆
function alloc(s){if(!cur||cur.n+weight(s)>90000){cur={id:'c'+Date.now().toString(36)+Math.random().toString(36).slice(2,7),w:work.id,s:[],n:0,d:1};chunks.set(cur.id,cur)}
  s.ch=cur;cur.n+=weight(s);return s}
function change(del,add){const D=new Set(del),cs=new Set;for(const s of del)cs.add(s.ch);if(del.length){strokes=strokes.filter(s=>!D.has(s));for(const c of cs)c.s=c.s.filter(s=>!D.has(s))}
  for(const s of add){cs.add(s.ch);s.ch.s.push(s);strokes.push(s)}strokes.sort(byLayer);
  for(const c of cs){c.n=c.s.reduce((a,s)=>a+weight(s),0);saveChunk(c)}touch()}
function edit(del,add,ls){const u={del,add};if(ls){u.lb=LS;u.la=ls;work.ls=ls;useLS()}change(del,add);undos.push(u);redos=[];buttons()}
function touch(){if(work.id!=='sample'){work.up=Date.now();if(!works.includes(work))works.unshift(work);saveWork(work)}}
function step(from,to,back){const u=from.pop();if(!u)return;G=null;if(u.la){const h=new Map(LS.map(l=>[l.id,l]));work.ls=(back?u.lb:u.la).map(l=>h.get(l.id)||l);useLS()}change(back?u.add:u.del,back?u.del:u.add);to.push(u);sel=new Set(tool==='select'?back?u.del:u.add:[]);selUi();buttons();redraw();if(!$('pLay').hidden)drawLay()}
const undo=()=>step(undos,redos,true),redo=()=>step(redos,undos,false);

/* ── 選んで動かす（Inkpad風：二本指で拡大縮小と回転） ── */
let sel=new Set,G=null,lasso=null;const BL='#2b6fd6';
function pickNone(){sel=new Set;G=null;lasso=null;selUi()}
function selUi(){$('selbar').hidden=tool!=='select';const n=sel.size;$('selmsg').textContent=n?'二本指で拡大・縮小・回転、一本指で移動':'線をタップするか、囲んで選びます';for(const i of['dup','front','rm','done'])$(i).hidden=!n;$('grp').hidden=n<2;$('grp').textContent=one()?'ばらす':'まとめる';opUi()}
function opUi(){const s=tool==='select'&&[...sel].find(s=>!s.er),a=s?s.a:T[tool].a,v=Math.round((1-a)*100);$('op').disabled=tool==='eraser'||tool==='hand'||tool==='select'&&!s;$('op').value=v;$('opv').textContent=v+'%'}
const pos=s=>[diff(s.x,s.e,cam.x,cam.e,cam.z),diff(s.y,s.e,cam.y,cam.e,cam.z),P(2,cam.z-s.z)]; // 中心からの位置と倍率
function bounds(){let l=[...sel];if(l.some(s=>!s.er))l=l.filter(s=>!s.er);if(!l.length)return null;let b=[1/0,1/0,-1/0,-1/0];
  const c=Math.cos(cam.r),n=Math.sin(cam.r);for(const s of l){const[x,y,f]=pos(s),q=s.p,w=s.r*f;for(let i=0;i<q.length;i+=2){const u=x+q[i]*f,v=y+q[i+1]*f,X=u*c-v*n,Y=u*n+v*c;if(X-w<b[0])b[0]=X-w;if(X+w>b[2])b[2]=X+w;if(Y-w<b[1])b[1]=Y-w;if(Y+w>b[3])b[3]=Y+w}}return[b[0]-12,b[1]-12,b[2]+12,b[3]+12]}
function morph(s,Q,k,a,Q2){ // Q を Q2 へ運びながら k 倍・a 回転
  const m=Math.max(s.e,Q.e,Q2.e)+2,dx=shl(s.x,m-s.e)-shl(Q.x,m-Q.e),dy=shl(s.y,m-s.e)-shl(Q.y,m-Q.e),A=big(k*Math.cos(a)*P(2,60)),B=big(k*Math.sin(a)*P(2,60)),z=s.z-L2(k),e=E(z);
  const o={...s,j:null,z,e,x:shl((A*dx-B*dy>>60n)+shl(Q2.x,m-Q2.e),e-m),y:shl((B*dx+A*dy>>60n)+shl(Q2.y,m-Q2.e),e-m)};
  if(a){const c=Math.cos(a),n=Math.sin(a),p=s.p,q=new Array(p.length);for(let i=0;i<p.length;i+=2){q[i]=p[i]*c-p[i+1]*n;q[i+1]=p[i]*n+p[i+1]*c}o.p=q;prep(o)}return o}
function grab(Q){const m=new Map(strokes.map((s,i)=>[s,i]));G={list:[...sel].map(s=>[s,m.get(s)]).filter(v=>v[1]!==undefined),Q,Q2:Q,k:1,a:0,box:bounds(),on:0}}
function apply(k,a,Q2){Object.assign(G,{k,a,Q2,on:1});for(const[s,i]of G.list)strokes[i]=morph(s,G.Q,k,a,Q2);redraw()}
function drop1(){const v=G;G=null;if(!v)return;for(const[s,i]of v.list)strokes[i]=s;if(!v.on)return;
  const del=v.list.map(l=>l[0]),add=del.map(s=>remake(morph(s,v.Q,v.k,v.a,v.Q2),{},s.ch));edit(del,add);sel=new Set(add);redraw()}
// グループ：同じ札 gr を持つ線は、1本選ぶと全部選ばれる
const newId=()=>'g'+Date.now().toString(36)+Math.random().toString(36).slice(2,5);
function one(){const l=[...sel];return l.length>1&&l[0].gr&&l.every(s=>s.gr===l[0].gr)}
function whole(l){const k=new Set(l.map(s=>s.gr).filter(Boolean));return new Set(k.size?[...l,...strokes.filter(s=>s.ch&&k.has(s.gr)&&shown(s)&&free(s))]:l)}
$('grp').onclick=()=>{const u=one(),gr=u?'':newId(),d=[...sel],l=d.map(s=>remake(s,{gr},s.ch));edit(d,l);sel=new Set(l);selUi();redraw();toast(u?'ばらしました':'まとめました。次から1回のタップで選べます')};
const remake=(s,o,ch)=>{const n=dec(enc({...s,...o,j:null}));if(ch)n.ch=ch;return n};
const nt=()=>tick=Math.max(tick+1,Date.now());
function hit(x,y){const[u,v]=rot(x-W/2,y-H/2);let own=null,other=false;
  for(let i=strokes.length-1;i>=0&&!own;i--){const s=strokes[i];if(s.er||!shown(s)||s.ch&&!free(s))continue;const[a,b,f]=pos(s);if(!(f<1e12)||u<a+s.b[0]*f-16||u>a+s.b[2]*f+16||v<b+s.b[1]*f-16||v>b+s.b[3]*f+16)continue;
    const idx=[];for(let j=0;j<s.Q.length;j+=9)idx.push(j);const d=sdf(s.Q,idx,(u-a)/f,(v-b)/f)*f;if(d<(s.ch?14:0)){if(s.ch)own=s;else{other=true;break}}}
  return{own,other}}
function inLasso(l){const q=l.map(([x,y])=>rot(x-W/2,y-H/2)),ins=(x,y)=>{let c=false;for(let i=0,j=q.length-1;i<q.length;j=i++){const[a,b]=q[i],[d,e]=q[j];if(b>y!==e>y&&x<(d-a)*(y-b)/(e-b)+a)c=!c}return c};
  return strokes.filter(s=>{if(!s.ch||!shown(s)||!free(s))return false;const[x,y,f]=pos(s);if(!isFinite(x+y+f))return false;let n=0;for(let i=0;i<s.p.length;i+=2)n+=ins(x+s.p[i]*f,y+s.p[i+1]*f);return n*2>=s.p.length/2})}
const corner=()=>{const b=bounds();return b&&[b[2],b[3]]};
function drawSel(){view(g);g.globalAlpha=1;g.globalCompositeOperation='source-over';g.strokeStyle=BL;g.lineWidth=1.5;g.lineCap=g.lineJoin='round';
  const now=G?G.list.map(l=>strokes[l[1]]):[...sel];let n=0;
  for(const s of now){if(s.er||++n>150)continue;const[x,y,f]=pos(s);if(f>300||f<.01)continue;const X=v=>x+v*f+W/2,Y=v=>y+v*f+H/2,Q=s.Q;g.beginPath();g.moveTo(X(Q[0]),Y(Q[1]));for(let i=0;i<Q.length;i+=9)g.quadraticCurveTo(X(Q[i+3]),Y(Q[i+4]),X(Q[i+6]),Y(Q[i+7]));g.stroke()}
  const b=G?G.box:bounds();if(b){let c=[[b[0],b[1]],[b[2],b[1]],[b[2],b[3]],[b[0],b[3]]];
    if(G){const a=(q)=>rot(diff(q.x,q.e,cam.x,cam.e,cam.z),diff(q.y,q.e,cam.y,cam.e,cam.z),cam.r),q=a(G.Q),p=a(G.Q2);c=c.map(([x,y])=>{const v=rot(x-q[0],y-q[1],G.a);return[p[0]+v[0]*G.k,p[1]+v[1]*G.k]})}
    g.setTransform(dpr,0,0,dpr,0,0);g.beginPath();c.forEach(([x,y])=>g.lineTo(x+W/2,y+H/2));g.closePath();g.setLineDash([6,5]);g.stroke();g.setLineDash([]);
    const[x,y]=c[2];g.beginPath();g.arc(x+W/2,y+H/2,11,0,7);g.fillStyle='#fff';g.fill();g.lineWidth=3;g.stroke()}
  if(lasso){g.setTransform(dpr,0,0,dpr,0,0);g.lineWidth=2;g.setLineDash([6,5]);g.beginPath();lasso.forEach(p=>g.lineTo(...p));g.stroke();g.setLineDash([])}}
$('dup').onclick=()=>{const q=copy(cam),p=move(copy(cam),...rot(28,28)),ids=new Map,ng=v=>v&&(ids.get(v)||(ids.set(v,newId()),ids.get(v))),l=[...sel].sort((a,b)=>a.t-b.t).map(s=>alloc(remake(morph(s,q,1,0,p),{t:nt(),gr:ng(s.gr)})));edit([],l);sel=new Set(l);redraw()};
$('front').onclick=()=>{const d=[...sel].sort((a,b)=>a.t-b.t),l=d.map(s=>remake(s,{t:nt()},s.ch));edit(d,l);sel=new Set(l);redraw()};
const rmSel=()=>{if(!sel.size)return;edit([...sel],[]);pickNone();redraw()};$('rm').onclick=rmSel;$('done').onclick=()=>{pickNone();ask()};
function paintSel(v){const d=[...sel].filter(s=>!s.er&&Object.keys(v).some(k=>s[k]!==v[k]));if(!d.length)return;if(v.c)used(v.c);const l=d.map(s=>remake(s,v,s.ch)),k=new Set(d);edit(d,l);sel=new Set([...[...sel].filter(s=>!k.has(s)),...l]);redraw()}

/* ── 道具 ── */
const T={pen:{w:6,a:1},brush:{w:18,a:1},marker:{w:30,a:.35},eraser:{w:36,a:1},select:{w:6,a:1},hand:{w:6,a:1}};let tool='pen',color='#1b1c20',picking=false;
const COL=['#1b1c20','#6b6e78','#b9bcc4','#ffffff','#7a4a2b','#c98a55','#f2c9a1','#f7e6c8','#d8262c','#f0662b','#f8b51e','#fbe44d','#3f9b46','#8cc84b','#1aa6a0','#8adbe0','#1e4fa3','#3d8ee0','#a7d0f5','#5a3a9a','#a06ad0','#e0529c','#f6a8c4','#101c42'];
$('sw').innerHTML=COL.map(c=>`<button data-c="${c}" aria-label="色 ${c}"><i style="background:${c}"></i></button>`).join('');
const toPx=v=>Math.round(P(2,v/100*8.3)*10)/10,fromPx=p=>L2(p)/8.3*100;
function ui(){document.querySelectorAll('#tools [data-t]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.t===tool));
  document.querySelectorAll('#sw button,#rec button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.c===color));
  const t=T[tool];$('size').value=fromPx(t.w);$('szv').textContent=(t.w<10?t.w:Math.round(t.w))+' px';
  $('size').disabled=tool==='select'||tool==='hand';selUi();$('swatch').firstChild.style.background=color;pickUi();
  try{localStorage.setItem('mugen-ui',JSON.stringify({T,tool,color}))}catch{}}
try{const u=JSON.parse(localStorage.getItem('mugen-ui'));if(u){for(const k in T)if(u.T?.[k])Object.assign(T[k],u.T[k]);if(T[u.tool])tool=u.tool;if(/^#[0-9a-f]{6}$/i.test(u.color))color=u.color}}catch{}
// 色の選択：hsv = 色あい(0-360)・鮮やかさ・明るさ
let hsv=[0,0,0];
// 最近使った色：実際に描くか塗り替えた色だけを、新しい順に5つ
let recent=[];try{const v=JSON.parse(localStorage.getItem('mugen-recent'));if(Array.isArray(v))recent=v.filter(c=>/^#[0-9a-f]{6}$/i.test(c)).slice(0,5)}catch{}
function drawRec(){$('rec').innerHTML=[0,1,2,3,4].map(i=>{const c=recent[i];return c?`<button data-c="${c}" aria-label="最近使った色 ${c}" aria-pressed="${c===color}"><i style="background:${c}"></i></button>`:'<button disabled aria-label="まだ色がありません"><i></i></button>'}).join('')}
function used(c){if(recent[0]===c)return;recent=[c,...recent.filter(v=>v!==c)].slice(0,5);try{localStorage.setItem('mugen-recent',JSON.stringify(recent))}catch{}drawRec()}
drawRec();
function toHex([h,s,v]){const f=n=>{const k=(n+h/60)%6;return Math.round(255*(v-v*s*Math.max(0,Math.min(k,4-k,1)))).toString(16).padStart(2,'0')};return'#'+f(5)+f(3)+f(1)}
function toHsv(c){const[r,g,b]=[1,3,5].map(i=>parseInt(c.slice(i,i+2),16)/255),v=Math.max(r,g,b),d=v-Math.min(r,g,b);
  return[d?60*(v===r?((g-b)/d+6)%6:v===g?(b-r)/d+2:(r-g)/d+4):hsv[0],v?d/v:0,v]}
function pickUi(){if(toHex(hsv)!==color)hsv=toHsv(color);const[h,s,v]=hsv,k=$('sv').firstChild;$('sv').style.setProperty('--h',`hsl(${h} 100% 50%)`);k.style.left=s*100+'%';k.style.top=(1-v)*100+'%';k.style.background=$('now').style.background=color;$('hue').value=h;$('hue').style.setProperty('--hc',`hsl(${h} 100% 50%)`)}
const setHsv=(v,end)=>{hsv=v;const c=toHex(v);if(end)setColor(c);else{color=c;ui()}};
{const b=$('sv');let on=false;const at=(e,end)=>{const r=b.getBoundingClientRect();setHsv([hsv[0],clamp((e.clientX-r.left)/r.width,0,1),1-clamp((e.clientY-r.top)/r.height,0,1)],end)};
  b.onpointerdown=e=>{on=true;b.setPointerCapture(e.pointerId);at(e)};b.onpointermove=e=>{if(on)at(e)};b.onpointerup=e=>{if(on){on=false;at(e,true)}};b.onpointercancel=()=>{if(on){on=false;setHsv(hsv,true)}};
  b.onkeydown=e=>{const d={ArrowLeft:[-.05,0],ArrowRight:[.05,0],ArrowUp:[0,.05],ArrowDown:[0,-.05]}[e.key];if(d){e.preventDefault();setHsv([hsv[0],clamp(hsv[1]+d[0],0,1),clamp(hsv[2]+d[1],0,1)],true)}}}
// 黒・白・灰色のまま色あいを動かしたら、色が見えるように鮮やかにする
$('hue').oninput=e=>{let[,s,v]=hsv;if(s<.05||v<.15){s=.8;v=.9}setHsv([+e.target.value,s,v])};$('hue').onchange=()=>setHsv(hsv,true);
const setColor=c=>{color=c;if(tool==='select'&&sel.size)paintSel({c});else if(tool==='eraser'||tool==='select'||tool==='hand')tool='pen';ui();ask()};
$('tools').onclick=e=>{const b=e.target.closest('[data-t]');if(b){setTool(b.dataset.t)}};
function setTool(t){if(t!==tool)pickNone();tool=t;picking=false;if(t==='select')$('hint').hidden=true;ui();ask();cursor()}
$('sw').onclick=$('rec').onclick=e=>{const b=e.target.closest('button');if(b?.dataset.c)setColor(b.dataset.c)};
// 太さの丸：マウスなら今いる位置に、指なら画面の中央に出す
let ringT=0,ms=null,sizing=false;
function ring(x,y){const r=$('ring'),w=T[tool].w;r.hidden=false;r.className=tool+(mode==='draw'?' down':'');r.style.setProperty('--c',color);r.style.setProperty('--a',T[tool].a);r.style.width=r.style.height=w+3+'px';r.style.left=x;r.style.top=y}
function cursor(){if(sizing)return;const ok=ms&&ms.on&&tool!=='select'&&tool!=='hand'&&!picking&&!space&&(mode===''||mode==='draw');cv.style.cursor=ok?'none':tool==='select'?'default':tool==='hand'||mode==='pan'||space?(mode==='pan'?'grabbing':'grab'):'';if(ok){clearTimeout(ringT);ringT=0;ring(ms.x+'px',ms.y+'px')}else if(!ringT)$('ring').hidden=true}
addEventListener('pointermove',e=>{ms=e.pointerType==='touch'?null:{x:e.clientX,y:e.clientY,on:e.target===cv,b:e.buttons};if(sizing&&ms&&ms.b)ring(ms.x+'px',ms.y+'px');else cursor()},{capture:true,passive:true});
addEventListener('pointerdown',e=>{if(e.pointerType==='touch')ms=null;else if(ms)ms.b=e.buttons;cursor()},true);for(const n of['pointerdown','pointerup','pointercancel'])addEventListener(n,()=>cursor());
document.documentElement.addEventListener('pointerleave',()=>{ms=null;cursor()});
$('size').oninput=e=>{sizing=true;T[tool].w=toPx(+e.target.value);ui();if(ms&&ms.b)ring(ms.x+'px',ms.y+'px');else ring('50%','45%');clearTimeout(ringT);ringT=setTimeout(()=>{ringT=0;sizing=false;cursor()},700)};
$('op').oninput=e=>{if(tool==='select'){$('opv').textContent=e.target.value+'%';return}T[tool].a=(100-e.target.value)/100;ui()};$('op').onchange=e=>{if(tool==='select')paintSel({a:(100-e.target.value)/100})};
$('colOk').onclick=()=>pop();$('pick').onclick=()=>{picking=true;pop();toast('拾いたい色に触れてください')};
const pops=['pMag','pCol','pWorks','pOps','pLay','pSave'];function pop(id){for(const p of pops)$(p).hidden=p!==id||!$(p).hidden}
$('mag').onclick=()=>pop('pMag');$('swatch').onclick=()=>pop('pCol');$('bWorks').onclick=()=>{draw();pop('pWorks')};
const ic=d=>`<svg viewBox="0 0 24 24"><path d="${d}"/></svg>`,EYE='M2 12s4-7 10-7 10 7 10 7-4 7-10 7S2 12 2 12zM12 9a3 3 0 1 0 0 6 3 3 0 0 0 0-6';
function drawLay(){const box=$('lays');box.textContent='';$('addLay').disabled=LS.length>=20;const n=[...sel].filter(s=>s.l!==act).length;$('mvSel').hidden=!n;{const l=LS[LI.get(act)],v=Math.round((1-l.op)*100);$('mvSel').disabled=!!l.lock;$('lkLay').setAttribute('aria-pressed',!!l.lock);$('lkLay').textContent=l.lock?'ロック中':'ロック';$('soLay').setAttribute('aria-pressed',solo);$('soLay').disabled=LS.length<2;$('lop').value=v;$('lopv').textContent=v+'%'}
  for(let i=LS.length-1;i>=0;i--){const l=LS[i],on=l.id===act,d=document.createElement('div');if(on)d.className='on';
    const b=(html,label,f,off)=>{const e=document.createElement('button');e.innerHTML=html;e.setAttribute('aria-label',l.name+'：'+label);e.disabled=!!off;e.onclick=f;d.append(e);return e};
    b(ic(l.hide?EYE+'M4 20 20 4':EYE),l.hide?'表示する':'隠す',()=>{work.ls=LS.map(v=>v===l?{...v,hide:v.hide?0:1}:v);useLS();touch();pickNone();redraw();drawLay()}).className=l.hide?'off':'';
    {const e=b('<canvas></canvas>','このレイヤーに描く',()=>{act=l.id;saveCam();if(solo){pickNone();redraw()}drawLay()}),c=e.firstChild;e.className='th';c.dataset.n=i;c.style.opacity=l.hide?.4:1;thumb(c,i)}
    if(on){const e=document.createElement('input');e.type='text';e.maxLength=20;e.value=l.name;e.setAttribute('aria-label','レイヤーの名前');e.onchange=()=>{work.ls=LS.map(v=>v.id===l.id?{...v,name:e.value.trim()||l.name}:v);useLS();touch();drawLay()};d.append(e)}
    else{const e=b('','このレイヤーに描く',()=>{act=l.id;saveCam();if(solo){pickNone();redraw()}drawLay()});if(l.lock)e.innerHTML='<svg class="lk" viewBox="0 0 24 24"><path d="M6 11h12v9H6zM8 11V7a4 4 0 0 1 8 0v4"/></svg>';e.append(l.name);e.className='nm'+(l.hide?' off':'')}
    const go=k=>()=>{const v=[...LS];[v[i],v[i+k]]=[v[i+k],v[i]];edit([],[],v);redraw();drawLay()};
    b(ic('m6 15 6-6 6 6'),'上へ',go(1),i===LS.length-1);b(ic('m6 9 6 6 6-6'),'下へ',go(-1),!i);
    b(ic('M5 7h14M10 7V4h4v3M7 7l1 13h8l1-13'),'削除',()=>{const own=strokes.filter(s=>s.ch&&LI.get(s.l)===i||s.ch&&!LI.has(s.l)&&!i);if(on)act=LS[i?i-1:1].id;edit(own,[],LS.filter(v=>v!==l));pickNone();redraw();drawLay();toast('レイヤーを消しました。取り消しで戻せます')},LS.length<2||l.lock);
    box.append(d)}}
$('bLay').onclick=()=>{if(work.id==='sample')return toast('見本ではレイヤーを使えません。「新しい白紙」で使えます');drawLay();pop('pLay')};
$('addLay').onclick=()=>{let n=LS.length+1;while(LS.some(l=>l.name==='レイヤー'+n))n++;const id='l'+Date.now().toString(36)+Math.random().toString(36).slice(2,4),v=[...LS];v.splice(LI.get(act)+1,0,{id,name:'レイヤー'+n,hide:0,lock:0,op:1});edit([],[],v);act=id;saveCam();redraw();drawLay()};
const setLay=(o,end)=>{work.ls=LS.map(v=>v.id===act?{...v,...o}:v);useLS();redraw();if(end){touch();drawLay()}};
$('lkLay').onclick=()=>{pickNone();setLay({lock:LS[LI.get(act)].lock?0:1},true)};$('soLay').onclick=()=>{solo=!solo;pickNone();redraw();drawLay()};
$('lop').oninput=e=>{$('lopv').textContent=e.target.value+'%';setLay({op:(100-e.target.value)/100})};$('lop').onchange=()=>setLay({},true);
$('mvSel').onclick=()=>{const d=[...sel].filter(s=>s.l!==act),k=new Set(d),l=d.map(s=>remake(s,{l:act},s.ch));edit(d,l);sel=new Set([...[...sel].filter(s=>!k.has(s)),...l]);redraw();drawLay();toast('選んだ線を移しました')};
function opsUi(){for(const e of document.querySelectorAll('[data-o]'))if(e.type==='checkbox')e.checked=O[e.dataset.o];else e.value=O[e.dataset.o]}
const opsSave=()=>{try{localStorage.setItem('mugen-ops',JSON.stringify(O))}catch{}opsUi()};
$('pOps').onchange=e=>{const k=e.target.dataset.o;if(k){O[k]=e.target.type==='checkbox'?e.target.checked:e.target.value;opsSave()}};
$('ops').onclick=()=>{opsUi();pop('pOps');$('pOps').scrollTop=0};$('opDone').onclick=()=>pop();$('opReset').onclick=()=>{Object.assign(O,O0);opsSave();toast('最初の設定に戻しました')};
$('undo').onclick=undo;$('redo').onclick=redo;
$('mAll').onclick=()=>{pop();goTo(fit(strokes.filter(shown)))};$('mLast').onclick=()=>{pop();const s=strokes.filter(s=>!s.er&&shown(s)).reduce((a,b)=>a&&a.t>b.t?a:b,null);if(s)goTo(fit([s]))};
$('mDive').onclick=()=>{pop();dive()};$('mOne').onclick=()=>{pop();goTo({...cam,z:0})};
$('hDive').onclick=()=>{$('hint').hidden=true;dive()};$('hNew').onclick=()=>fresh();
let toastT=0;function toast(t){$('toast').textContent=t;$('toast').hidden=false;clearTimeout(toastT);toastT=setTimeout(()=>$('toast').hidden=true,2600)}

/* ── 作品 ── */
function draw(){$('nm').value=work.name;$('nm').disabled=work.id==='sample';status();works.sort((a,b)=>(b.up||0)-(a.up||0));const l=$('list');l.textContent='';
  for(const w of[...works,...(works.includes(work)||work.id==='sample'?[]:[work]),{id:'sample',name:'見本：瞳の奥'}]){const r=document.createElement('div'),b=document.createElement('button');b.className='wk';b.textContent=w.name||'無題';b.setAttribute('aria-current',w.id===work.id);b.onclick=()=>{pop();if(w.id!==work.id)open(w)};r.append(b);
    if(w.id!=='sample'){const d=document.createElement('button');d.className='del';d.textContent='削除';d.onclick=()=>{if(!d.classList.contains('sure')){d.classList.add('sure');d.textContent='本当に削除';setTimeout(()=>{d.classList.remove('sure');d.textContent='削除'},3000)}else remove(w)};r.append(d)}l.append(r)}}
function fresh(name){const d=new Date();pop();return open({id:'w'+Date.now().toString(36)+Math.random().toString(36).slice(2,5),name:name||`${d.getMonth()+1}月${d.getDate()}日の絵`,up:Date.now()},true)}
async function remove(w){works=works.filter(x=>x!==w);for(const k of[...queue.keys()])if(k==='w/'+w.id||k.startsWith('c/'+w.id+'/'))queue.delete(k);
  await kv('readwrite',s=>s.delete(range('c/'+w.id+'/')));await drop('w/'+w.id);await drop('cam/'+w.id);
  {push('w/'+w.id,async()=>{const q=await col(w.id).get();for(const d of q.docs)await col(w.id).doc(d.id).delete();await remote.collection('data/users/'+uid).doc(w.id).delete()},()=>{})}
  if(w.id===work.id)await open(works[0]||{id:'sample',name:'見本：瞳の奥'});draw()}
$('nw').onclick=()=>fresh();$('nm').onchange=e=>{work.name=e.target.value.trim()||'無題';touch();draw()};
let dl=null;
// 保存：使える方法は環境で違う。claude＝claude.aiの保存、pick＝場所を選ぶ窓、share＝iPhone・iPadの共有メニュー、link＝ふつうのダウンロード
const ios=/iP(hone|ad|od)/.test(navigator.userAgent)||/Mac/.test(navigator.userAgent)&&navigator.maxTouchPoints>1;let job=null;
function way(f){if(self.claude?.use)return'claude';if(self.showSaveFilePicker&&self.top===self)return'pick';try{if(ios&&navigator.canShare?.({files:[f]}))return'share'}catch{}return'link'}
const NOTE={claude:'保存先は、ブラウザのダウンロード設定に従います。',pick:'次の画面で、保存するフォルダを選べます。',share:'次のメニューで、ほかのアプリに送るか、「“ファイル”に保存」を選べます。',link:'保存先は、ブラウザのダウンロード設定に従います。'};
function askSave(title,ext,blob){const w=way(new File([blob],'a'+ext,{type:blob.type}));job={ext,blob,w};$('sfTitle').textContent=title;$('sfExt').textContent=ext;$('sfName').value=fname()||'無題';$('sfNote').textContent=NOTE[w];$('sfGo').textContent=w==='share'?'共有・保存':w==='pick'?'場所を選ぶ':'保存する';pop('pSave');if(!ios){$('sfName').focus();$('sfName').select()}}
const fname=(v=work.name)=>(v||'').replace(/[^\p{L}\p{N}\p{M} ._()（）・ー-]/gu,'').replace(/^[. ]+|[. ]+$/g,'');
async function doSave(){if(!job)return;const{ext,blob,w}=job;let n=fname($('sfName').value);if(n.toLowerCase().endsWith(ext))n=fname(n.slice(0,-ext.length));if(!n){$('sfName').focus();return toast('ファイルの名前を入れてください')}n+=ext;
  const link=()=>{const l=document.createElement('a');l.href=URL.createObjectURL(blob);l.download=n;l.click();setTimeout(()=>URL.revokeObjectURL(l.href),9000)};
  try{if(w==='claude'){if(!dl)return toast('この画面では保存できません。claude.aiで開いてください');await dl.save({filename:n,data:ext==='.json'?await blob.text():blob})}
    else if(w==='pick'){const h=await showSaveFilePicker({id:'mugen',suggestedName:n,types:[{description:ext==='.png'?'PNG画像':'無限キャンバスの作品',accept:{[blob.type]:[ext]}}]}),o=await h.createWritable();await o.write(blob);await o.close();n=h.name}
    else if(w==='share')await navigator.share({files:[new File([blob],n,{type:blob.type})]});
    else link();
    job=null;$('pSave').hidden=true;toast(w==='share'?'共有メニューに渡しました':`「${n}」を保存しました`)}
  catch(e){if(e?.name==='AbortError'||e?.code==='declined')return;toast('保存できませんでした。もう一度お試しください')}}
$('sfGo').onclick=doSave;$('sfNo').onclick=()=>{job=null;pop()};$('sfName').onkeydown=e=>{if(e.key==='Enter'&&!e.isComposing&&e.keyCode!==229){e.preventDefault();doSave()}else if(e.key==='Escape'&&!e.isComposing){job=null;pop()}};
$('png').onclick=()=>{frame();const c=document.createElement('canvas');c.width=cv.width;c.height=cv.height;const k=c.getContext('2d');k.fillStyle='#fff';k.fillRect(0,0,c.width,c.height);k.drawImage(base,0,0);c.toBlob(b=>b?askSave('画像で保存','.png',b):toast('画像を作れませんでした'),'image/png')};
$('exp').onclick=()=>askSave('作品を書き出す','.json',new Blob([JSON.stringify({app:'mugen-canvas',v:1,name:work.name,layers:LS,strokes:strokes.map(s=>s.j||(s.j=enc(s)))})],{type:'application/json'}));
$('imp').onclick=()=>$('fi').click();
$('fi').onchange=async e=>{const f=e.target.files[0];e.target.value='';if(!f)return;let o,l;try{o=JSON.parse(await f.text());if(o.app!=='mugen-canvas')throw 0;l=decAll(o.strokes)}catch{return toast('この作品ファイルは読み込めませんでした')}
  await fresh(String(o.name||'読み込んだ作品').slice(0,40));work.ls=cleanLS(o.layers);let c=null;
  for(const s of l){if(!c||c.n+weight(s)>90000){c={id:'i'+Date.now().toString(36)+Math.random().toString(36).slice(2,8),w:work.id,s:[],n:0,d:1};chunks.set(c.id,c)}c.s.push(s);s.ch=c;c.n+=weight(s)}
  for(const k of chunks.values())saveChunk(k);touch();rebuild();cam=fit(strokes);ask();draw()};

/* ── 指・ペン・マウス ── */
const ptr=new Map();let mode='',pen=false,space=false,tap=null,lx=0,ly=0,lt=0,lw=0,tick=0;
const xy=e=>{const r=cv.getBoundingClientRect();return[e.clientX-r.left,e.clientY-r.top]};
function begin(e){const[x,y]=xy(e),t=T[tool],o=at(x,y);nt();
  live={t:tick,l:act,sp:needSplit(tool==='eraser'),x:o.x,y:o.y,e:o.e,z:cam.z,w:t.w,c:color,a:t.a,er:tool==='eraser',p:[0,0],q:null,ox:x,oy:y,ex:x,ey:y,far:0};lx=ly=0;lt=e.timeStamp;lw=e.pointerType==='pen'?15+85*e.pressure:30;if(tool==='brush')live.q=[Math.round(lw)];hold(x,y);ask()}
// 引いて止めた線を直線・円・四角に整える。形は画面の向きに合わせ、そのまま動かすと長さや大きさを変えられる
let holdT=0,hx=0,hy=0;
function hold(x,y){clearTimeout(holdT);hx=x;hy=y;const s=live;if(O.shape&&s&&!s.er)holdT=setTimeout(()=>{if(live===s&&mode==='draw'&&!s.sh&&fitShape(s)){shapeTo(s,s.ex-s.ox,s.ey-s.oy);ask()}},500)}
function fitShape(s){const P2=[];for(let i=0;i<s.p.length;i+=2)P2.push(rot(s.p[i],s.p[i+1],cam.r));P2.push([s.ex-s.ox,s.ey-s.oy]);
  const n=P2.length,a=P2[0],b=P2[n-1],c=Math.hypot(b[0]-a[0],b[1]-a[1]);let L=0,dev=0,x0=1/0,y0=1/0,x1=-1/0,y1=-1/0;
  P2.forEach(([x,y],i)=>{if(i)L+=Math.hypot(x-P2[i-1][0],y-P2[i-1][1]);if(c)dev=Math.max(dev,Math.abs((b[0]-a[0])*(y-a[1])-(b[1]-a[1])*(x-a[0]))/c);x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y)});
  if(L<40)return false;if(c>L*.85&&dev<Math.max(6,c*.09)){s.sh={k:'line'};s.q=null;return true}
  const w=x1-x0,h=y1-y0;if(c>L*.22||n<6||Math.min(w,h)<16)return false;
  const cx=(x0+x1)/2,cy=(y0+y1)/2;let rx=w/2,ry=h/2,e1=0,e2=0;for(const[x,y]of P2){e1+=Math.abs(Math.hypot((x-cx)/rx,(y-cy)/ry)-1);e2+=Math.min(x-x0,x1-x,y-y0,y1-y)/Math.min(rx,ry)}
  e1/=n;e2/=n;if(Math.min(e1,e2)>.14)return false;if(rx/ry>.82&&rx/ry<1.22)rx=ry=(rx+ry)/2;
  s.sh={k:e1<=e2?'oval':'rect',cx,cy,rx,ry,d:Math.max(12,Math.hypot(b[0]-cx,b[1]-cy))};s.q=null;return true}
function shapeTo(s,x,y){const h=s.sh,o=[];
  if(h.k==='line'){const d=Math.hypot(x,y);let a=Math.atan2(y,x);const q=Math.PI/4,m=Math.round(a/q)*q;if(O.snap&&Math.abs(a-m)<.07)a=m;o.push([0,0],[Math.cos(a)*d,Math.sin(a)*d])}
  else{const f=clamp(Math.hypot(x-h.cx,y-h.cy)/h.d,.1,20),X=h.rx*f,Y=h.ry*f;
    if(h.k==='oval')for(let i=0;i<=48;i++){const t=i/48*2*Math.PI-Math.PI/2;o.push([h.cx+Math.cos(t)*X,h.cy+Math.sin(t)*Y])}
    else{const c=[[-X,-Y],[X,-Y],[X,Y],[-X,Y]].map(v=>[h.cx+v[0],h.cy+v[1]]);o.push(c[0],c[1],c[1],c[2],c[2],c[3],c[3],c[0])}}
  s.p=o.flatMap(v=>rot(v[0],v[1]))}
function extend(e,end){const s=live,[a,b]=end===2?[s.ex,s.ey]:xy(e);s.ex=a;s.ey=b;s.far=Math.max(s.far,Math.hypot(a-s.ox,b-s.oy));if(s.sh)return shapeTo(s,a-s.ox,b-s.oy);const[x,y]=rot(a-s.ox,b-s.oy),k=end?1:[.95,.65,.38,.18][O.smooth],nx=lx+(x-lx)*k,ny=ly+(y-ly)*k,d=Math.hypot(nx-lx,ny-ly);if(d<(end?.3:1.2))return;
  if(s.q){const v=d/Math.max(1,e.timeStamp-lt),want=e.pointerType==='pen'&&e.pressure>0?12+88*e.pressure:clamp(105-v*38,22,100);lw+=(want-lw)*.3;s.q.push(Math.round(lw))}
  lx=nx;ly=ny;lt=e.timeStamp;s.p.push(nx,ny)}
function commit(){const s=live;live=null;if(!s)return;const n=s.q?.length||0;if(n>4)for(let i=1;i<=3;i++)s.q[n-i]=Math.round(s.q[n-i]*[.25,.5,.8][i-1]);const sp=s.sp;for(const k of['ox','oy','ex','ey','far','sp','sh'])delete s[k];
  const o=dec(enc(s));edit([],[alloc(o)]);if(!o.er)used(o.c);if(!sp&&!dirty&&same(baseCam,cam)){view(bg);const p=plan(o,cam);if(p)paint(bg,p)}else dirty=true;ask()}
const two=()=>{const[a,b]=[...ptr.values()];return{x:(a[0]+b[0])/2,y:(a[1]+b[1])/2,d:Math.max(20,Math.hypot(a[0]-b[0],a[1]-b[1])),a:Math.atan2(b[1]-a[1],b[0]-a[0])}};let pinch=null,tw=null,hs=null,tp=null;
// 一本指での選択：タップ＝選ぶ、枠の中＝移動、角の丸＝拡大と回転、それ以外＝囲む
function selDown(x,y){tp={x,y,m:0};const u=x-W/2,v=y-H/2,b=sel.size&&bounds(),c=b&&corner();mode='tap';
  if(c&&Math.hypot(u-c[0],v-c[1])<26){const mx=(b[0]+b[2])/2,my=(b[1]+b[3])/2;grab(at(mx+W/2,my+H/2));hs={mx,my,d:Math.hypot(u-mx,v-my),a:Math.atan2(v-my,u-mx)};mode='handle'}
  else if(b&&u>b[0]&&u<b[2]&&v>b[1]&&v<b[3])tp.in=1}
function selMove(x,y){tp.m=Math.max(tp.m,Math.hypot(x-tp.x,y-tp.y));
  if(mode==='tap'&&tp.m>7){if(tp.in){grab(at(tp.x,tp.y));mode='drag'}else{lasso=[[tp.x,tp.y]];mode='lasso'}}
  if(mode==='drag')apply(1,0,at(x,y));
  else if(mode==='handle'&&tp.m>3){const u=x-W/2,v=y-H/2;apply(Math.max(.01,Math.hypot(u-hs.mx,v-hs.my)/hs.d),snap(Math.atan2(v-hs.my,u-hs.mx)-hs.a,.05),G.Q)}
  else if(mode==='lasso'){lasso.push([x,y]);ask()}}
function selUp(ok){if(mode==='drag'||mode==='handle')drop1();
  else if(mode==='lasso'){const l=lasso;lasso=null;if(ok&&l.length>4){sel=whole(inLasso(l));if(!sel.size&&work.id==='sample'&&!chunks.size)toast('見本の絵は選べません。自分で描いた線を選べます')}}
  else if(mode==='tap'&&ok){const h=hit(tp.x,tp.y);sel=whole(h.own?[h.own]:[]);if(h.other)toast('見本の絵は選べません。自分で描いた線を選べます')}
  selUi();ask()}
cv.onpointerdown=e=>{e.preventDefault();cv.focus({preventScroll:true});cancelAnimationFrame(fly);fly=0;const open=!$('pMag').hidden||!$('pWorks').hidden||!$('pOps').hidden||!$('pLay').hidden||!$('pSave').hidden;pop();if(document.activeElement===$('nm'))$('nm').blur();
  try{cv.setPointerCapture(e.pointerId)}catch{}
  if(e.pointerType==='pen'){if(!pen){pen=true;toast('ペンで描き、指で動かせます')}ptr.clear();mode=''}else if(mode==='draw'&&live&&(pen||live.far>24))return; // 描いている途中に触れた手のひらや別の指は無視
  ptr.set(e.pointerId,xy(e));
  if(ptr.size===1){if(picking){picking=false;frame();const[x,y]=xy(e),d=g.getImageData(clamp(Math.round(x*dpr),0,cv.width-1),clamp(Math.round(y*dpr),0,cv.height-1),1,1).data,al=d[3]/255,h=[0,1,2].map(i=>Math.round(d[i]*al+255*(1-al)).toString(16).padStart(2,'0')).join('');setColor('#'+h);mode='none';return}
    if(open&&e.pointerType!=='pen'){mode='pan';return}
    if(tool==='hand'||space||e.button===1||e.button===2||pen&&e.pointerType==='touch'&&tool!=='select')mode='pan';else if(tool==='select')selDown(...xy(e));else if(LS[LI.get(act)].lock){mode='none';toast('このレイヤーはロック中です。レイヤーのパネルで解除できます')}else if(off(LI.get(act))){mode='none';toast('このレイヤーは非表示です。目の印で表示すると描けます')}else{mode='draw';begin(e)}}
  else if(ptr.size===2){live=null;startTwo();tap={t:e.timeStamp,m:0};ask()}};
cv.onpointermove=e=>{const o=ptr.get(e.pointerId);if(!o)return;const n=xy(e);ptr.set(e.pointerId,n);
  if(mode==='draw'&&live){const l=e.getCoalescedEvents?.()||[];for(const v of l.length?l:[e])extend(v);if(!live.sh&&Math.hypot(n[0]-hx,n[1]-hy)>5)hold(...n);ask()}
  else if(mode==='pan'){if(ptr.size===1){move(cam,...rot(o[0]-n[0],o[1]-n[1]));camSoon();ask()}}
  else if((mode==='pinch'||mode==='xform')&&ptr.size>=2){const p=two(),da=wrap(p.a-pinch.a);tap.m+=Math.hypot(p.x-pinch.x,p.y-pinch.y)+Math.abs(p.d-pinch.d)+Math.abs(da)*60;if(mode==='xform'||O.turn)tw.s+=da;
    if(tap.m<8){pinch=p;return}
    if(mode==='xform'){if(G)apply(Math.max(.001,p.d/hs.d),snap(tw.s,.035),at(p.x,p.y));pinch=p;return}
    move(cam,...rot(pinch.x-p.x,pinch.y-p.y));zoomAt(cam,...rot(p.x-W/2,p.y-H/2),L2(p.d/pinch.d));setR(snap(tw.r+tw.s,.05),p.x-W/2,p.y-H/2);
    pinch=p;if(tap.m>60)$('hint').hidden=true;camSoon();ask()}
  else if(tp&&['tap','drag','handle','lasso'].includes(mode))selMove(...n)};
function startTwo(){if(G)drop1();lasso=null;pinch=two();tw={s:0,r:cam.r};mode='pinch';if(tool==='select'&&sel.size){mode='xform';grab(at(pinch.x,pinch.y));hs={d:pinch.d}}}
const up=e=>{if(!ptr.delete(e.pointerId))return;if((mode==='pinch'||mode==='xform')&&ptr.size>=2){startTwo();tap.m=99;return}
  if(mode==='draw'&&live){if(e.type==='pointerup'){extend(e,1);commit()}else if(live.far>3){extend(e,2);commit()}else{live=null;ask()}}
  if(['tap','drag','handle','lasso'].includes(mode)){selUp(e.type==='pointerup');mode='none'}
  const two2=mode==='pinch'||mode==='xform';if(mode==='xform')drop1();
  if(two2&&tap&&e.type==='pointerup'&&tap.m<8&&e.timeStamp-tap.t<300&&O.tap&&undos.length){undo();toast('取り消しました')}tap=null;
  if(two2)mode=ptr.size?mode==='xform'?'none':'pan':'';if(!ptr.size)mode=''};
cv.onpointerup=cv.onpointercancel=cv.onlostpointercapture=up;cv.oncontextmenu=e=>e.preventDefault();
cv.addEventListener('wheel',e=>{e.preventDefault();cancelAnimationFrame(fly);fly=0;if(live)return;const[x,y]=xy(e),u=(e.deltaMode?30:1)*O.speed,d=(e.deltaY||e.deltaX)*u,k=e.ctrlKey?'pinch':O[e.shiftKey?'shift':e.altKey?'alt':'none'];
  if(k==='pan'){const v=O.panRev?u:-u;move(cam,...rot(e.deltaX*v,e.deltaY*v))}else if(k==='turn')setR(wrap(cam.r+d*.004),x-W/2,y-H/2);
  else zoomAt(cam,...rot(x-W/2,y-H/2),k==='pinch'?clamp(-e.deltaY*.014,-1,1):clamp(-d*(O.zoomRev?-.004:.004),-1,1));$('hint').hidden=true;camSoon();ask()},{passive:false});
// トラックパッドの二本指（Safari）。指で触れている時は上の処理に任せる
let ge=null;for(const n of['gesturestart','gesturechange','gestureend'])document.addEventListener(n,e=>{e.preventDefault();if(ptr.size)return ge=null;const[x,y]=xy(e);
  if(n==='gesturestart'){cancelAnimationFrame(fly);fly=0;ge={k:1,r:cam.r};if(tool==='select'&&sel.size){if(G)drop1();grab(at(x,y));ge.sel=1}$('hint').hidden=true}
  else if(!ge)return;
  else if(n==='gestureend'){if(ge.sel)drop1();ge=null;camSoon()}
  else{const a=ge.sel||O.turn?(e.rotation||0)*Math.PI/180:0,k=e.scale||1;if(ge.sel){if(G)apply(k,snap(a,.035),G.Q)}else{zoomAt(cam,...rot(x-W/2,y-H/2),L2(k/ge.k));ge.k=k;setR(snap(ge.r+a,.05),x-W/2,y-H/2);ask()}}},{passive:false});
// 針：左右になぞると回り、押すとまっすぐに戻る
{const b=$('lvl');let d=null;b.onpointerdown=e=>{cancelAnimationFrame(fly);fly=0;b.setPointerCapture(e.pointerId);d={x:e.clientX,r:cam.r,m:0}};
  b.onpointermove=e=>{if(!d)return;const v=e.clientX-d.x;if(Math.abs(v)>4)d.m=1;if(d.m){setR(snap(d.r+v*.012,.05),0,0);camSoon();ask()}};
  b.onpointerup=b.onpointercancel=()=>{if(d?.m)b.dataset.m=1;d=null};b.onclick=()=>{if(b.dataset.m){delete b.dataset.m;return}goTo({...cam,r:0})}}
cv.addEventListener('touchstart',e=>e.preventDefault(),{passive:false});cv.addEventListener('touchmove',e=>e.preventDefault(),{passive:false});
addEventListener('keydown',e=>{if(e.target.type==='text'||e.target.tagName==='SELECT')return;const k=e.key.toLowerCase();if(k===' '&&e.target===cv){space=true;cursor();e.preventDefault()}
  if((e.metaKey||e.ctrlKey)&&k==='z'){e.preventDefault();e.shiftKey?redo():undo()}else if(k==='escape'){pop();pickNone();ask()}else if(!e.metaKey&&!e.ctrlKey){const t={p:'pen',b:'brush',m:'marker',e:'eraser',v:'select',h:'hand'}[k];if(t)setTool(t);if((k==='delete'||k==='backspace')&&sel.size){e.preventDefault();rmSel()}
    if(k==='+'||k==='='||k==='-'){zoomAt(cam,0,0,k==='-'?-.5:.5);camSoon();ask()}}});
addEventListener('keyup',e=>{if(e.key===' '){space=false;cursor()}});

/* ── 見本の絵：瞳 → 夜 → 海 → 宇宙 → 花畑 → 白紙 ── */
let smp=null;function sample(){if(smp)return smp;const out=[];let n=0,ox=0n,oy=0n,Z=0;const E0=320;
  const S=(c,w,pts,a=1,q)=>out.push(prep({t:++n,x:ox,y:oy,e:E0,z:Z,c,w,a,p:pts,q:q||null,er:false}));
  const dot=(c,x,y,r,a)=>S(c,r*2,[x,y],a),arc=(c,w,x,y,r,a0,a1,a,ry=r)=>{const p=[];for(let i=0;i<=40;i++){const t=(a0+(a1-a0)*i/40)*Math.PI/180;p.push(x+Math.cos(t)*r,y+Math.sin(t)*ry)}S(c,w,p,a)};
  let sd=7;const rnd=()=>(sd=sd*16807%2147483647)/2147483647;
  const into=(x,y,k,rim,sky)=>{const u=BigInt(E0-20-Z);ox+=big(x*1048576)<<u;oy+=big(y*1048576)<<u;Z+=k;dot(rim,0,0,570);dot(sky,0,0,500)};
  // 瞳
  for(let i=0;i<11;i++){const t=-1+i/5,x=t*350,y=-215+t*t*130;S('#1b1c20',13,[x,y,x+t*25,y-45,x+t*70,y-78+Math.abs(t)*18],1,[100,70,14])}
  S('#f6a8c4',70,[-330,-150,-160,-262,0,-290,160,-262,330,-150],.3);
  dot('#1e4fa3',0,0,186);dot('#3d8ee0',0,0,170);for(let i=0;i<46;i++){const a=i/46*6.2832,r=150+rnd()*16,b=78+rnd()*18;S(i%3?'#a7d0f5':'#1e4fa3',i%3?4:7,[Math.cos(a)*b,Math.sin(a)*b,Math.cos(a+.04)*r,Math.sin(a+.04)*r],.75)}
  S('#1b1c20',26,[-450,30,-330,-110,-170,-195,0,-218,170,-195,330,-110,450,20],1,[20,70,100,100,100,80,20]);
  S('#1b1c20',9,[-440,36,-300,130,-140,188,0,200,150,186,310,120,445,24],1,[30,60,90,100,90,60,30]);dot('#1b1c20',0,0,80);
  // 夜
  into(0,0,3,'#1b1c20','#14234f');arc('#1d3068',120,0,0,430,200,340,.7);for(let i=0;i<70;i++){const a=rnd()*6.28,r=Math.sqrt(rnd())*460;const x=Math.cos(a)*r,y=Math.sin(a)*r;if(y<160)dot(i%5?'#ffffff':'#fbe44d',x,y,1.2+rnd()*3.4)}
  dot('#fbe9a8',-190,-210,74);dot('#14234f',-158,-232,64);
  arc('#22467a',170,0,0,410,15,165);arc('#16335c',210,0,60,330,25,155);arc('#0f2745',230,0,0,384,35,145);
  for(const[x,y,h]of[[-250,215,70],[-205,238,92],[250,210,80],[300,185,60],[205,245,66]]){S('#0b1c33',8,[x,y,x,y-h*.4]);for(let i=0;i<5;i++)S('#123f3a',12,[x-h*(.34-i*.065),y-h*(.25+i*.17),x+h*(.34-i*.065),y-h*(.25+i*.17)])}
  S('#c98a55',52,[30,168,30,206]);S('#c98a55',52,[56,168,56,206]);S('#d8262c',18,[-8,146,43,104,94,146]);S('#d8262c',26,[22,138,64,138]);S('#7a4a2b',20,[72,212,72,224]);S('#b9bcc4',6,[72,98,80,84,72,70,82,54],.7);
  // 海（窓の中）
  into(36,172,6,'#f7e6c8','#1e7fb8');arc('#3fb2d6',180,0,0,410,205,335,.8);arc('#8adbe0',40,0,0,478,225,315,.8);arc('#125a8c',200,0,0,400,20,160,.8);arc('#e8cf96',90,0,0,455,42,138);
  for(const[x,y,h,c]of[[-250,335,150,'#3f9b46'],[-210,360,190,'#8cc84b'],[230,350,170,'#e0529c'],[275,320,110,'#f0662b']]){const p=[];for(let i=0;i<7;i++)p.push(x+(i%2?14:-14),y-h*i/6);S(c,18,p)}
  for(const[x,y,r]of[[-60,-180,20],[-40,-250,13],[-78,-310,8],[250,-120,14]]){arc('#ffffff',3,x,y,r,0,360,.8)}
  S('#f8b51e',70,[150,40,215,-10]);S('#f8b51e',70,[150,40,215,90]);S('#f0662b',150,[-20,40,80,40]);S('#f8b51e',26,[30,-48,80,-62,118,-30]);S('#ffffff',20,[62,-26,72,40,62,106]);S('#ffffff',16,[118,-10,126,40,118,90]);S('#f8b51e',26,[40,70,66,92,88,84]);S('#7a2a18',6,[-88,62,-72,72,-56,68]);
  dot('#ffffff',-48,20,24);
  // 宇宙（魚の目の中）
  into(-48,20,5,'#1b1c20','#160f33');S('#5a3a9a',150,[-330,160,-120,20,60,-60,330,-190],.35);S('#e0529c',60,[-300,130,-90,10,90,-80,320,-200],.25);
  for(let i=0;i<110;i++){const a=rnd()*6.28,r=Math.sqrt(rnd())*475;dot(['#ffffff','#a7d0f5','#f6a8c4'][i%3],Math.cos(a)*r,Math.sin(a)*r,1+rnd()*3)}
  dot('#1aa6a0',-270,-220,46);dot('#8adbe0',-284,-234,22,.6);dot('#f0662b',250,260,30);
  arc('#f7e6c8',22,30,40,250,175,365,1,60);dot('#e0a04c',30,40,160);S('#f2c98a',26,[-96,-10,30,10,156,-14]);S('#c97f35',20,[-112,70,30,96,172,66]);S('#f7e6c8',12,[-76,-62,30,-48,136,-64]);arc('#f7e6c8',22,30,40,250,0,180,1,60);dot('#b56d2b',60,-12,20);
  // 花畑（惑星の模様の中）
  into(60,-12,5,'#b56d2b','#a7d0f5');dot('#fbe44d',-230,-250,70);for(const[x,y]of[[150,-260],[-20,-170]]){S('#ffffff',60,[x-60,y,x+60,y]);dot('#ffffff',x-10,y-26,42)}
  arc('#8cc84b',190,0,0,400,8,172);arc('#3f9b46',230,0,0,383,30,150);S('#8cc84b',150,[-180,260,180,260]);
  for(let i=0;i<34;i++){const x=-330+rnd()*660,y=230+rnd()*150;if(Math.hypot(x,y)<450){const c=['#ffffff','#e0529c','#fbe44d'][i%3];for(let k=0;k<5;k++)dot(c,x+Math.cos(k*1.257)*9,y+Math.sin(k*1.257)*9,7);dot('#f0662b',x,y,5)}}
  S('#2f7a38',16,[0,330,8,210,0,60]);S('#2f7a38',34,[8,240,60,205,96,160]);S('#2f7a38',34,[6,270,-50,240,-84,196]);
  for(let i=0;i<10;i++){const a=i*.6283;S(i%2?'#e0529c':'#f27db4',52,[Math.cos(a)*50,Math.sin(a)*50,Math.cos(a)*110,Math.sin(a)*110])}dot('#f8b51e',0,0,52);
  // ここから先はあなたの白紙
  into(0,0,4,'#f8b51e','#ffffff');return smp=out}

/* ── 起動 ── */
ui();size();cam=fit(sample().filter(s=>s.z===0));strokes=[...sample()];redraw();status();
(async()=>{idb=await Promise.race([openIdb,new Promise(r=>setTimeout(()=>r(null),3000))]);works=(await all('w/')).filter(w=>w.id);const l=await get('last');
  const edited=chunks.size;if(!edited){const w=works.find(w=>w.id===l);await open(w||work)}
  if(!self.claude?.use)return;
  claude.use('downloads').then(d=>dl=d).catch(()=>{});
  try{const[d,u]=await Promise.all([claude.use('db'),claude.use('user')]);uid=u&&await u.id();if(!d||!uid)return status();
    const q=await d.collection('data/users/'+uid).get();remote=d;const seen=new Set;
    for(const s of q.docs){const v=s.data();seen.add(s.id);const w=works.find(w=>w.id===s.id);if(!w)works.push({id:s.id,name:String(v.name||'無題'),up:+v.up||0,ls:cleanLS(v.ls),d:0});else if(!w.d){w.name=String(v.name||'無題');w.up=+v.up||0;w.ls=cleanLS(v.ls)}if(!w?.d)put('w/'+s.id,{id:s.id,name:String(v.name||'無題'),up:+v.up||0,ls:cleanLS(v.ls),d:0})}
    if(!q.metadata.fromCache)works=works.filter(w=>{if(seen.has(w.id)||w.d||w===work)return true;drop('w/'+w.id);kv('readwrite',s=>s.delete(range('c/'+w.id+'/')));return false});
    for(const w of works)if(w.d)saveWork(w);
    for(const c of await all('c/'))if(c.d&&c.w!==work.id)saveChunk({id:c.id,w:c.w,s:decAll(c.s)});
    if(!l&&work.id==='sample'&&!chunks.size&&works.length)await open(works.sort((a,b)=>b.up-a.up)[0]);else await pull(loadNo,!strokes.length);
    flush();draw()}catch{status()}})();
}
