// Nonogram solver: exact DP line solver + loopy belief propagation + decimation.
// Searches are guided by BP marginals; a small MRV DFS finishes any leftovers.
import{readdirSync,readFileSync,writeFileSync,mkdirSync}from'node:fs';import{join}from'node:path';
const IN=process.env.MAKEFUN_INPUT_DIR??'/input',OUT=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const U=0,F=1,E=2;
const LMAX=128,KB=96;
const P=new Uint8Array((LMAX+1)*KB),S=new Uint8Array((LMAX+1)*KB);
const prefE=new Int32Array(LMAX+2),diff=new Int32Array(LMAX+2),cbuf=new Int8Array(LMAX);

// Solve one line exactly in place (cbuf). Returns changed count, or -1 on contradiction.
function lineSolve(L,cl){
  const k=cl.length;
  prefE[0]=0;for(let i=0;i<L;i++)prefE[i+1]=prefE[i]+(cbuf[i]===E?1:0);
  const hasE=(a,b)=>prefE[b]-prefE[a]>0;
  S[L*KB+k]=1;for(let i=L-1;i>=0;i--)S[i*KB+k]=(cbuf[i]!==F&&S[(i+1)*KB+k])?1:0;
  for(let j=k-1;j>=0;j--){const bl=cl[j];for(let i=L;i>=0;i--){let ok=0;if(i<L&&cbuf[i]!==F&&S[(i+1)*KB+j])ok=1;
    if(!ok&&i+bl<=L&&!hasE(i,i+bl)){const end=i+bl;if(j===k-1){if(S[end*KB+k])ok=1;}else if(end<L&&cbuf[end]!==F&&S[(end+1)*KB+(j+1)])ok=1;}
    S[i*KB+j]=ok;}}
  if(!S[0])return-1;
  P[0]=1;for(let j=1;j<=k;j++)P[j]=0;
  for(let i=1;i<=L;i++)P[i*KB]=(cbuf[i-1]!==F&&P[(i-1)*KB])?1:0;
  for(let j=1;j<=k;j++){const bl=cl[j-1];for(let i=1;i<=L;i++){let ok=0;if(cbuf[i-1]!==F&&P[(i-1)*KB+j])ok=1;
    if(!ok){const s=i-bl;if(s>=0&&!hasE(s,i)){if(s===0){if(j-1===0)ok=1;}else if(cbuf[s-1]!==F&&P[(s-1)*KB+(j-1)])ok=1;}}
    P[i*KB+j]=ok;}}
  for(let i=0;i<=L;i++)diff[i]=0;
  for(let b=0;b<k;b++){const bl=cl[b];for(let s=0;s+bl<=L;s++){
    let preok;if(b===0)preok=P[s*KB+0]?1:0;else preok=(s>=1&&cbuf[s-1]!==F&&P[(s-1)*KB+b])?1:0;
    if(!preok)continue;if(hasE(s,s+bl))continue;const end=s+bl;let sufok;
    if(b===k-1)sufok=S[end*KB+k]?1:0;else sufok=(end<L&&cbuf[end]!==F&&S[(end+1)*KB+(b+1)])?1:0;
    if(sufok){diff[s]++;diff[s+bl]--;}}}
  let changed=0,run=0;
  for(let x=0;x<L;x++){run+=diff[x];const cf=run>0;let ce=0;
    if(cbuf[x]!==F){for(let j=0;j<=k;j++){if(P[x*KB+j]&&S[(x+1)*KB+j]){ce=1;break;}}}
    let nv;if(cf&&ce)nv=U;else if(cf)nv=F;else if(ce)nv=E;else return-1;
    if(nv!==cbuf[x]){cbuf[x]=nv;changed++;}}
  return changed;
}

// Line automaton: states are gaps and partial runs.
function buildAuto(cl){
  const k=cl.length;let tot=0;for(const b of cl)tot+=b;const n=(k+1)+tot;
  const base=new Int32Array(k);let cur=k+1;for(let b=0;b<k;b++){base[b]=cur;cur+=cl[b];}
  const tr0=new Int16Array(n).fill(-1),tr1=new Int16Array(n).fill(-1);
  for(let b=0;b<=k;b++){tr0[b]=b;if(b<k)tr1[b]=base[b];}
  for(let b=0;b<k;b++){const bl=cl[b];for(let r=1;r<=bl;r++){const id=base[b]+(r-1);if(r<bl)tr1[id]=base[b]+r;else tr0[id]=b+1;}}
  const acc=[k];if(k>0)acc.push(base[k-1]+(cl[k-1]-1));
  return {n,tr0,tr1,acc};
}

let W,H,R,C,rows,cols,Fbuf,Bbuf;
function initPuzzle(w,h,r,c){
  W=w;H=h;R=r;C=c;rows=R.map(buildAuto);cols=C.map(buildAuto);
  let maxn=1;for(const a of [...rows,...cols])if(a.n>maxn)maxn=a.n;
  Fbuf=new Float64Array((LMAX+1)*maxn);Bbuf=new Float64Array((LMAX+1)*maxn);
}

// One line factor's messages to its cells, weighted by incoming cell messages.
function factorMsg(auto,L,w0,w1,mo0,mo1){
  const n=auto.n,tr0=auto.tr0,tr1=auto.tr1,acc=auto.acc;
  const Fb=Fbuf,Bb=Bbuf;
  Fb.fill(0,0,(L+1)*n);Fb[0]=1;
  for(let t=0;t<L;t++){const fo=t*n,to=(t+1)*n;const a0=w0[t],a1=w1[t];
    for(let s=0;s<n;s++){const v=Fb[fo+s];if(v!==0){const x=tr0[s];if(x>=0)Fb[to+x]+=v*a0;const y=tr1[s];if(y>=0)Fb[to+y]+=v*a1;}}}
  Bb.fill(0,0,(L+1)*n);
  for(const a of acc)Bb[L*n+a]=1;
  for(let t=L-1;t>=0;t--){const bo=t*n,no=(t+1)*n;const a0=w0[t],a1=w1[t];
    for(let s=0;s<n;s++){let sum=0;const x=tr0[s];if(x>=0)sum+=a0*Bb[no+x];const y=tr1[s];if(y>=0)sum+=a1*Bb[no+y];Bb[bo+s]=sum;}}
  for(let t=0;t<L;t++){const fo=t*n,no=(t+1)*n;const a0=w0[t],a1=w1[t];
    let W0=0,W1=0;
    for(let s=0;s<n;s++){const v=Fb[fo+s];if(v!==0){const x=tr0[s];if(x>=0)W0+=v*a0*Bb[no+x];const y=tr1[s];if(y>=0)W1+=v*a1*Bb[no+y];}}
    const e0=Math.max(a0,1e-9),e1=Math.max(a1,1e-9);mo0[t]=W0/e0;mo1[t]=W1/e1;
    const sm=mo0[t]+mo1[t];if(sm>0){mo0[t]/=sm;mo1[t]/=sm;}else{mo0[t]=0.5;mo1[t]=0.5;}}
}

let MR0,MR1,MC0,MC1;
let rngState=0x9e3779b9;
function rnd(){rngState|=0;rngState=rngState+0x6D2B79F5|0;let t=Math.imul(rngState^rngState>>>15,1|rngState);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;}
function bpInit(){
  const N=W*H;MR0=new Float64Array(N);MR1=new Float64Array(N);MC0=new Float64Array(N);MC1=new Float64Array(N);
  for(let i=0;i<N;i++){const a=0.2+0.6*rnd();MR0[i]=a;MR1[i]=1-a;const b=0.2+0.6*rnd();MC0[i]=b;MC1[i]=1-b;}
}
function bpIterate(grid,iters){
  const N=W*H;
  const n0=new Float64Array(N),n1=new Float64Array(N),q0=new Float64Array(N),q1=new Float64Array(N);
  const w0=new Float64Array(LMAX),w1=new Float64Array(LMAX),m0=new Float64Array(LMAX),m1=new Float64Array(LMAX);
  for(let it=0;it<iters;it++){
    for(let y=0;y<H;y++){const off=y*W;const auto=rows[y];
      for(let x=0;x<W;x++){const idx=off+x;const v=grid[idx];
        if(v===F){w0[x]=0;w1[x]=MC1[idx];}else if(v===E){w0[x]=MC0[idx];w1[x]=0;}else{w0[x]=MC0[idx];w1[x]=MC1[idx];}}
      factorMsg(auto,W,w0,w1,m0,m1);
      for(let x=0;x<W;x++){const idx=off+x;n0[idx]=m0[x];n1[idx]=m1[x];}}
    for(let x=0;x<W;x++){const auto=cols[x];
      for(let y=0;y<H;y++){const idx=y*W+x;const v=grid[idx];
        if(v===F){w0[y]=0;w1[y]=MR1[idx];}else if(v===E){w0[y]=MR0[idx];w1[y]=0;}else{w0[y]=MR0[idx];w1[y]=MR1[idx];}}
      factorMsg(auto,H,w0,w1,m0,m1);
      for(let y=0;y<H;y++){const idx=y*W+x;q0[idx]=m0[y];q1[idx]=m1[y];}}
    const damp=0.5;
    for(let i=0;i<N;i++){
      MR0[i]=damp*MR0[i]+(1-damp)*n0[i];MR1[i]=damp*MR1[i]+(1-damp)*n1[i];let s=MR0[i]+MR1[i];if(s>0){MR0[i]/=s;MR1[i]/=s;}
      MC0[i]=damp*MC0[i]+(1-damp)*q0[i];MC1[i]=damp*MC1[i]+(1-damp)*q1[i];s=MC0[i]+MC1[i];if(s>0){MC0[i]/=s;MC1[i]/=s;}}
  }
  const p=new Float64Array(N);
  for(let i=0;i<N;i++){const a=MC1[i]*MR1[i],b=MC0[i]*MR0[i];p[i]=a+b>0?a/(a+b):0.5;}
  return p;
}

// Propagate line constraints to a fixpoint from the given seeds (encoded: row=y, col=H+x); null = all.
function propagate(grid,seeds){
  const cap=W+H+4;const q=new Int32Array(cap),inqR=new Uint8Array(H),inqC=new Uint8Array(W);
  let qh=0,qt=0;
  const enqR=y=>{if(!inqR[y]){inqR[y]=1;q[qt%cap]=y;qt++;}};
  const enqC=x=>{if(!inqC[x]){inqC[x]=1;q[qt%cap]=H+x;qt++;}};
  if(seeds===null){for(let y=0;y<H;y++)enqR(y);for(let x=0;x<W;x++)enqC(x);}
  else for(let s=0;s<seeds.length;s++){const e=seeds[s];if(e<H)enqR(e);else enqC(e-H);}
  while(qh<qt){const t=q[qh%cap];qh++;
    if(t<H){inqR[t]=0;const off=t*W;for(let x=0;x<W;x++)cbuf[x]=grid[off+x];const ch=lineSolve(W,R[t]);if(ch<0)return -1;
      if(ch>0)for(let x=0;x<W;x++){if(cbuf[x]!==grid[off+x]){grid[off+x]=cbuf[x];enqC(x);}}
    }else{const x=t-H;inqC[x]=0;for(let y=0;y<H;y++)cbuf[y]=grid[y*W+x];const ch=lineSolve(H,C[x]);if(ch<0)return -1;
      if(ch>0)for(let y=0;y<H;y++){const idx=y*W+x;if(cbuf[y]!==grid[idx]){grid[idx]=cbuf[y];enqR(y);}}}}
  return 0;
}

let T0,TLIM;
const timeUp=()=>Date.now()-T0>TLIM;
function countUnk(g){let m=0;for(let i=0;i<W*H;i++)if(g[i]===U)m++;return m;}

// MRV DFS with line propagation, used to finish small leftover regions.
function finishDFS(grid){
  let found=null;
  const dfs=(g)=>{
    if(found||timeUp())return;
    const ru=new Int32Array(H),cu=new Int32Array(W);let total=0,best=-1,bn=1e9,isRow=true;
    for(let y=0;y<H;y++){let m=0,o=y*W;for(let x=0;x<W;x++)if(g[o+x]===U)m++;ru[y]=m;total+=m;}
    if(total===0){found=g;return;}
    for(let x=0;x<W;x++){let m=0;for(let y=0;y<H;y++)if(g[y*W+x]===U)m++;cu[x]=m;}
    for(let y=0;y<H;y++)if(ru[y]>0&&ru[y]<bn){bn=ru[y];best=y;isRow=true;}
    for(let x=0;x<W;x++)if(cu[x]>0&&cu[x]<bn){bn=cu[x];best=x;isRow=false;}
    let cell=-1,bc=1e9;
    if(isRow){const o=best*W;for(let x=0;x<W;x++)if(g[o+x]===U&&cu[x]<bc){bc=cu[x];cell=o+x;}}
    else for(let y=0;y<H;y++)if(g[y*W+best]===U&&ru[y]<bc){bc=ru[y];cell=y*W+best;}
    if(cell<0)return;
    const cy=(cell-(cell%W))/W,cx=cell%W;
    for(let v=0;v<2;v++){const val=v?E:F;const ng=g.slice();ng[cell]=val;
      if(propagate(ng,[cy,H+cx])<0)continue;dfs(ng);if(found||timeUp())return;}
  };
  dfs(grid);
  return found;
}

function solve(w,h,r,c,tlim){
  initPuzzle(w,h,r,c);T0=Date.now();TLIM=tlim||50000;
  rngState=(0x9e3779b9^(w*73856093)^(h*19349663))|0;
  const grid=new Int8Array(W*H);
  if(propagate(grid,null)<0)return grid;
  if(countUnk(grid)===0)return grid;
  bpInit();
  let K=64;
  for(let round=0;round<20000;round++){
    if(timeUp())break;
    const u=countUnk(grid);if(u===0)return grid;
    if(u<300){const f=finishDFS(grid);if(f)return f;if(timeUp())break;}
    const p=bpIterate(grid,8);
    const idxs=[];for(let i=0;i<W*H;i++)if(grid[i]===U)idxs.push(i);
    idxs.sort((a,b)=>Math.abs(p[b]-0.5)-Math.abs(p[a]-0.5));
    let placed=false;
    for(let kk=Math.min(K,idxs.length);kk>=1;kk=kk>1?Math.floor(kk/2):0){
      const g2=grid.slice();const seeds=[];
      for(let t=0;t<kk;t++){const i=idxs[t];g2[i]=p[i]>0.5?F:E;const x=i%W,y=(i-x)/W;seeds.push(y,H+x);}
      if(propagate(g2,seeds)>=0){grid.set(g2);placed=true;if(K<96)K+=8;break;}
      if(timeUp())break;
      if(kk===1)break;
    }
    if(!placed){
      const i=idxs[0];const x=i%W,y=(i-x)/W;const v0=p[i]>0.5?F:E;
      let ok=false;
      for(const v of [v0,v0===F?E:F]){const g2=grid.slice();g2[i]=v;if(propagate(g2,[y,H+x])>=0){grid.set(g2);ok=true;break;}}
      if(!ok)break;
      K=Math.max(8,K>>1);
    }
  }
  if(countUnk(grid)>0&&!timeUp()){const f=finishDFS(grid);if(f)return f;}
  return grid;
}

const ids=readdirSync(IN).sort();
const items=[];
for(const id of ids){let x;try{x=readFileSync(join(IN,id,'puzzle.txt'),'utf8')}catch{continue}
  const ls=x.trim().split('\n'),[w,h]=ls[0].trim().split(/\s+/).map(Number);
  const cl=l=>{const s=l.trim();return s==='0'||s===''?[]:s.split(/\s+/).map(Number)};
  items.push({id,w,h,rr:ls.slice(1,1+h).map(cl),cc:ls.slice(1+h,1+h+w).map(cl)});}
items.sort((a,b)=>(b.w*b.h-a.w*a.h)||(a.id<b.id?-1:1));
const T=Date.now();
for(let k=0;k<items.length;k++){
  const it=items[k];const remain=items.length-k;
  const tlim=Math.min(16000,Math.max(1200,Math.round((54000-(Date.now()-T))/remain*1.6)));
  const g=solve(it.w,it.h,it.rr,it.cc,tlim);
  mkdirSync(join(OUT,it.id),{recursive:true});
  let z='';for(let y=0;y<it.h;y++){for(let xx=0;xx<it.w;xx++)z+=g[y*it.w+xx]===F?'#':'.';z+='\n';}
  writeFileSync(join(OUT,it.id,'solution.txt'),z);
}