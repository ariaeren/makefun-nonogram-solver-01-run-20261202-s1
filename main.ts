import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';import{join}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output',U=0,F=1,E=2,C=128;
const A=new Uint8Array(C*C),B=new Uint8Array(C*C),M=new Int32Array(C+1),D=new Int32Array(C+1),CE=new Uint8Array(C),L=new Int8Array(C),Q=new Int8Array(C);
let n=0,mx=0,ab=false,bg=650000;
function sl(g,o,t,l,c){
for(let i=0;i<l;i++)L[i]=g[o+i*t];
let u=0,ff=l,lf=-1;
for(let i=0;i<l;i++){const v=L[i];if(v===U)u++;else if(v===F){if(ff===l)ff=i;lf=i;}}
if(u===0){
let b=0,r=0;
for(let i=0;i<l;i++){if(L[i]===F)r++;else if(r>0){if(b>=c.length||c[b]!==r)return-1;b++;r=0;}}
if(r>0){if(b>=c.length||c[b]!==r)return-1;b++;}
if(b!==c.length)return-1;
for(let i=0;i<l;i++)Q[i]=L[i];
return 0;
}
const k=c.length;let ne=l;
for(let i=l;i>=0;i--){M[i]=ne;if(i>0&&L[i-1]===E)ne=i-1;}
const S=l+1;
for(let i=0;i<=l;i++)A[i]=i<=ff?1:0;
for(let j=1;j<=k;j++){
const b=j*S,p=b-S,bl=c[j-1];A[b]=0;
for(let i=1;i<=l;i++){
let ok=L[i-1]!==F&&A[b+i-1];
if(!ok){const s=i-bl;if(s>=0&&i<=M[s]){if(j===1)ok=A[s];else ok=s>=1&&L[s-1]!==F&&A[p+s-1];}}
A[b+i]=ok?1:0;
}
}
if(!A[k*S+l])return-1;
const la=k*S;
for(let i=0;i<=l;i++)B[la+i]=i>lf?1:0;
for(let i=0;i<l;i++){CE[i]=L[i]!==F&&A[la+i]&&B[la+i+1]?1:0;D[i]=0;}
D[l]=0;
for(let j=k-1;j>=0;j--){
const b=j*S,nx=b+S,bl=c[j];B[b+l]=0;
for(let i=l-1;i>=0;i--){
const e=i+bl;let po=false;
if(e<=M[i]){if(j===k-1)po=B[la+e];else po=e<l&&L[e]!==F&&B[nx+e+1];}
if(po&&(j===0?A[i]:i>=1&&L[i-1]!==F&&A[b+i-1])){D[i]++;D[e]--;}
let ok=L[i]!==F&&B[b+i+1];
if(!ok&&po)ok=true;
B[b+i]=ok?1:0;
if(L[i]!==F&&A[b+i]&&B[b+i+1])CE[i]=1;
}
}
let r=0;
for(let i=0;i<l;i++){
r+=D[i];const cf=r>0,me=CE[i];
if(!cf&&!me)return-1;
Q[i]=cf&&me?U:cf?F:E;
}
return 0;
}
function pg(g,W,H,R,Sx,se,sc,uR,uC,rD,cD,q){
const cp=q.length;let h=0,t=0;
for(let y=0;y<H;y++)rD[y]=0;
for(let x=0;x<W;x++)cD[x]=0;
if(se===null){
for(let y=0;y<H;y++){rD[y]=1;q[t++]=y;}
for(let x=0;x<W;x++){cD[x]=1;q[t++]=H+x;}
}else for(let i=0;i<sc;i++){const c=se[i];if(c<H){if(!rD[c]){rD[c]=1;q[t++]=c;}}else{const x=c-H;if(!cD[x]){cD[x]=1;q[t++]=c;}}}
while(h!==t){
const cd=q[h++];if(h===cp)h=0;
if(cd<H){
const y=cd,o=y*W;rD[y]=0;
if(++n>mx){ab=true;return-1;}
if(sl(g,o,1,W,R[y])<0)return-1;
let un=0;
for(let x=0;x<W;x++){const v=Q[x];if(v!==g[o+x]){g[o+x]=v;if(!cD[x]){cD[x]=1;q[t++]=H+x;if(t===cp)t=0;}}if(v===U)un++;}
if(uR!==null)uR[y]=un;
}else{
const x=cd-H;cD[x]=0;
if(++n>mx){ab=true;return-1;}
if(sl(g,x,W,H,Sx[x])<0)return-1;
let un=0;
for(let y=0;y<H;y++){const v=Q[y],ix=y*W+x;if(v!==g[ix]){g[ix]=v;if(!rD[y]){rD[y]=1;q[t++]=y;if(t===cp)t=0;}}if(v===U)un++;}
if(uC!==null)uC[x]=un;
}
}
return 0;
}
function sv(W,H,R,Sx){
const tot=W*H,g=new Int8Array(tot),uR=new Int32Array(H),uC=new Int32Array(W),rD=new Uint8Array(H),cD=new Uint8Array(W),q=new Int32Array(H+W+2),se=new Int32Array(2),ss=new Uint8Array(H+W),sL=new Int32Array(H+W);
let be=null,bu=tot+1,dn=false;
const rc=()=>{
for(let y=0;y<H;y++){let m=0,o=y*W;for(let x=0;x<W;x++)if(g[o+x]===U)m++;uR[y]=m;}
for(let x=0;x<W;x++){let m=0;for(let y=0;y<H;y++)if(g[y*W+x]===U)m++;uC[x]=m;}
};
const tt=()=>{let m=0;for(let y=0;y<H;y++)m+=uR[y];return m;};
const sc=i=>{const x=i%W;se[0]=(i-x)/W;se[1]=H+x;};
const st=(cs,num)=>{
let m=0;
for(let i=0;i<num;i++){const id=cs[i],x=id%W,y=(id-x)/W;if(!ss[y]){ss[y]=1;sL[m++]=y;}if(!ss[H+x]){ss[H+x]=1;sL[m++]=H+x;}}
for(let i=0;i<m;i++)ss[sL[i]]=0;
return pg(g,W,H,R,Sx,sL,m,uR,uC,rD,cD,q);
};
const pb=()=>{
const list=[];for(let i=0;i<tot;i++)if(g[i]===U)list.push(i);
const forced=[];let moved=false;
for(let li=0;li<list.length;li++){
if(ab)return 0;
const id=list[li];if(g[id]!==U)continue;
const saved=g.slice();sc(id);g[id]=F;
if(pg(g,W,H,R,Sx,se,2,uR,uC,rD,cD,q)<0){
g.set(saved);rc();g[id]=E;
if(pg(g,W,H,R,Sx,se,2,uR,uC,rD,cD,q)<0)return-1;
moved=true;continue;
}
const ft=g.slice();g.set(saved);rc();g[id]=E;
if(pg(g,W,H,R,Sx,se,2,uR,uC,rD,cD,q)<0){g.set(ft);rc();moved=true;continue;}
forced.length=0;
for(let k=0;k<list.length;k++){const j=list[k];if(saved[j]===U&&ft[j]!==U&&ft[j]===g[j]){saved[j]=ft[j];forced.push(j);}}
g.set(saved);rc();
if(forced.length>0){moved=true;if(st(forced,forced.length)<0)return-1;}
}
return moved?1:0;
};
const df=()=>{
if(ab)return false;
const left=tt();
if(left===0){dn=true;return true;}
if(left<bu){bu=left;be=g.slice();}
let bl=-1,bn=tot+1,isRow=true;
for(let y=0;y<H;y++)if(uR[y]>0&&uR[y]<bn){bn=uR[y];bl=y;isRow=true;}
for(let x=0;x<W;x++)if(uC[x]>0&&uC[x]<bn){bn=uC[x];bl=x;isRow=false;}
let cell=-1,bc=tot+1;
if(isRow){const o=bl*W;for(let x=0;x<W;x++)if(g[o+x]===U&&uC[x]<bc){bc=uC[x];cell=o+x;}}
else for(let y=0;y<H;y++)if(g[y*W+bl]===U&&uR[y]<bc){bc=uR[y];cell=y*W+bl;}
if(cell<0)return false;
const saved=g.slice();sc(cell);g[cell]=F;
if(pg(g,W,H,R,Sx,se,2,uR,uC,rD,cD,q)>=0&&df())return true;
if(ab)return false;
g.set(saved);rc();g[cell]=E;
if(pg(g,W,H,R,Sx,se,2,uR,uC,rD,cD,q)>=0&&df())return true;
if(ab)return false;
g.set(saved);rc();
return false;
};
n=0;ab=false;
const side=W>H?W:H,passes=side<=30?24:side<=55?60:1,searchOk=side<=55,cap=side<=30?350000:side<=55?650000:45000;
mx=Math.min(cap,bg>2500?bg:2500);
if(pg(g,W,H,R,Sx,null,0,uR,uC,rD,cD,q)<0)return g;
if(tt()===0){dn=true;return g;}
for(let p=0;p<passes;p++){
if(ab)break;
const r=pb();
if(r<0)break;
if(r===0)break;
if(tt()===0){dn=true;return g;}
}
if(searchOk&&!dn&&!ab&&tt()>0)df();
if(dn)return g;
return be===null?g:be;
}
for(const id of readdirSync(I).sort()){
let x;try{x=readFileSync(join(I,id,'puzzle.txt'),'utf8')}catch{continue}
const ls=x.trim().split('\n'),[W,H]=ls[0].trim().split(/\s+/).map(Number),cl=l=>{const s=l.trim();return s==='0'||s===''?[]:s.split(/\s+/).map(Number)};
const g=sv(W,H,ls.slice(1,1+H).map(cl),ls.slice(1+H,1+H+W).map(cl));
bg-=n;if(bg<0)bg=0;
mkdirSync(join(O,id),{recursive:true});
let z='';for(let y=0;y<H;y++){for(let xx=0;xx<W;xx++)z+=g[y*W+xx]===F?'#':'.';z+='\n';}
writeFileSync(join(O,id,'solution.txt'),z);
}