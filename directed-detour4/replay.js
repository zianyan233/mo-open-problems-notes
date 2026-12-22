// SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
// Copyright (c) 2026 Yuanhongde Wang
// Synthetic graph-only replay. No external inputs, dependencies, or network calls.
const output = (() => {
function need(x,s){if(!x)throw Error(s)}
function graph(n,E){return {n,E:E.filter(([u,v])=>u!==v).map(([u,v],id)=>({u,v,id}))}}
function idx(G){
  const out=Array.from({length:G.n},()=>[]),inc=Array.from({length:G.n},()=>[]),label=new Map();
  for(const a of G.E){out[a.u].push(a.v);inc[a.v].push(a.u);label.set(a.u+","+a.v,a.id)}
  for(const A of out.concat(inc)){A.sort((a,b)=>a-b);for(let j=A.length-1;j>0;--j)if(A[j]===A[j-1])A.splice(j,1)}
  return {out,inc,label};
}
function potential(G,s,idx){
  const d=Array(G.n).fill(-1),Q=[s];d[s]=0;
  for(let i=0;i<Q.length;++i)for(const v of idx.out[Q[i]])if(d[v]<0){d[v]=1+d[Q[i]];Q.push(v)}
  const p=d.map(x=>x<0?G.n:x),pay=(u,v)=>1+p[u]-p[v];
  need(G.E.every(a=>pay(a.u,a.v)>=0),"source metric nonnegative");
  return {d,p,pay};
}
function dag(G,I,S){
  const deg=new Int32Array(G.n),rank=new Int32Array(G.n),Q=[];
  const left=Array.from({length:G.n},(_,i)=>i).filter(v=>!S.has(v));
  for(const v of left)for(const u of I.inc[v])if(!S.has(u))++deg[v];
  for(const v of left)if(!deg[v])Q.push(v);
  for(let i=0;i<Q.length;++i)for(const v of I.out[Q[i]])if(!S.has(v)){
    rank[v]=Math.max(rank[v],rank[Q[i]]+1);if(--deg[v]===0)Q.push(v);
  }
  return Q.length===left.length?{Q,rank}:null;
}
function forcedFeedback(G,p,I){
  // This inexpensive certificate handles the forced-petal native family.
  // In the theorem the standard DFVS FPT solver is the general provider.
  const F=[];
  for(let v=0;v<G.n;++v){const S=new Set(I.inc[v]);if(I.out[v].filter(u=>S.has(u)).length>p)F.push(v)}
  return F.length<=p&&dag(G,I,new Set(F))?F:null;
}
function roleFeeFactors(G,I,S,d){
  const C=[],seen=new Set();
  for(const u of d.Q)if(!seen.has(u)){
    const Q=[u];seen.add(u);
    for(let a=0;a<Q.length;++a)for(const v of I.out[Q[a]].concat(I.inc[Q[a]]))
      if(!S.has(v)&&!seen.has(v)){seen.add(v);Q.push(v)}
    Q.sort((a,b)=>d.rank[a]-d.rank[b]||a-b);C.push(Q);
  }
  return C;
}
function roleFeePrepare(G,s,t,p,provider=forcedFeedback){
  const I=idx(G),R=potential(G,s,I),D=R.d[t];
  if(s===t||D<0)return {D,status:"NO",score:D<0?-1:0};
  const F=provider(G,p,I);
  if(!Array.isArray(F)||F.length>p||new Set(F).size!==F.length||F.some(u=>!Number.isInteger(u)||u<0||u>=G.n))return {D,status:"OPEN",cause:"feedback acquisition"};
  const S=new Set(F.concat([s,t])),d=dag(G,I,S);
  if(!d)return {D,status:"OPEN",cause:"feedback certificate"};
  const Q=roleFeeFactors(G,I,S,d);
  return {I,R,D,F,S,d,Q};
}
function roleQuotaSupport(Q,I,R,roles,h){
  const U=new Set(Q),plus=(a,b)=>Math.min(4,a+b);
  function put(M,u,f){if(!M.has(u)||M.get(u)<f)M.set(u,f)}
  return roles.map(([a,b],i)=>{
    const A=new Map(),B=new Map();
    for(const v of I.out[a])if(U.has(v))put(A,v,plus(0,R.pay(a,v)));
    for(const v of I.inc[b])if(U.has(v))put(B,v,plus(0,R.pay(v,b)));
    for(const u of Q)if(A.has(u))for(const v of I.out[u])if(U.has(v))put(A,v,plus(A.get(u),R.pay(u,v)));
    for(let k=Q.length-1;k>=0;--k){
      const v=Q[k];if(B.has(v))for(const u of I.inc[v])if(U.has(u))put(B,u,plus(R.pay(u,v),B.get(v)));
    }
    return new Set(Q.filter(v=>A.has(v)&&B.has(v)&&plus(A.get(v),B.get(v))>=h[i]));
  });
}
function osProjection(Q,F,roles,V,lo,hi){
  const {I,R,d}=F,plus=(a,b)=>Math.min(4,a+b),own=new Map(Q.map(v=>[v,0]));
  for(const A of V)for(const v of A)own.set(v,own.get(v)+1);
  const B=new Set(Q.filter(v=>own.get(v)>0&&lo<=R.p[v]&&R.p[v]<=hi));
  if(Q.some(v=>own.get(v)>1&&!B.has(v)))return null;
  const layers=Array.from({length:Math.max(0,hi-lo+1)},()=>[]);
  for(const v of B)layers[R.p[v]-lo].push(v);
  const touches=(u,v)=>I.label.has(u+","+v)&&R.p[v]===R.p[u]+1,
    edges=layers.slice(0,-1).map((X,j)=>X.flatMap(u=>layers[j+1].flatMap(v=>touches(u,v)?[[u,v]]:[]))),
    entry=[],exit=[],solo=[];
  let shape=true;
  for(let i=0;i<roles.length;++i){
    const [a,b]=roles[i],W=V[i],X=Q.filter(v=>W.has(v)&&B.has(v)),P=Q.filter(v=>W.has(v)&&!B.has(v)),
      ent=new Map(),ext=new Map();
    let pure=null;
    for(const x of [a,...X]){
      const D=new Map(),Y=new Map();
      function offer(u,Z){
        for(const v of I.out[u]){
          if((v!==b&&!W.has(v))||(u===a&&v===b))continue;
          const f=plus(Z.c,R.pay(u,v)),N=(v===b||B.has(v))?Y:D;
          if(!N.has(v)||N.get(v).c<f)N.set(v,{c:f,P:Z.P.concat(v)});
        }
      }
      offer(x,{c:0,P:[x]});for(const u of P)if(D.has(u))offer(u,D.get(u));
      for(const [v,Z] of Y){
        if(x===a&&v===b)pure=Z;
        else if(x===a){if(R.p[v]!==lo)shape=false;ent.set(v,Z)}
        else if(v===b){if(R.p[x]!==hi)shape=false;ext.set(x,Z)}
        else if(R.p[v]!==R.p[x]+1||Z.c!==0||Z.P.length!==2||d.rank[x]>=d.rank[v])shape=false;
      }
    }
    entry.push(ent);exit.push(ext);solo.push(pure);
  }
  return shape?{B,layers,edges,entry,exit,solo,lo,hi}:null;
}
function btPacketData(C,J,h,stat){
  const l=C.edges.length,V=[],layers=[];
  function node(){const k=V.length;V.push({adj:[],ports:[]});return k}
  for(let j=0;j<l;++j){
    const L=new Map(),R=new Map(),out=new Map(),inc=new Map(),D=new Set();
    for(const [u,v] of C.edges[j]){
      const key=u+","+v;if(D.has(key))continue;D.add(key);
      if(!L.has(u))L.set(u,[]);if(!R.has(v))R.set(v,[]);
      L.get(u).push(v);R.get(v).push(u);
    }
    for(const a of L.keys())if(!out.has(a)){
      const k=node(),U=[a],W=[];out.set(a,k);
      for(let q=0;q<U.length;++q)for(const v of L.get(U[q]))if(!inc.has(v)){
        inc.set(v,k);W.push(v);
        for(const u of R.get(v))if(!out.has(u)){out.set(u,k);U.push(u)}
      }
      if(U.some(u=>W.some(v=>!D.has(u+","+v)))){++stat.nonComplete;return {status:"OPEN",why:"noncomplete packet"}}
    }
    layers.push({out,inc});
  }
  const cell=new Map(),port=new Map(),all=(1n<<BigInt(J.length))-1n;
  for(let j=1;j<l;++j)for(const u of C.layers[j]){
    const a=layers[j-1].inc.get(u),b=layers[j].out.get(u);
    if(a===undefined||b===undefined)continue;
    const key=a+","+b;
    if(!cell.has(key)){
      const E={a,b,row:j,labels:[],allow:all};cell.set(key,E);V[a].adj.push(E);V[b].adj.push(E);
    }
    cell.get(key).labels.push(u);
  }
  for(const side of [0,1]){
    const row=side?l:0,M=side?layers[l-1].inc:layers[0].out,T=side?C.exit:C.entry;
    for(const u of C.layers[row]){
      const a=M.get(u);if(a===undefined)continue;
      let mask=0n;
      for(let k=0;k<J.length;++k)if(T[J[k]].get(u)?.c>=h[2*k+side])mask|=1n<<BigInt(k);
      if(!mask)continue;
      const key=side+","+a+","+mask.toString();
      if(!port.has(key)){
        const E={side,row,labels:[],allow:mask};port.set(key,E);V[a].ports.push(E);
      }
      port.get(key).labels.push(u);
    }
  }
  return {status:"DATA",V,cell:[...cell.values()],all};
}
function btStats(){
  return {queries:0,localRows:0,yes:0,no:0,nonComplete:0,notRecognized:0,minorCertificate:0,chordCertificate:0,
    maxWidth:0,bags:0,largestBag:0,rootComponents:0,maxCells:0,maxPacketNodes:0,totalDP:0,maxCycleRank:0};
}
function cdStats(){
  return {queries:0,yes:0,no:0,localRows:0,nonComplete:0,overCap:0,soloMissing:0,
    maxRawThin:0,maxDebt:0,maxCells:0,nodes:0,overflows:0,maxDepth:0,terminalRejected:0,
    greedyTerminal:0,colorCalls:0,colorMaps:0,colorStatePeak:0,pathsRebuilt:0};
}
function cdData(G,r,stat){
  const D=G.V.map(()=>({o:[],i:[]})),entry=Array.from({length:r},()=>[]),exit=Array.from({length:r},()=>[]),
    mask=Array(G.cell.length).fill(0n);
  for(let e=0;e<G.cell.length;++e){
    const E=G.cell[e];D[E.a].o.push(e);D[E.b].i.push(e);
  }
  for(let u=0;u<G.V.length;++u)for(const E of G.V[u].ports)for(let i=0;i<r;++i)if(E.allow&(1n<<BigInt(i)))
    for(const label of E.labels)(E.side?exit:entry)[i].push({u,label});
  function reach(from,reverse){
    const S=new Set(from.map(e=>e.u)),W=[...S];
    for(let j=0;j<W.length;++j)for(const e of reverse?D[W[j]].i:D[W[j]].o){
      const E=G.cell[e],v=reverse?E.a:E.b;
      if(!S.has(v)){S.add(v);W.push(v)}
    }
    return S;
  }
  const F=entry.map(P=>reach(P,false)),B=exit.map(P=>reach(P,true));
  for(let i=0;i<r;++i)if(!exit[i].some(E=>F[i].has(E.u))){++stat.soloMissing;return null}
  let debt=0,raw=0;const count=[];
  for(let a=0;a<G.cell.length;++a){
    const E=G.cell[a];let n=0;
    for(let i=0;i<r;++i)if(F[i].has(E.a)&&B[i].has(E.b)){mask[a]|=1n<<BigInt(i);++n}
    debt+=Math.max(0,n-E.labels.length);raw+=Number(E.labels.length<r);count.push(n);
  }
  stat.maxDebt=Math.max(stat.maxDebt,debt);stat.maxRawThin=Math.max(stat.maxRawThin,raw);
  stat.maxCells=Math.max(stat.maxCells,G.cell.length);
  return {D,entry,exit,mask,count,debt,raw};
}
function zbStats(){
  return {...cdStats(),largeMask:0,timeOverlap:0,bagUnknown:0,zoneCount:0,serialEdges:0,terminalEdges:0,
    width:0,maxDomain:0,domainRecords:0,localTuple:0,cspProbes:0,cspMessages:0,probeScope:btStats()};
}
function ovStats(){
  return {...zbStats(),primitive:0,merged:0,maxOwner:0,oversize:0,closures:0,runClosures:0};
}
function srStats(){
  return {...ovStats(),separators:0,separatorOver:0,unknownPort:0,footprintMasks:0,maxOptional:0,
    reserved:0,resChecks:0,maxPieceRoles:0,maxPieces:0,endpointCombos:0,chosen:[]};
}
function afStats(){
  return {...srStats(),nonLaminar:0,unsafeHole:0,maxDepth:0,maxChildren:0,maxTable:0,peakRoles:0,
    colorScans:0,tables:0,joins:0,maxSeparator:0,covered:0,maxPuncture:0,maxDirect:0,punctureOver:0,ledgerTables:0,ledgerReuse:0,pinChoices:0,realLedger:0,rawLedger:0,ignored:0,maxEffect:0,profileContexts:0,effectOver:0,overGrandchild:0,frontierOver:0,maxFrontier:0,maxVector:0,gapRecords:0,dominance:0};
}
function mcStats(){
  return {...afStats(),variables:0,realFactors:0,capacityFactors:0,serialFactors:0,terminalFactors:0,maxArity:0,
    markerWidth:0,wordSteps:0,maxDomain:0,foundOrder:0,orderUnknown:0};
}
function mbStats(){
  return {...mcStats(),bankQueries:0,banks:0,peakBankRoles:0,openPorts:0,openBanks:0,noMatch:0,
    pairTests:0,pairFits:0,matchingAugment:0,routeTransitions:0};
}
function bkStats(){
  return {...mbStats(),closedPorts:0,nonRectangle:0,totalRoster:0,rosterYes:0,laminar:0,forests:0,
    incidenceOpen:0,portFailure:0,free:0,portOptions:0,multiPacketPorts:0};
}
function bkLayout(G,U,l,r,bound){
  const hard=[],which=G.cell.map(()=>-1),left=Array.from({length:r},()=>new Set()),right=left.map(()=>new Set());
  for(let e=0;e<G.cell.length;++e)if(U.count[e]>G.cell[e].labels.length)hard.push(e);
  if(!hard.length){
    for(let i=0;i<r;++i){
      const bit=1n<<BigInt(i);
      for(const {u} of U.entry[i])if(l===1?U.exit[i].some(A=>A.u===u):U.D[u].o.some(e=>U.mask[e]&bit)){
        left[i].add(u);right[i].add(u);
      }
    }
    return {status:"FREE",a:0,b:0,left,right,which,bank:[]};
  }
  let a=l,b=-1;
  for(const e of hard){a=Math.min(a,G.cell[e].row-1);b=Math.max(b,G.cell[e].row)}
  const par=G.V.map((_,u)=>u),size=par.map(()=>1);
  function root(u){while(par[u]!==u){par[u]=par[par[u]];u=par[u]}return u}
  const inner=(E,e)=>a<E.row&&E.row<=b&&U.count[e]>0;
  G.cell.forEach((E,e)=>{
    if(!inner(E,e))return;let u=root(E.a),v=root(E.b);if(u===v)return;
    if(size[u]<size[v])[u,v]=[v,u];par[v]=u;size[u]+=size[v];
  });
  const ids=new Map(),bank=[];
  G.cell.forEach((E,e)=>{
    if(!inner(E,e))return;const v=root(E.a);
    if(!ids.has(v)){ids.set(v,bank.length);bank.push({mask:0n,I:[],sets:new Map()})}
    const z=ids.get(v);which[e]=z;bank[z].mask|=U.mask[e];
    if(E.row===a+1||E.row===b)for(let i=0;i<r;++i)if(U.mask[e]&(1n<<BigInt(i))){
      if(E.row===a+1)left[i].add(E.a);if(E.row===b)right[i].add(E.b);
    }
  });
  for(const B of bank)for(let i=0;i<r;++i)if(B.mask&(1n<<BigInt(i)))B.I.push(i);
  const max=bank.reduce((m,B)=>Math.max(m,B.I.length),0);
  if(max>bound)return {status:"OPEN",why:"actual bank exceeds true named roster bound",max};
  need(left.every(Q=>Q.size)&&right.every(Q=>Q.size)&&hard.every(e=>which[e]>=0),
    "actual full solo support induces both physical boundary packets for every required name");
  return {status:"BANKS",a,b,left,right,which,bank,max};
}
function bkNet(){
  const A=[],node=()=>{A.push([]);return A.length-1},s=node(),t=node();
  function edge(a,b,cap){
    const E={to:b,c:cap,r:A[b].length},F={to:a,c:0,r:A[a].length};A[a].push(E);A[b].push(F);return E;
  }
  function run(){
    let q=0;
    for(;;){
      const P=A.map(()=>null),W=[s];P[s]=[-1,-1];
      for(let j=0;j<W.length&&!P[t];++j)for(let k=0;k<A[W[j]].length;++k){
        const E=A[W[j]][k];if(E.c&&!P[E.to]){P[E.to]=[W[j],k];W.push(E.to)}
      }
      if(!P[t])return q;
      for(let u=t;u!==s;){const [v,k]=P[u],E=A[v][k];--E.c;++A[u][E.r].c;u=v}
      ++q;
    }
  }
  return {node,edge,run,s,t};
}
function bkPortSide(G,U,L,side,r,stat){
  const rows=side?U.exit:U.entry,cut=side?L.b:L.a,marks=side?L.right:L.left,Q=[],choice=[];
  let rectangle=true;
  const N=bkNet(),dest=new Map();
  for(let i=0;i<r;++i){
    const z=N.node(),bit=1n<<BigInt(i),needles=marks[i],seen=new Map();
    N.edge(N.s,z,1);Q[i]=[];choice[i]=[];
    for(const P of rows[i]){
      if(!seen.has(P.u)){
        const V=[P.u],S=new Set(V);
        for(let j=0;j<V.length;++j)for(const e of side?U.D[V[j]].i:U.D[V[j]].o){
          const E=G.cell[e],v=side?E.a:E.b;
          if(!(U.mask[e]&bit)||(side?E.row<=cut:E.row>cut)||S.has(v))continue;
          S.add(v);V.push(v);
        }
        let n=0;for(const u of needles)if(S.has(u))++n;seen.set(P.u,n);
      }
      const n=seen.get(P.u);if(!n)continue;
      if(n!==needles.size)rectangle=false;
      Q[i].push(P);++stat.portOptions;
      if(!dest.has(P.label)){const v=N.node();N.edge(v,N.t,1);dest.set(P.label,v)}
      choice[i].push({P,E:N.edge(z,dest.get(P.label),1)});
    }
    if(new Set(Q[i].map(A=>A.u)).size>1)++stat.multiPacketPorts;
  }
  const matching=N.run()===r;
  const chosen=matching?choice.map(A=>A.find(B=>!B.E.c).P):null;
  need(!chosen||new Set(chosen.map(P=>P.label)).size===r,"one globally matched distinct literal terminal per actual named role");
  return {rectangle,matching,chosen,Q};
}
function bkWalk(G,U,i,a,b,lo,hi){
  const bit=1n<<BigInt(i),P=new Map([[a,-1]]),Q=[a];
  for(let k=0;k<Q.length&&!P.has(b);++k)for(const e of U.D[Q[k]].o){
    const E=G.cell[e];if(E.row<=lo||E.row>hi||!(U.mask[e]&bit)||P.has(E.b))continue;P.set(E.b,e);Q.push(E.b);
  }
  need(P.has(b),"exact rectangle fringe reattaches the chosen original literal port");
  const L=[];for(let u=b;u!==a;){const e=P.get(u);L.push(e);u=G.cell[e].a}
  return L.reverse();
}
function csStats(){return {...bkStats(),ownerOpen:0,commonOpen:0,networkNodes:0,networkArcs:0,coupled:0,mixed:0,cutNo:0}}
function csBanks(G,U,L,r){
  const index=new Map(),out=[];
  function make(I){return {I,A:[new Map(I.map(i=>[i,new Set()])),new Map(I.map(i=>[i,new Set()]))],cells:[]}}
  if(L.status==="FREE"){
    for(let i=0;i<r;++i)for(const u of L.left[i]){
      if(!index.has(u)){index.set(u,out.length);out.push(make([]))}
      const B=out[index.get(u)];B.I.push(i);B.A[0].set(i,new Set([u]));B.A[1].set(i,new Set([u]));
    }
  }else{
    L.bank.forEach(B=>out.push(make(B.I)));
    for(let e=0;e<G.cell.length;++e)if(L.which[e]>=0){
      const B=out[L.which[e]],E=G.cell[e];B.cells.push(e);
      if(E.row===L.a+1||E.row===L.b)for(const i of B.I)if(U.mask[e]&(1n<<BigInt(i))){
        if(E.row===L.a+1)B.A[0].get(i).add(E.a);if(E.row===L.b)B.A[1].get(i).add(E.b);
      }
    }
  }
  function same(A,B){return A.size===B.size&&[...A].every(x=>B.has(x))}
  for(const B of out){
    need(B.I.length&&B.I.every(i=>B.A[0].get(i).size&&B.A[1].get(i).size),"all native bank names have actual viable boundary packets on both sides");
    B.common=B.A.map(A=>{const X=A.get(B.I[0]);return B.I.every(i=>same(X,A.get(i)))?X:null});
  }
  return out;
}
function ttStats(){return {...csStats(),typeOpen:0,pairOpen:0,pairProbes:0,swaps:0,countNo:0,fixed:0,typedRoster:0,fullTries:0,firstOpen:null}}
function ttLayout(G,U,l,r,full){
  if(!full)return bkLayout(G,U,l,r,r);
  const a=0,b=l-1,which=G.cell.map(()=>-1),parent=G.V.map((_,u)=>u),ids=new Map(),bank=[],
    left=Array.from({length:r},()=>new Set()),right=left.map(()=>new Set());
  function root(u){while(parent[u]!==u){parent[u]=parent[parent[u]];u=parent[u]}return u}
  G.cell.forEach((E,e)=>{if(U.count[e])parent[root(E.a)]=root(E.b)});
  G.cell.forEach((E,e)=>{
    if(!U.count[e])return;const u=root(E.a);
    if(!ids.has(u)){ids.set(u,bank.length);bank.push({mask:0n,I:[]})}
    const k=ids.get(u);which[e]=k;bank[k].mask|=U.mask[e];
    if(E.row===1||E.row===b)for(let i=0;i<r;++i)if(U.mask[e]&(1n<<BigInt(i))){
      if(E.row===1)left[i].add(E.a);if(E.row===b)right[i].add(E.b);
    }
  });
  for(const B of bank)for(let i=0;i<r;++i)if(B.mask&(1n<<BigInt(i)))B.I.push(i);
  return {status:"BANKS",a,b,which,bank,left,right};
}
function ttTypes(B){
  const P=[],kind=new Map(),names=new Map();
  for(const i of B.I){
    const E=B.A[1].get(i),key=[...E].sort((a,b)=>a-b).join(",");
    if(!names.has(key)){names.set(key,P.length);P.push({end:E,start:new Set(),I:[]})}
    const t=names.get(key),Z=P[t];kind.set(i,t);Z.I.push(i);
    for(const u of B.A[0].get(i))Z.start.add(u);
  }
  return {P,kind};
}
function mtStats(){return {...ttStats(),typeArrows:0,cycles:0,planSwaps:0,maxTypes:0,certPairs:0}}
function adStats(){return {...mtStats(),badArrows:0,badCycles:0,adjacentSwaps:0,swapLayers:[]}}
function jvStats(){return {...adStats(),oldBad:0,removedBad:0,helperJobs:0,helperProbes:0,helperStates:0,forceOpen:0}}
function ghStats(){return {...jvStats(),pairStates:0,pairSteps:0,profiles:0,helperFlows:0,unknown:0,maxCells:0,maxSeams:0}}
function ghPair(G,U,L,k,A,B,X,Y,stat){
  const layers=[],K=(a,b)=>a+","+b;let S=new Map();
  for(const a of A)for(const b of B)if(a!==b)S.set(K(a,b),{a,b,next:[],good:false});
  layers.push(S);
  for(let j=L.a+1;j<=L.b;++j){
    const T=new Map();
    for(const p of S.values())for(const e of U.D[p.a].o)if(L.which[e]===k&&G.cell[e].row===j){
      for(const f of U.D[p.b].o)if(L.which[f]===k&&G.cell[f].row===j){
        const a=G.cell[e].b,b=G.cell[f].b;++stat.pairSteps;if(a===b)continue;
        const key=K(a,b);
        if(!T.has(key))T.set(key,{a,b,next:[],good:false});
        p.next.push({e,f,q:T.get(key)});
      }
    }
    layers.push(T);S=T;stat.pairStates+=S.size;
  }
  for(const p of S.values())p.good=X.has(p.a)&&Y.has(p.b);
  const live=new Set();
  for(let j=layers.length-1;j>0;){
    for(const p of layers[--j].values())for(const {e,f,q} of p.next)if(q.good){p.good=true;live.add(e);live.add(f)}
  }
  return {first:[...layers[0].values()].filter(p=>p.good),live};
}
function ghHelperMask(G,U,L,k,B,T,H,left){
  const out=G.cell.map(()=>0),end=new Set(T.P.flatMap((A,t)=>left[t]>0?[...A.end]:[]));
  function reach(S,back){
    const Q=[...S],X=new Set(Q);
    for(let j=0;j<Q.length;++j)for(const e of back?U.D[Q[j]].i:U.D[Q[j]].o)if(L.which[e]===k){
      const E=G.cell[e],u=back?E.a:E.b;if(!X.has(u)){X.add(u);Q.push(u)}
    }
    return X;
  }
  const Z=reach(end,true);
  for(const h of H){
    const X=reach(B.A[0].get(h),false);
    for(const e of B.cells)if(X.has(G.cell[e].a)&&Z.has(G.cell[e].b))++out[e];
  }
  return out;
}
function ghHelpers(G,U,L,k,B,T,H,left,M,bit,stat){
  if(!H.length)return [];
  ++stat.helperFlows;const N=bkNet(),V=new Map(),F=[[],[]],sources=[],
    node=()=>{const u=N.node();F[u]=[];return u};
  function v(a){if(!V.has(a))V.set(a,node());return V.get(a)}
  function add(u,w,c,meta){if(c){const E=N.edge(u,w,c);F[u].push({w,E,c,...meta})}}
  for(const e of B.cells){
    const E=G.cell[e],z=bit.get(e)??0n;
    add(v(E.a),v(E.b),E.labels.length-Number(!!(M&z)),{cell:e});
  }
  for(let a=0;a<T.P.length;++a)if(left[a]){
    const u=node();add(u,N.t,left[a],{type:a});
    for(const t of T.P[a].end)add(v(t),u,H.length,{end:t});
  }
  for(const i of H){
    const z=node();sources.push(z);add(N.s,z,1,{});
    for(const a of B.A[0].get(i))add(z,v(a),1,{start:a});
  }
  if(N.run()!==H.length)return null;
  for(const A of F)for(const E of A)E.rest=E.c-E.E.c;
  return sources.map((u,j)=>{
    const cells=[],node=[];let assign=-1;
    for(let k=0;u!==N.t;++k){
      need(k<F.length,"positive helper flow is a real forward word in its named original bank");
      const E=F[u].find(e=>e.rest);need(E,"unit helper source remains owned by that role");--E.rest;u=E.w;
      if(E.start!==undefined)node.push(E.start);
      if(E.cell!==undefined){cells.push(E.cell);node.push(G.cell[E.cell].b)}
      if(E.end!==undefined)need(E.end===node.at(-1),"actual helper ending packet");
      if(E.type!==undefined)assign=E.type;
    }
    need(assign>=0&&cells.length===L.b-L.a&&T.P[assign].end.has(node.at(-1)),"remaining bucket records actual helper end type");
    return {i:H[j],cells,node,assign};
  });
}
const bkAudit={checks:0,native:0,physicalStates:0,physicalProbes:0,wholePaths:0,literalTapes:0};
function bkEq(a,b,w){
  ++bkAudit.checks;need(JSON.stringify(a)===JSON.stringify(b),w+" "+JSON.stringify({a,b}));
}
function bkWorld(K,A,en,ex,r){
  const p=r-1,s=0,t=r,T=Array.from({length:r},(_,i)=>[i,i+1]);let n=r+1;
  const L=K.map(k=>Array.from({length:k},()=>[])),R=L.map(X=>X.map(()=>[])),rows=[],E=[],cells=[],start=[],stop=[];
  rows.push(en.flatMap(([g,I,c])=>Array.from({length:c},()=>{const u=n++;L[0][g].push(u);start.push({u,I});return u})));
  for(let j=0;j<A.length;++j){
    const Q=[];
    for(const [u,v,c] of A[j]){
      const labels=Array.from({length:c},()=>{const w=n++;R[j][u].push(w);L[j+1][v].push(w);Q.push(w);return w});
      cells.push({j,u,v,labels});
    }
    rows.push(Q);
  }
  rows.push(ex.flatMap(([g,I,c])=>Array.from({length:c},()=>{const u=n++;R.at(-1)[g].push(u);stop.push({u,I});return u})));
  for(let j=0;j<K.length;++j)for(let k=0;k<K[j];++k){
    need(L[j][k].length&&R[j][k].length,"every fixture packet has actual nonempty physical faces");
    for(const u of L[j][k])for(const v of R[j][k])E.push([u,v]);
  }
  const z=n++,y=n++,w=n++;
  E.push([s,z],[s,y],[s,w],[y,w]);
  for(const {u,I} of start){
    E.push([z,u]);if(I.includes(0))E.push([w,u]);for(const i of I)if(i)E.push([i,u]);
  }
  for(const {u,I} of stop)for(const i of I)E.push([u,i+1]);
  for(let i=1;i<r;++i)for(let j=0;j<=p;++j){E.push([i,n],[n,i]);++n}
  const G=graph(n,E),Q=idx(G),F=roleFeePrepare(G,s,t,p),J=T.map((_,i)=>i),h=J.flatMap(i=>[i===0?1:i===1?3:0,0]),
    U=F.Q.find(A=>A.includes(rows[0][0])),V=roleQuotaSupport(U,Q,F.R,T,J.map(()=>0)),
    C=osProjection(U,F,T,V,F.R.p[rows[0][0]],F.R.p[rows.at(-1)[0]]);
  bkEq([F.F,F.D,h.reduce((a,b)=>a+b,0)],[J.slice(1),K.length+3,4],"actual feedback, original D, and an actual total-four quota");
  need(C&&C.layers.length===rows.length,"genuine source-tight shared slab from original support");
  return {G,Q,F,J,h,s,t,p,T,C,cells,start,stop,rows};
}
function rbHelper(G,L,k,b,start,finish){
  const V=G.V.length,E=new Set(b.cells),o=Array.from({length:V},()=>[]),i=o.map(()=>[]);
  for(const e of E){
    const A=G.cell[e];
    need(L.which[e]===k&&A.labels.length>0,"actual bank membership and genuine unit helper reservoirs");
    o[A.a].push(e);i[A.b].push(e);
  }
  return {G,E,o,i,start:[...start],finish:new Set(finish)};
}
function rbWord(M,forbid,allow=M.E,from=M.start,to=M.finish){
  const P=new Map(from.map(u=>[u,null])),Q=from.slice();
  for(let j=0;j<Q.length;++j){
    const u=Q[j];if(to.has(u)){
      const A=[];for(let v=u;P.get(v)!==null;){const e=P.get(v);A.push(e);v=M.G.cell[e].a}
      A.reverse();return {cells:A,node:[A.length?M.G.cell[A[0]].a:u,...A.map(e=>M.G.cell[e].b)]};
    }
    for(const e of M.o[u])if(allow.has(e)&&!forbid.has(e)){
      const {b}=M.G.cell[e];if(!P.has(b)){P.set(b,e);Q.push(b)}
    }
  }
  return null;
}
function rbReach(M,S,forbid,reverse=false){
  const Q=[...S],R=new Set(Q);
  for(let j=0;j<Q.length;++j)for(const e of (reverse?M.i:M.o)[Q[j]])if(!forbid.has(e)){
    const V=reverse?M.G.cell[e].a:M.G.cell[e].b;
    if(!R.has(V)){R.add(V);Q.push(V)}
  }
  return R;
}
function rbBoundary(M,W){
  const exposed=new Set(W);
  need(exposed.size===W.length&&W.every(e=>M.E.has(e)&&M.G.cell[e].labels.length>0),"only actual physical footprint cells in each named solo projection");
  const empty=rbWord(M,exposed),calls={singleton:0,mandatory:0};
  if(empty)return {status:"OK",groups:[{Gamma:[],word:empty}],S:[],components:0,calls};
  const S=new Set(),groups=[];
  for(const e of W){
    const D=new Set(W);D.delete(e);++calls.singleton;
    const word=rbWord(M,D);
    if(word){
      need(word.cells.includes(e),"no zero-reservation witness remains hidden");
      S.add(e);groups.push({Gamma:[e],word});
    }
  }
  const X=rbReach(M,M.start,S),Y=rbReach(M,M.finish,S,true),live=[...M.E].filter(e=>{
    const A=M.G.cell[e];return !S.has(e)&&X.has(A.a)&&Y.has(A.b);
  }),marks=live.filter(e=>exposed.has(e));
  if(!marks.length){
    need(!rbWord(M,S),"if no remaining live markers, every surviving path would be a zero-marker witness");
    return {status:"OK",groups,S:[...S],components:0,calls};
  }
  const lo=marks.reduce((j,e)=>Math.min(j,M.G.cell[e].row),Infinity),hi=marks.reduce((j,e)=>Math.max(j,M.G.cell[e].row),-Infinity),
    V=M.G.V.map(()=>[]),alive=new Set(),starts=new Set(),stops=new Set(),seen=new Set();
  for(const e of live){
    const A=M.G.cell[e];if(lo<=A.row&&A.row<=hi){
      V[A.a].push(e);V[A.b].push(e);alive.add(A.a);alive.add(A.b);
      if(A.row===lo)starts.add(A.a);if(A.row===hi)stops.add(A.b);
    }
  }
  let components=0;
  for(const u of alive)if(!seen.has(u)){
    const take=new Set(),Q=[u],edges=new Set();seen.add(u);take.add(u);++components;
    for(let j=0;j<Q.length;++j)for(const e of V[Q[j]]){
      edges.add(e);
      const E=M.G.cell[e],v=E.a===Q[j]?E.b:E.a;
      if(!seen.has(v)){seen.add(v);take.add(v);Q.push(v)}
    }
    const Gamma=[...edges].filter(e=>exposed.has(e)),from=[...starts].filter(v=>take.has(v)),to=new Set([...stops].filter(v=>take.has(v))),
      mid=rbWord(M,S,edges,from,to);
    need(mid&&from.length&&to.size,"each fully helper-live component has both actual trimmed physical sides");
    for(const e of Gamma){
      ++calls.mandatory;
      const bypass=rbWord(M,new Set([e]),edges,from,to);
      if(bypass)return {status:"OPEN",why:"one real live component has an avoidable marker",marker:e,bypass,S:[...S],components,calls};
    }
    const a=rbWord(M,S,M.E,M.start,new Set([mid.node[0]])),
      b=rbWord(M,S,M.E,[mid.node.at(-1)],M.finish);
    need(a&&b&&a.cells.concat(b.cells).every(e=>!exposed.has(e)),"true attachable marker-free fringes on both real rank cuts");
    const word={cells:a.cells.concat(mid.cells,b.cells),node:a.node.concat(mid.node.slice(1),b.node.slice(1))};
    need(word.cells.filter(e=>exposed.has(e)).length===Gamma.length,"every actual marker of its retained component is used");
    groups.push({Gamma,word});
  }
  return {status:"OK",groups,S:[...S],components,calls};
}
function rbPair(P,L,forbid){
  let Q=P.first.map(p=>({p,prev:null,X:null}));
  for(let j=L.a;j<L.b;++j){
    const next=new Map();
    for(const q of Q)for(const X of q.p.next)if(X.q.good&&!forbid.has(X.e)&&!forbid.has(X.f)&&!next.has(X.q))
      next.set(X.q,{p:X.q,prev:q,X});
    Q=[...next.values()];
  }
  if(!Q.length)return null;
  let q=Q[0];const U=[],V=[];
  while(q.prev){U.push(q.X.e);V.push(q.X.f);q=q.prev}
  return {words:[U.reverse(),V.reverse()],root:[q.p.a,q.p.b]};
}
// Actual typed group incidence and chronological loss hulls.
function fxBuild(G,U,L,k,b,T,i,j,ty,uy,pMax,wMax){
  const P=ghPair(G,U,L,k,b.A[0].get(i),b.A[0].get(j),T.P[ty].end,T.P[uy].end,ghStats()),
    H=b.I.filter(u=>u!==i&&u!==j),h=H.length,left=T.P.map((A,t)=>A.I.length-Number(t===ty)-Number(t===uy));
  if(!P.first.length)return {status:"NONE",why:"no actual packet-disjoint chronological pair"};
  need(left.every(n=>n>=0)&&left.reduce((a,b)=>a+b,0)===h,"actual remaining type slots");
  const K=ghHelperMask(G,U,L,k,b,T,H,left),delta=G.cell.map(()=>0),M=rbHelper(G,L,k,b,[],[]);
  for(let t=0;t<left.length;++t)if(left[t]){
    const A=rbReach(M,T.P[t].end,new Set(),true);for(const e of b.cells)if(A.has(G.cell[e].b))delta[e]+=left[t];
  }
  const Z=b.cells.filter(e=>G.cell[e].labels.length<Math.min(K[e],delta[e])+Number(P.live.has(e))),
    legacy=b.cells.filter(e=>G.cell[e].labels.length<K[e]+Number(P.live.has(e))),
    entries=[],entry=new Map(),groups=[],canon=new Map(),owner=new Map(),sign=[],index=new Map(),calls=[];
  for(const i of H){
    const S=[...b.A[0].get(i)].sort((a,b)=>a-b),q=S.join(",");
    if(!entry.has(q)){entry.set(q,entries.length);entries.push({S,I:[]})}entries[entry.get(q)].I.push(i);
  }
  for(let a=0;a<entries.length;++a)for(let t=0;t<left.length;++t)if(left[t]){
    const E=entries[a],kit=rbBoundary(rbHelper(G,L,k,b,E.S,T.P[t].end),Z);
    calls.push({a,t,status:kit.status,groups:kit.groups?.length??null});
    if(kit.status!=="OK")return {status:"OPEN",why:"one true entry/type solo marker certificate failed",calls};
    for(const X of kit.groups){
      const C=X.Gamma.slice().sort((a,b)=>a-b),q=C.join(",");
      if(!canon.has(q)){
        const n=groups.length;canon.set(q,n);groups.push({C,words:new Map(),I:new Set(),T:new Set()});
        for(const e of C){
          if(owner.has(e))return {status:"OPEN",why:"different actual footprint groups overlap",e};
          owner.set(e,n);
        }
      }
      const F=groups[canon.get(q)];F.words.set(a+","+t,X.word);F.I.add(a);F.T.add(t);
    }
  }
  const variable=new Map(),staticCap=[],close=Array.from({length:L.b+1},()=>[]);
  for(let g=0;g<groups.length;++g){
    const A=groups[g],I=[...A.I].sort((a,b)=>a-b),O=[...A.T].sort((a,b)=>a-b),key=I.join(",")+";"+O.join(",");
    if(I.some(i=>O.some(t=>!A.words.has(i+","+t))))return {status:"OPEN",why:"actual group compatibility is not rectangular"};
    if(!index.has(key)){index.set(key,sign.length);sign.push({I,T:O});staticCap.push(0)}
    A.s=index.get(key);A.d=A.C.reduce((n,e)=>Math.min(n,G.cell[e].labels.length),h);
    const E=A.C.filter(e=>P.live.has(e)&&G.cell[e].labels.length===A.d);
    if(!E.length){staticCap[A.s]=Math.min(h,staticCap[A.s]+A.d);continue}
    A.lo=E.reduce((n,e)=>Math.min(n,G.cell[e].row),Infinity);A.hi=E.reduce((n,e)=>Math.max(n,G.cell[e].row),-Infinity);
    close[A.hi].push(g);
    for(const e of E){need(!variable.has(e),"distinct real bottleneck loss cells");variable.set(e,g)}
  }
  const open=Array.from({length:L.b+1},(_,j)=>groups.flatMap((A,g)=>A.lo<=j&&j<A.hi?[g]:[])),
    w=open.reduce((n,A)=>Math.max(n,A.length),0),Q={p:sign.length,w,groups:groups.length,calls,legacy:legacy.length,marked:Z.length};
  if(sign.length>pMax||w>wMax)return {status:"OPEN",why:"actual signature or open-group geometry exceeds certified width",Q};
  return {status:"DATA",G,U,L,k,b,T,P,H,roles:[i,j],types:[ty,uy],entries,h,left,groups,sign,staticCap,variable,close,open,Q,Z,legacy};
}
// Exact per-signature integral flow after the real ordinal pair sweep.
function fxSupply(F,Q){
  const S=new Set(Q.map(e=>F.variable.get(e)));S.delete(undefined);
  const totals=F.sign.map(()=>0),cap=F.groups.map((A,g)=>A.d-Number(S.has(g)));
  F.groups.forEach((A,g)=>totals[A.s]=Math.min(F.h,totals[A.s]+cap[g]));
  return {totals,cap};
}
function fxFlow(F,c){
  const N=bkNet(),E=F.entries.map(()=>N.node()),U=F.sign.map(()=>N.node()),V=F.sign.map(()=>N.node()),B=F.left.map(()=>N.node()),
    input=[],output=[];
  F.entries.forEach((A,i)=>N.edge(N.s,E[i],A.I.length));F.left.forEach((n,t)=>{if(n)N.edge(B[t],N.t,n)});
  for(let j=0;j<F.sign.length;++j){
    const A=F.sign[j];N.edge(U[j],V[j],c[j]);
    input.push(A.I.map(i=>({i,a:N.edge(E[i],U[j],F.h)})));
    output.push(A.T.map(t=>({t,a:N.edge(V[j],B[t],F.h)})));
  }
  if(N.run()!==F.h)return null;
  return {input:input.map(A=>A.map(({i,a})=>[i,F.h-a.c])),output:output.map(A=>A.map(({t,a})=>[t,F.h-a.c]))};
}
function fxRecover(F,P,v,c){
  const {G,b,T,L}=F,S=F.entries.map(A=>A.I.slice()),used=c.slice(),
    words=P.words.map((cells,j)=>({i:F.roles[j],assign:F.types[j],cells,node:[P.root[j],...cells.map(e=>G.cell[e].b)]}));
  for(let s=0;s<F.sign.length;++s){
    const ii=v.input[s].flatMap(([i,n])=>Array(n).fill(i)),oo=v.output[s].flatMap(([t,n])=>Array(n).fill(t));
    need(ii.length===oo.length,"same aggregate actual signature supply at both ends");
    let g=0;
    for(let j=0;j<ii.length;++j){
      while(g<F.groups.length&&(!used[g]||F.groups[g].s!==s))++g;
      need(g<F.groups.length,"positive true capacity in a compatible original group");
      const A=F.groups[g],P=A.words.get(ii[j]+","+oo[j]),i=S[ii[j]].shift();
      need(P&&Number.isInteger(i),"actual rectangular entry/type route with original helper owner");
      words.push({i,assign:oo[j],...P});--used[g];
    }
  }
  const n=G.cell.map(()=>0),d=T.P.map(()=>0);
  for(const W of words){
    need(W.cells.length===L.b-L.a&&b.A[0].get(W.i).has(W.node[0])&&T.P[W.assign].end.has(W.node.at(-1))&&
      W.cells.every((e,j)=>G.cell[e].a===W.node[j]&&G.cell[e].b===W.node[j+1]),
      "literal original named packet words, no virtual slot pooling");
    for(const e of W.cells)++n[e];++d[W.assign];
  }
  need(words.length===b.I.length&&new Set(words.map(A=>A.i)).size===b.I.length&&
    words[0].node.every((u,k)=>u!==words[1].node[k])&&n.every((v,e)=>v<=G.cell[e].labels.length)&&
    d.every((v,t)=>v===T.P[t].I.length),"actual capacities, pair nonmeeting and surviving original demand counts");
  return words;
}
function fxExact(F,P=F.P,forgetTypes=false){
  if(F.status!=="DATA")return F;
  const {L,h,open,close,variable}=F;
  let S=new Map(P.first.map(p=>[p.a+","+p.b,{p,mask:0n,c:F.staticCap,pr:null,x:null}])),
    flows=0,states=S.size,arcs=0,max=S.size;
  const cache=new Map();
  for(let j=L.a+1;j<=L.b;++j){
    const next=new Map(),old=new Map(open[j-1].map((g,k)=>[g,1n<<BigInt(k)]));
    for(const W of S.values())for(const x of W.p.next)if(x.q.good){
      ++arcs;
      const touched=g=>Boolean(W.mask&(old.get(g)??0n))||variable.get(x.e)===g||variable.get(x.f)===g;
      const mask=open[j].reduce((n,g,k)=>touched(g)?n|(1n<<BigInt(k)):n,0n),c=W.c.slice();
      for(const g of close[j]){
        const G=F.groups[g];c[G.s]=Math.min(h,c[G.s]+G.d-Number(touched(g)));
      }
      const q=x.q,key=q.a+","+q.b+","+mask+","+c.join(",");
      if(!next.has(key))next.set(key,{p:q,mask,c,pr:W,x});
    }
    S=next;states+=S.size;max=Math.max(max,S.size);
  }
  const stats=()=>({states,arcs,max,flows});
  for(const A of S.values()){
    const key=A.c.join(",");
    if(!cache.has(key)){++flows;cache.set(key,forgetTypes?A.c.reduce((p,q)=>p+q,0)>=h:fxFlow(F,A.c));}
    const M=cache.get(key);if(!M)continue;
    const a=[],b=[];let q=A;
    while(q.pr){a.push(q.x.e);b.push(q.x.f);q=q.pr}
    const P0={words:[a.reverse(),b.reverse()],root:[q.p.a,q.p.b]},C=fxSupply(F,P0.words[0].concat(P0.words[1]));
    need(C.totals.join(",")===key,"tracked capacity equals exact physical used-label ledger");
    return {status:"OK",Q:forgetTypes?null:fxRecover(F,P0,M,C.cap),P0,totals:C.totals,stats:stats()};
  }
  return {status:"NONE",stats:stats()};
}
// Original two-type relay/wall family; no label/clock information supplied to recognition.
const cxAudit={counted:0,oldFlow:0,original:0,named:0};
function cxTrace(B,D,Q){
  const [a,b]=D.port,left=D.T.P.map(A=>A.I.slice()),seen=new Set(),R=[];
  for(const X of Q){
    const j=left[X.assign].shift(),A=a.chosen[X.i],Z=b.chosen[j],
      E=bkWalk(D.G,D.U,X.i,A.u,X.node[0],0,D.L.a).concat(X.cells,bkWalk(D.G,D.U,j,X.node.at(-1),Z.u,D.L.b,B.C.edges.length-1));
    need(!seen.has(A.label)&&!seen.has(Z.label)&&A.label!==Z.label,"own literal physical terminals");
    const P=[A.label];seen.add(A.label);seen.add(Z.label);
    for(const e of E){
      const v=D.G.cell[e].labels.find(x=>!seen.has(x));need(v!==undefined,"different actual physical cell copies");seen.add(v);P.push(v);
    }
    P.push(Z.label);const W=P.slice(1).map((v,j)=>B.Q.label.get(P[j]+","+v));
    need(P.length===B.rows.length&&new Set(P).size===P.length&&W.every((i,j)=>B.G.E[i]?.u===P[j]&&B.G.E[i].v===P[j+1]),
      "all reconstructed body arcs are literal original IDs");
    R.push(W);
  }
  need(left.every(A=>!A.length)&&seen.size===Q.length*B.rows.length,"actual simultaneous physical typed pack");
  ++cxAudit.counted;return R;
}
function cxOld(F,P){
  const W=[...new Set(P.words.flat())],bit=new Map(W.map((e,i)=>[e,1n<<BigInt(i)]));++cxAudit.oldFlow;
  return Boolean(ghHelpers(F.G,F.U,F.L,F.k,F.b,F.T,F.H,F.left,(1n<<BigInt(W.length))-1n,bit,ghStats()));
}
function slPin(P,L,needAt){
  let V=new Map(P.first.map(p=>[p,{a:p.a,b:p.b,next:[],good:false}]));const S=[V];
  for(let j=L.a+1;j<=L.b;++j){
    const W=new Map();
    for(const [p,q] of V)for(const X of p.next)if(X.q.good&&(!needAt.has(j)||needAt.get(j)===X.f)){
      if(!W.has(X.q))W.set(X.q,{a:X.q.a,b:X.q.b,next:[],good:false});
      q.next.push({e:X.e,f:X.f,q:W.get(X.q)});
    }
    V=W;S.push(V);
  }
  for(const p of V.values())p.good=true;
  for(let j=S.length-2;j>=0;--j)for(const p of S[j].values())p.good=p.next.some(X=>X.q.good);
  return {first:[...S[0].values()].filter(p=>p.good)};
}
// Original three-index slice with a non-singleton exact NONE domain; a second sparse scope spans seven indices.
function dmCut(P,L,c,a,b,start){
  let V=new Map(P.first.filter(p=>!start||p.a===start[0]&&p.b===start[1]).map(p=>[p,{a:p.a,b:p.b,next:[],good:false}]));
  const S=[V];
  for(let j=L.a+1;j<=L.b;++j){
    const W=new Map();
    for(const [p,q] of V)for(const X of p.next)if(X.q.good&&(j!==c||X.q.a===a&&X.q.b===b)){
      if(!W.has(X.q))W.set(X.q,{a:X.q.a,b:X.q.b,next:[],good:false});q.next.push({e:X.e,f:X.f,q:W.get(X.q)});
    }
    V=W;S.push(V);
  }
  for(const p of V.values())p.good=true;
  for(let j=S.length-2;j>=0;--j)for(const p of S[j].values())p.good=p.next.some(X=>X.q.good);
  return {first:[...S[0].values()].filter(p=>p.good)};
}
// Exact common-cut discharge: all early components are tested against the same certified late modes.
function dcReach(P,a,b){
  let Q=P.first;const seen=new Set(),layers=new Map([[a,Q]]);
  for(let j=a+1;j<=b;++j){
    const W=new Set();for(const p of Q)for(const X of p.next)if(X.q.good){seen.add(X.e);seen.add(X.f);W.add(X.q);}
    Q=[...W];layers.set(j,Q);
  }
  return {seen,layers};
}
function mcBuild(F,P,cuts,{mMax=6,bMax=Infinity,kMax=Infinity}={}){
  if(F.status!=="DATA")return F;
  if(!P.first.length)return {status:"NONE",why:"no permitted actual paired chronology"};
  if(F.sign.some(A=>A.I.length!==F.entries.length))return {status:"OPEN",why:"no genuinely common full entrance side"};
  const L=F.L,B=[L.a,...cuts,L.b],v=B.length-1;
  if(B.some((x,i)=>!Number.isInteger(x)||(i&&x<=B[i-1])))return {status:"OPEN",why:"invalid literal chronological cuts"};
  const live0=dcReach(P,L.a,L.b);
  for(const c of cuts)if(live0.layers.get(c)?.length!==1)return {status:"OPEN",why:"not a single genuine reconvergence",c,positions:live0.layers.get(c)?.length};
  const Q=F.groups.map((A,g)=>({g,s:A.s,d:A.d,loss:[]})),fixed=F.sign.map(()=>0),live=new Set(),dy=[];
  for(const [e,g] of F.variable)if(live0.seen.has(e))Q[g].loss.push(e);
  const phase=e=>B.findIndex((j,i)=>i>0&&F.G.cell[e].row<=j)-1;
  let forced=0;
  for(const A of Q){
    if(!A.loss.length){fixed[A.s]+=A.d;if(A.d)live.add(A.s);continue;}
    if(!rbPair(P,L,new Set(A.loss))){
      ++forced;fixed[A.s]+=A.d-1;if(A.d>1)live.add(A.s);continue;
    }
    live.add(A.s);dy.push(A);A.by=Array.from({length:v},()=>[]);
    for(const e of A.loss){const i=phase(e);need(i>=0&&i<v,"each real loss cell has a genuine stage");A.by[i].push(e);}
    const I=A.by.flatMap((V,i)=>V.length?[i]:[]);A.lo=I[0];A.hi=I.at(-1);
  }
  const modes=[],raw=[];
  for(let i=0;i<v;++i){
    const Z=live0.layers.get(B[i]),out=[],id=new Map(),R=L.b===B[i+1]?L:{a:B[i],b:B[i+1]};let forks=0;
    const L0={a:B[i],b:B[i+1]};
    for(const p of Z)for(const X of p.next)if(X.q.good){
      ++forks;
      const P0={first:[{a:p.a,b:p.b,next:[X],good:true}]},A=dcReach(P0,L0.a,L0.b).seen,
        cap=F.sign.map(()=>0),hit=[];
      for(const G of dy)if(G.by[i].length){
        const E=G.by[i],use=E.some(e=>A.has(e));
        if(use&&rbPair(P0,L0,new Set(E)))return {status:"OPEN",why:"one actual phase fork has a mixed loss",phase:i,group:G.g,branch:[X.e,X.f]};
        if(G.lo===G.hi)cap[G.s]=Math.min(F.h,cap[G.s]+G.d-Number(use));
        else if(use)hit.push(G.g);
      }
      const key=cap.join(",")+":"+hit.join(","),W=rbPair(P0,L0,new Set());
      need(W,"a co-reachable original phase fork has an actual phase word");
      if(!id.has(key)){id.set(key,out.length);out.push({cap,hit,word:W,branches:[]});}
      out[id.get(key)].branches.push([p.a,p.b,X.e,X.f]);
    }
    if(out.length>mMax)return {status:"OPEN",why:"actual phase mode count exceeds budget",phase:i,m:out.length};
    modes.push(out);raw.push(forks);
  }
  const D=F.left.flatMap((d,t)=>d?[t]:[]),U=F.left.map((_,i)=>i),M=new Map(),parts=[];
  function root(i){while(U[i]!==i){U[i]=U[U[i]];i=U[i];}return i;}
  for(const s of live){
    const T=F.sign[s].T;need(T.length&&T.every(t=>F.left[t]>0),"literal actual positive exit types");
    for(const t of T)U[root(t)]=root(T[0]);
  }
  for(const t of D){
    const i=root(t);if(!M.has(i)){M.set(i,parts.length);parts.push({types:[],sign:[],end:-1});}
    parts[M.get(i)].types.push(t);
  }
  const owner=new Map(),first=F.sign.map(()=>Infinity),seal=modes.map(()=>[]),init=[],close=modes.map(()=>[]);
  for(const s of live){const i=M.get(root(F.sign[s].T[0]));parts[i].sign.push(s);owner.set(s,i);}
  for(const A of dy){
    const i=owner.get(A.s);parts[i].end=Math.max(parts[i].end,A.hi);first[A.s]=Math.min(first[A.s],A.hi);
    if(A.lo<A.hi)close[A.hi].push(A);
  }
  parts.forEach((A,i)=>{(A.end<0?init:seal[A.end]).push(i);});
  const open=modes.map((_,i)=>dy.flatMap(A=>A.lo<=i&&i<A.hi?[A.g]:[])),
    hold=modes.map((_,i)=>F.sign.flatMap((_,s)=>owner.has(s)&&first[s]<=i&&i<parts[owner.get(s)].end?[s]:[])),
    b=open.reduce((n,A)=>Math.max(n,A.length),0),k=hold.reduce((n,A)=>Math.max(n,A.length),0);
  if(b>bMax||k>kMax)return {status:"OPEN",why:"unsettled literal loss or typed count frontier over budget",b,k};
  return {status:"DATA",F,P,B,modes,raw,open,hold,b,k,init,seal,close,parts,fixed:fixed.map(n=>Math.min(F.h,n)),
    forced,straddle:dy.filter(A=>A.lo<A.hi).map(A=>[A.g,A.s,A.lo,A.hi])};
}
function sbNative(n,h){
  const r=h+2,k=2*n,X=0,U=1,R=Array.from({length:n},(_,i)=>2+i),W=2+n,
    J=Array.from({length:k},(_,i)=>W+1+i),P=Array.from({length:k+1},(_,i)=>W+1+k+i),
    Y=Array.from({length:k},(_,i)=>W+2+2*k+i),Z=h+2,I=Array.from({length:h+1},(_,i)=>i+1),
    cap=h+1,A=[],K=[2],maps=[],cuts=[],marks=[],keep=new Set([X,U,...R,...J]);let cur=[0,1];
  function emit(E){
    maps.push(cur.slice());
    const dst=[...new Set(E.map(Q=>Q[1]))].sort((a,b)=>a-b),a=new Map(cur.map((u,i)=>[u,i])),b=new Map(dst.map((u,i)=>[u,i]));
    need(E.every(Q=>a.has(Q[0]))&&cur.every(u=>E.some(Q=>Q[0]===u)),"all actual original rail faces attach");
    A.push(E.map(([u,v,c])=>[a.get(u),b.get(v),c]));K.push(dst.length);cur=dst;
  }
  function S(mark=[],E=[]){emit([...keep].map(u=>[u,u,mark.includes(u)||u===X?1:cap]).concat(E));}
  emit([[0,X,1],[0,U,1],[0,J[0],1],...[...keep].filter(u=>u!==X).map(u=>[1,u,cap])]);
  S([U],[...R,...J.slice(1)].map(u=>[u,J[0],cap]));
  keep.delete(J[0]);S([],[[J[0],P[0],cap]]);S([],[[P[0],P[0],1]]);cuts.push(A.length);
  for(let i=0;i<k;++i){
    const v=R[i%n],y=Y[i],p=P[i];
    S([],[[p,v,cap],[p,y,cap],[p,W,cap],...(i===0?[[U,W,cap]]:[])]);
    keep.add(W);
    S([v],[[y,y,cap]]);marks.push({j:A.length-1,rail:i%n,wire:v});
    const E=[[v,P[i+1],cap],[y,P[i+1],cap]];
    if(i+1<k){keep.delete(J[i+1]);E.push([J[i+1],P[i+1],cap]);}
    S([],E);S([],[[P[i+1],P[i+1],1]]);
    if(i+1===n)cuts.push(A.length);
  }
  emit([[X,0,1],[U,0,cap],[U,1,cap],...R.map(v=>[v,2,cap]),[W,2,cap],[P[k],Z,1]]);
  emit([[0,0,1],[Z,0,1],[1,h+1,cap],[2,1,cap]]);
  emit([[0,0,1],[h+1,1,cap],[1,1,cap]]);maps.push(cur.slice());
  const B=bkWorld(K,A,[[0,[0],1],[1,I,cap]],[[0,[0],1],[1,I,cap]],r);
  return {...B,quota:B.h,h,n,k,cuts,maps,marks,X,U,R,conn:J,P,Y,W,Z,steps:A.length};
}
function sbData(B){
  const G=btPacketData(B.C,B.J,B.quota,btStats()),U=cdData(G,B.J.length,cdStats()),L0=ttLayout(G,U,B.C.edges.length,B.J.length,false),
    banks=csBanks(G,U,L0,B.J.length),b=banks[0],T=ttTypes(b),
    L={...L0,left:B.J.map(i=>b.A[0].get(i)),right:B.J.map(i=>b.A[1].get(i))},
    port=[0,1].map(s=>bkPortSide(G,U,L,s,B.J.length,bkStats()));
  bkEq([b.I,T.P.map(A=>A.I)],[B.J,[[0],B.J.slice(1)]],"one actual remaining output signature in the named main bank");
  need(port.every(A=>A.rectangle&&A.matching),"real named terminal matching across both fringes");
  const F=fxBuild(G,U,L,0,b,T,0,1,1,0,Infinity,Infinity),view=new Map(G.cell.flatMap((A,e)=>A.labels.map(v=>[v,e]))),
    id=new Map(B.cells.map(C=>[C.j+","+B.maps[C.j][C.u]+","+B.maps[C.j+1][C.v],view.get(C.labels[0])]));
  return {G,U,L,b,T,port,F,id};
}
function sbWords(B,D,E,L){
  const X=new Set(E),Y=new Set(L),A=[0,...Array(B.steps-3).fill(B.U),1,B.h+1,1],
    Q=[1,B.conn[0],B.conn[0],B.P[0],B.P[0]];
  for(let i=0;i<B.k;++i){
    const j=i%B.n,v=(i<B.n?X:Y).has(j)?B.R[j]:B.Y[i];Q.push(v,v,B.P[i+1],B.P[i+1]);
  }
  Q.push(B.Z,0,0);
  function cells(W){
    const A=[];
    for(let j=D.L.a;j<D.L.b;++j){const e=D.id.get(j+","+W[j]+","+W[j+1]);need(Number.isInteger(e),"true input cell for two-sweep word");A.push(e);}
    return A;
  }
  const a=cells(A),b=cells(Q),p=D.F.P.first.find(p=>p.a===D.G.cell[a[0]].a&&p.b===D.G.cell[b[0]].a),path=[p];
  need(p,"actual first pair can enter its original rail bank");
  for(let j=0;j<a.length;++j){const X=path.at(-1).next.find(X=>X.q.good&&X.e===a[j]&&X.f===b[j]);need(X,"actual strictly chronological optional-hit word "+j);path.push(X.q);}
  return {words:[a,b],path,root:[p.a,p.b]};
}
function sbOriginal(B){
  const I=B.Q,s=B.s,t=B.t,D=I.out.map(()=>-1),Q=[s],row=new Map();D[s]=0;
  for(let i=0;i<Q.length;++i)for(const v of I.out[Q[i]])if(D[v]<0){D[v]=D[Q[i]]+1;Q.push(v);}
  B.rows.forEach((A,j)=>A.forEach(u=>row.set(u,j)));
  const z=I.out[s].find(u=>I.out[u].length===B.rows[0].length),w=I.out[s].find(u=>u!==z&&I.out[u].every(v=>row.get(v)===0)),
    y=I.out[s].find(u=>u!==z&&u!==w),S=new Set(B.F.F),O=new Set([s,t,z,w,y,...S]),d=D[t];
  for(let u=0;u<B.G.n;++u)if(!O.has(u)&&!row.has(u))
    need(I.out[u].length===1&&I.inc[u].length===1&&I.out[u][0]===I.inc[u][0]&&S.has(I.out[u][0]),"actual petals only return to the same original station");
  need(B.G.E.every(({u,v})=>(u===s&&(v===z||v===w||v===y))||(u===y&&v===w)||
    ((u===z||u===w||S.has(u))&&row.get(v)===0)||(row.has(u)&&row.get(v)===row.get(u)+1)||
    (row.get(u)===B.rows.length-1&&(S.has(v)||v===t))||(!row.has(u)&&!O.has(u))||(!row.has(v)&&!O.has(v))),
    "every actual original path uses whole body traversals with true station returns");
  need(d===B.F.D&&d===B.steps+4&&B.rows.every((A,j)=>A.every(u=>D[u]===j+2)),"exact unmodified original BFS");
  const M=new Map(B.cells.map(E=>[E.j+","+B.maps[E.j][E.u]+","+B.maps[E.j+1][E.v],E.labels])),used=new Set(),
    pick=A=>{const u=A.find(v=>!used.has(v));need(u!==undefined,"distinct marked and fringe labels in true original tape");used.add(u);return u;},
    X=[0,...Array(B.steps-3).fill(B.X),0,0,0],U=[1,...Array(B.steps-3).fill(B.U),1,B.h+1,1],
    R=i=>[1,...Array(B.steps-3).fill(B.R[i]),2,1,1];
  function body(a,b,W,long=false){
    return (a===s?(long?[s,y,w]:[s,z]):[a]).concat(pick(B.start.filter(A=>A.I.includes(a)).map(A=>A.u)),
      W.slice(1).map((u,j)=>pick(M.get(j+","+W[j]+","+u)??[])),pick(B.stop.filter(A=>A.I.includes(b-1)).map(A=>A.u)),b);
  }
  function tape(U,k){
    const P=U.flatMap((A,i)=>A.slice(Number(i>0))),R=P.slice(1).map((v,i)=>I.label.get(P[i]+","+v));
    need(R.length===k&&k>=d+4&&new Set(P).size===P.length&&R.every((e,i)=>B.G.E[e]?.u===P[i]&&B.G.E[e].v===P[i+1]),
      "true simple original threshold witness with actual arc IDs");
    return R;
  }
  const minArcIDs=tape([body(s,1,X),body(1,t,R(0))],2*d-1);++cxAudit.original;used.clear();
  const V=[body(s,1,X,true),body(1,2,U)];
  for(let a=2;a<t;++a)V.push(body(a,a+1,R(a-2)));
  const namedArcIDs=tape(V,t*d-(t-2));++cxAudit.named;
  return {D:d,min:minArcIDs.length,named:namedArcIDs.length,minArcIDs,namedArcIDs};
}
// Quotient true straddlers by actual type signature, closure phase and all future phase-mode hit incidences.
function apBuild(F,P,{qMax=Infinity}={}){
  if(F.status!=="DATA")return F;
  if(!P.first.length)return {status:"NONE",why:"no actual permitted pair"};
  const {L}=F,R=dcReach(P,L.a,L.b),rows=Array.from({length:L.b-L.a+1},(_,i)=>R.layers.get(L.a+i)),
    bit=F.groups.map((_,i)=>1n<<BigInt(i)),info=new Map(),moves=new Map(),label=new Map(),active=new Set();
  for(const row of rows)for(const p of row){
    const K=p.next.filter(X=>X.q.good).map(X=>{
      const G=[...new Set([F.variable.get(X.e),F.variable.get(X.f)].filter(g=>g!==undefined))];
      for(const g of G)active.add(g);
      return {X,hit:G.reduce((n,g)=>n|bit[g],0n)};
    });
    moves.set(p,K);label.set(p,label.size);info.set(p,{any:0n,forced:0n,A:new Map(),classes:[],kind:[],at:[]});
  }
  for(let j=rows.length-2;j>=0;--j)for(const p of rows[j])
    info.get(p).any=moves.get(p).reduce((m,Z)=>m|Z.hit|info.get(Z.X.q).any,0n);
  let avoidTests=0;
  for(const h of active){
    for(const p of rows.at(-1))info.get(p).A.set(h,0n);
    for(let j=rows.length-2;j>=0;--j)for(const p of rows[j]){
      let can=false,M=0n;
      for(const Z of moves.get(p))if(!(Z.hit&bit[h])){
        const A=info.get(Z.X.q).A.get(h);if(A===undefined)continue;
        can=true;M|=A|Z.hit;
      }
      ++avoidTests;
      if(can)info.get(p).A.set(h,M);else info.get(p).forced|=bit[h];
    }
  }
  let width=0,raw=0;
  for(const C of info.values()){
    F.groups.forEach((G,g)=>{
      if(!(C.any&bit[g])){C.kind[g]=0;return;}
      if(C.forced&bit[g]){C.kind[g]=1;return;}
      C.kind[g]=2;
      const j=C.classes.findIndex(A=>A.s===G.s&&!(C.A.get(g)&bit[A.ids[0]])&&!(C.A.get(A.ids[0])&bit[g]));
      if(j<0){C.at[g]=C.classes.length;C.classes.push({s:G.s,d:G.d,ids:[g]});}
      else{C.at[g]=j;C.classes[j].d+=G.d;C.classes[j].ids.push(g);}
    });
    width=Math.max(width,C.classes.length);raw=Math.max(raw,C.classes.reduce((a,X)=>a+X.ids.length,0));
  }
  if(width>qMax)return {status:"OPEN",why:"true future-language class width exceeds scope budget",width,raw};
  return {status:"DATA",F,P,info,moves,label,bit,width,raw,avoidTests};
}
function apSeed(C,p){
  const A=C.info.get(p),cap=C.F.sign.map(()=>0);
  C.F.groups.forEach((G,g)=>{if(A.kind[g]===0)cap[G.s]=Math.min(C.F.h,cap[G.s]+G.d);});
  return {p,cap,hit:A.classes.map(()=>0)};
}
function apStep(C,W,Z){
  const F=C.F,A=C.info.get(W.p),B=C.info.get(Z.X.q),cap=W.cap.slice(),hit=B.classes.map(()=>0),
    at=g=>Boolean(Z.hit&C.bit[g]),
    add=(s,n)=>{cap[s]=Math.min(F.h,cap[s]+n);};
  function known(g){
    const X=F.groups[g];
    if(B.kind[g]===0)add(X.s,X.d-1);
    if(B.kind[g]===2)++hit[B.at[g]];
  }
  for(let g=0;g<F.groups.length;++g){
    if(A.kind[g]===0)need(!at(g)&&B.kind[g]===0,"never-hit languages cannot revive on a true suffix edge");
    if(A.kind[g]===1){
      if(at(g))known(g);else need(B.kind[g]===1,"forced loss not yet touched remains forced");
    }
  }
  for(const [i,X] of A.classes.entries()){
    if(X.ids.some(at)){
      for(const g of X.ids)if(at(g))known(g);else
        need(B.kind[g]===1,"asymmetric immediate hit implies future compelled touch for the other equivalent groups");
    }else{
      const g=X.ids[0];
      need(X.ids.every(k=>B.kind[k]===B.kind[g]&&(B.kind[g]!==2||B.at[g]===B.at[k])),
        "without an immediate hit the whole exact class survives together or has one determined future status");
      if(B.kind[g]===0)add(X.s,X.d-W.hit[i]);
      if(B.kind[g]===2)hit[B.at[g]]+=W.hit[i];
    }
  }
  need(hit.every((n,i)=>n<=B.classes[i].ids.length),"real class hit multiplicity never exceeds physical groups");
  return {p:Z.X.q,X:Z.X,prev:W,cap,hit};
}
function apSolve(C){
  if(C.status!=="DATA")return C;
  const F=C.F;let S=new Map(C.P.first.map(p=>[C.label.get(p),apSeed(C,p)])),states=S.size,arcs=0,peak=S.size,flows=0;
  for(let j=F.L.a+1;j<=F.L.b&&S.size;++j){
    const T=new Map();
    for(const W of S.values())for(const E of C.moves.get(W.p)){
      ++arcs;const Z=apStep(C,W,E),k=JSON.stringify([C.label.get(Z.p),Z.cap,Z.hit]);
      if(!T.has(k))T.set(k,Z);
    }
    S=T;states+=S.size;peak=Math.max(peak,S.size);
  }
  const seen=new Map();
  for(let W of S.values()){
    need(!W.hit.length,"all hit histories have finalized at actual right boundary");
    const key=W.cap.join(",");
    if(!seen.has(key)){++flows;seen.set(key,fxFlow(F,W.cap));}
    const a=seen.get(key);if(!a)continue;
    const A=[],B=[];
    while(W.prev){A.push(W.X.e);B.push(W.X.f);W=W.prev;}
    const P0={words:[A.reverse(),B.reverse()],root:[W.p.a,W.p.b]},V=fxSupply(F,P0.words.flat());
    need(V.totals.join(",")===key,"actual recomputed capacity from kept physical word agrees with future-language quotient");
    return {status:"OK",P0,Q:fxRecover(F,P0,a,V.cap),states,arcs,peak,flows};
  }
  return {status:"NONE",states,arcs,peak,flows};
}
function apProbe(C,W){
  const first=C.P.first.find(p=>p.a===W.path[0].a&&p.b===W.path[0].b);
  need(first,"actual probe prefix has a declared origin");
  let A=apSeed(C,first);const trail=[A];
  for(let i=0;i<W.words[0].length;++i){
    const Z=C.moves.get(A.p).find(q=>q.X.e===W.words[0][i]&&q.X.f===W.words[1][i]&&q.X.q.a===W.path[i+1].a&&q.X.q.b===W.path[i+1].b);
    need(Z,"probe uses actual original transitions in this declared paired domain");
    A=apStep(C,A,Z);trail.push(A);
  }
  return trail;
}
// Native paired collision fork: genuine order allows BOTH late rail hits or NEITHER, no suffix library.
function apTwin(){
  const h=1,r=3,n=2,X=0,U=1,R=[2,3],W=4,J=[5,6,7],JL=8,JR=9,P=[10,11,12],Y=[13,14],L=15,V=16,
    UU=17,PP=18,Z=4,cap=3,I=[1,2],A=[],K=[2],maps=[],cuts=[],marks=[];
  const keep=new Set([X,U,...R,...J,JL,JR]);let cur=[0,1];
  function emit(E){
    maps.push(cur.slice());const dst=[...new Set(E.map(Q=>Q[1]))].sort((a,b)=>a-b),
      a=new Map(cur.map((u,i)=>[u,i])),b=new Map(dst.map((u,i)=>[u,i]));
    need(E.every(Q=>a.has(Q[0]))&&cur.every(u=>E.some(Q=>Q[0]===u)),"every true optional and correlation face has an original attachment");
    A.push(E.map(([u,v,c])=>[a.get(u),b.get(v),c]));K.push(dst.length);cur=dst;
  }
  function S(mark=[],E=[]){emit([...keep].map(u=>[u,u,mark.includes(u)||u===X?1:cap]).concat(E));}
  emit([[0,X,1],[0,U,1],[0,J[0],1],...[...keep].filter(u=>u!==X).map(u=>[1,u,cap])]);
  S([U],[...R,...J.slice(1),JL,JR].map(u=>[u,J[0],cap]));
  keep.delete(J[0]);S([],[[J[0],P[0],cap]]);S([],[[P[0],P[0],1]]);cuts.push(A.length);
  for(let i=0;i<n;++i){
    const p=P[i],q=P[i+1],v=R[i],y=Y[i];
    S([],[[p,v,cap],[p,y,cap],[p,W,cap],...(i===0?[[U,W,cap]]:[])]);keep.add(W);
    S([v],[[y,y,cap]]);marks.push({j:A.length-1,wire:v});keep.delete(J[i+1]);
    S([],[[v,q,cap],[y,q,cap],[J[i+1],q,cap]]);S([],[[q,q,1]]);
  }
  const mid=A.length;cuts.push(mid);
  S([],[[P[n],P[n],cap]]);
  keep.delete(U);
  S([],[[U,R[0],cap],[U,L,cap],[P[n],R[1],cap],[P[n],V,cap],[P[n],W,cap]]);
  S([R[0]],[[L,L,cap],[V,V,cap]]);marks.push({j:A.length-1,wire:R[0]});
  S([R[1]],[[L,L,cap],[V,V,cap]]);marks.push({j:A.length-1,wire:R[1]});
  keep.delete(JL);keep.delete(JR);
  S([],[[R[0],V,cap],[R[1],L,cap],[L,L,cap],[V,V,cap],[JL,L,cap],[JR,V,cap]]);
  S([],[[L,L,1],[V,V,1]]);
  S([],[[L,UU,cap],[L,PP,cap],[V,UU,cap],[V,PP,cap],[L,W,cap],[V,W,cap]]);
  const stop=A.length;
  S([],[[UU,UU,1],[PP,PP,cap]]);
  emit([[X,0,1],[UU,0,cap],[UU,1,cap],[PP,Z,1],...R.map(v=>[v,2,cap]),[W,2,cap]]);
  emit([[0,0,1],[Z,0,1],[1,h+1,cap],[2,1,cap]]);
  emit([[0,0,1],[h+1,1,cap],[1,1,cap]]);maps.push(cur.slice());
  const B=bkWorld(K,A,[[0,[0],1],[1,I,cap]],[[0,[0],1],[1,I,cap]],r);
  return {...B,quota:B.h,h,n,k:n,cuts,mid,seamStop:stop,maps,marks,X,U,R,conn:J,P,W,Z,V,L,UU,PP,steps:A.length};
}
function apWords(B,D,E,both){
  const K=new Set(E),A=[0,...Array(B.mid).fill(B.U)],Q=[1,B.conn[0],B.conn[0],B.P[0],B.P[0]];
  for(let i=0;i<B.n;++i){const v=K.has(i)?B.R[i]:13+i;Q.push(v,v,B.P[i+1],B.P[i+1]);}
  const a=both?B.R[0]:B.L,b=both?B.R[1]:B.V,c=both?B.V:B.L,d=both?B.L:B.V;
  A.push(B.U,a,a,a,c,c,B.UU,B.UU,1,B.h+1,1);Q.push(B.P[B.n],b,b,b,d,d,B.PP,B.PP,B.Z,0,0);
  need(A.length===Q.length&&A.length===B.steps+1,"actual full paired word covers every literal stage");
  function cells(W){
    const E=[];
    for(let j=D.L.a;j<D.L.b;++j){const e=D.id.get(j+","+W[j]+","+W[j+1]);need(Number.isInteger(e),"literal correlated arm cell");E.push(e);}
    return E;
  }
  const x=cells(A),y=cells(Q),p=D.F.P.first.find(p=>p.a===D.G.cell[x[0]].a&&p.b===D.G.cell[y[0]].a),path=[p];
  need(p,"genuine native correlated arm origin");
  for(let i=0;i<x.length;++i){const X=path.at(-1).next.find(X=>X.q.good&&X.e===x[i]&&X.f===y[i]);need(X,"literal paired collision constraint "+i);path.push(X.q);}
  return {words:[x,y],path,root:[p.a,p.b]};
}
function apOriginal(B){
  const I=B.Q,s=B.s,t=B.t,D=I.out.map(()=>-1),Q=[s],row=new Map();D[s]=0;
  for(let i=0;i<Q.length;++i)for(const v of I.out[Q[i]])if(D[v]<0){D[v]=D[Q[i]]+1;Q.push(v);}
  B.rows.forEach((A,j)=>A.forEach(u=>row.set(u,j)));
  const z=I.out[s].find(u=>I.out[u].length===B.rows[0].length),w=I.out[s].find(u=>u!==z&&I.out[u].every(v=>row.get(v)===0)),
    y=I.out[s].find(u=>u!==z&&u!==w),S=new Set(B.F.F),O=new Set([s,t,z,w,y,...S]),d=D[t];
  for(let u=0;u<B.G.n;++u)if(!O.has(u)&&!row.has(u))
    need(I.out[u].length===1&&I.inc[u].length===1&&I.out[u][0]===I.inc[u][0]&&S.has(I.out[u][0]),"actual petals only return to the same original station");
  need(B.G.E.every(({u,v})=>(u===s&&(v===z||v===w||v===y))||(u===y&&v===w)||
    ((u===z||u===w||S.has(u))&&row.get(v)===0)||(row.has(u)&&row.get(v)===row.get(u)+1)||
    (row.get(u)===B.rows.length-1&&(S.has(v)||v===t))||(!row.has(u)&&!O.has(u))||(!row.has(v)&&!O.has(v))),
    "every actual original path uses whole body traversals with true station returns");
  need(d===B.F.D&&d===B.steps+4&&B.rows.every((A,j)=>A.every(u=>D[u]===j+2)),"exact unmodified original BFS");
  const M=new Map(B.cells.map(E=>[E.j+","+B.maps[E.j][E.u]+","+B.maps[E.j+1][E.v],E.labels])),used=new Set(),
    pick=A=>{const u=A.find(v=>!used.has(v));need(u!==undefined,"distinct marked and fringe labels in true original tape");used.add(u);return u;},
    X=[0,...Array(B.steps-3).fill(B.X),0,0,0],U=[1,...Array(B.steps-3).fill(B.U),1,B.h+1,1],
    R=i=>[1,...Array(B.steps-3).fill(B.R[i]),2,1,1];
  function body(a,b,W,long=false){
    return (a===s?(long?[s,y,w]:[s,z]):[a]).concat(pick(B.start.filter(A=>A.I.includes(a)).map(A=>A.u)),
      W.slice(1).map((u,j)=>pick(M.get(j+","+W[j]+","+u)??[])),pick(B.stop.filter(A=>A.I.includes(b-1)).map(A=>A.u)),b);
  }
  function tape(U,k){
    const P=U.flatMap((A,i)=>A.slice(Number(i>0))),R=P.slice(1).map((v,i)=>I.label.get(P[i]+","+v));
    need(R.length===k&&k>=d+4&&new Set(P).size===P.length&&R.every((e,i)=>B.G.E[e]?.u===P[i]&&B.G.E[e].v===P[i+1]),
      "true simple original threshold witness with actual arc IDs");
    return R;
  }
  const minArcIDs=tape([body(s,1,X),body(1,t,R(0))],2*d-1);++cxAudit.original;used.clear();
  const V=[body(s,1,X,true)];
  for(let a=1;a<t;++a)V.push(body(a,a+1,R(a-1)));
  const namedArcIDs=tape(V,t*d-(t-2));++cxAudit.named;
  return {D:d,min:minArcIDs.length,named:namedArcIDs.length,minArcIDs,namedArcIDs};
}

// Actual collision-synchronized suffix: exact DAG hit languages found without listing its words.
function apTwinTest(){
  const B=apTwin(),D=sbData(B),F=D.F,orig=apOriginal(B),A=apWords(B,D,[0],false),
    V=apWords(B,D,[1],false),goods=B.cuts.concat(B.seamStop),c=B.mid-D.L.a;
  let P=F.P;
  for(const k of goods){const p=A.path[k-D.L.a];P=dmCut(P,D.L,k,p.a,p.b,A.root);}
  const C=apBuild(F,P),Z=apSolve(C),CE=apProbe(C,A)[c],CF=apProbe(C,V)[c],U=C.info.get(CE.p),
    group=B.R.map((r,i)=>{const m=B.marks[i],e=D.id.get(m.j+","+r+","+r);return F.variable.get(e);});
  bkEq([C.status,Z.status,CE.p===CF.p,CE.hit,CF.hit,CE.cap,CF.cap,U.classes.map(X=>X.ids)],
    ["DATA","OK",true,[1],[1],CE.cap,CE.cap,[group.slice().sort((a,b)=>a-b)]],
    "physical histories hitting different spanning groups discover one exact future-language class");
  need(group.every(g=>U.kind[g]===2),"the synchronized future hits are both genuinely optional at the common actual cut");
  const coarse=mcBuild(F,P,[goods[0],goods[0]+4,...goods.slice(1)],{mMax:8,bMax:5,kMax:2});
  bkEq([coarse.status,coarse.why.startsWith("one actual phase fork"),coarse.phase,cxOld(F,Z.P0)],
    ["OPEN",true,3,true],"true neutral edge hides the later paired fork from the old catalog, not from exact DAG equivalence");
  let checked=0;
  for(const m of [0,1,2,3])for(const both of [false,true]){
    const E=[0,1].filter(i=>m&(1<<i)),W=apWords(B,D,E,both),T=apProbe(C,W),cap=T.at(-1).cap,
      truth=cxOld(F,W),G=fxSupply(F,W.words.flat()).totals;
    need(truth===(!both&&m!==3)&&cap.join(",")===G.join(","),"actual paired collision leaves precisely the true helper slots");
    ++checked;
  }
  const pins=B.marks.slice(0,2).map(M=>{const e=D.id.get(M.j+","+M.wire+","+M.wire);return [D.G.cell[e].row,e];}),
    N=slPin(P,D.L,new Map(pins)),Y=apSolve(apBuild(F,N)),old=fxExact(F,N),trace=cxTrace(B,D,Z.Q);
  bkEq([Y.status,old.status],["NONE","NONE"],"two literal earlier losses give only exact scoped negative");
  return {n:B.G.n,arcs:B.G.E.length,orig,cut:B.mid,hub:[CE.p.a,CE.p.b],groups:group,genuine:U.classes[0].ids,counts:[CE.hit,CF.hit],
    raw:C.raw,width:C.width,avoidTests:C.avoidTests,oldCatalog:coarse,cases:checked,pass:{states:Z.states,arcs:Z.arcs,peak:Z.peak,flows:Z.flows},reject:Y.status,trace};
}
function apLower(){
  const B=sbNative(6,3),D=sbData(B),F=D.F,orig=sbOriginal(B),base=sbWords(B,D,[],[]);
  let P=F.P;for(const c of B.cuts){const p=base.path[c-D.L.a];P=dmCut(P,D.L,c,p.a,p.b,base.root);}
  const C=apBuild(F,P),Z=apSolve(C),mid=B.cuts[1],W=apProbe(C,base)[mid-D.L.a],U=C.info.get(W.p),
    g=Array.from({length:6},(_,i)=>{const M=B.marks[i],e=D.id.get(M.j+","+M.wire+","+M.wire);return F.variable.get(e);});
  need(g.every(a=>U.kind[a]===2&&g.every(b=>a===b||Boolean(U.A.get(b)&C.bit[a]))),
    "every group is individually optional yet every distinct pair has an actual hit-one-avoid-other continuation");
  bkEq([U.classes.length,U.classes.map(V=>V.ids.length),Z.status,cxOld(F,Z.P0),apBuild(F,P,{qMax:5}).status],
    [6,[1,1,1,1,1,1],"OK",true,"OPEN"],"independent real tail distinguishes all actual groups despite shared type and cut");
  return {n:B.G.n,arcs:B.G.E.length,orig,cut:mid,hub:[W.p.a,W.p.b],groups:g,classes:U.classes.map(A=>A.ids),avoidTests:C.avoidTests,
    pass:{states:Z.states,arcs:Z.arcs,peak:Z.peak,flows:Z.flows},trace:cxTrace(B,D,Z.Q)};
}

// Clip-capacity continuation equivalence, not an enumeration of actual suffix words.
function ceBuild(F,P){
  const C=apBuild(F,P);if(C.status!=="DATA")return C;
  const rows=[...dcReach(P,F.L.a,F.L.b).layers.values()],repeat=new Map(),bits=new Map(),rank=new Map();
  rows.forEach((A,j)=>A.forEach(p=>{
    repeat.set(p,0n);rank.set(p,j);for(const Z of C.moves.get(p))
      bits.set(Z,[...new Set([F.variable.get(Z.X.e),F.variable.get(Z.X.f)].filter(g=>g!==undefined))]);
  }));
  for(let j=rows.length-2;j>=0;--j)for(const p of rows[j]){
    let R=0n;
    for(const Z of C.moves.get(p)){
      const q=Z.X.q;R|=repeat.get(q)|(Z.hit&C.info.get(q).any);
    }
    repeat.set(p,R);
  }
  C.repeat=repeat;C.bits=bits;C.rank=rank;C.rows=rows;
  C.signMasks=F.sign.map((_,s)=>F.groups.reduce((m,G,g)=>G.s===s?m|C.bit[g]:m,0n));
  return C;
}
function cePrefix(C,W,j){
  let p=C.P.first.find(p=>p.a===W.path[0].a&&p.b===W.path[0].b),H=0n;
  need(p,"literal prefix originates at actual paired start");
  for(let i=0;i<j;++i){
    const Z=C.moves.get(p).find(Z=>Z.X.e===W.words[0][i]&&Z.X.f===W.words[1][i]&&Z.X.q.a===W.path[i+1].a&&Z.X.q.b===W.path[i+1].b);
    need(Z,"named prefix is in the actual paired domain");p=Z.X.q;H|=Z.hit;
  }
  return {p,H};
}
function ceCap(C,H,clip=true){
  const v=C.F.sign.map(()=>0);C.F.groups.forEach((G,g)=>v[G.s]+=G.d-Number(Boolean(H&C.bit[g])));
  return clip?v.map(n=>Math.min(n,C.F.h)):v;
}
function cePop(m){let n=0;while(m){m&=m-1n;++n;}return n;}
function ceDiffPath(C,p,E){
  const out=[];
  while(E.prev){out.push(E.Z);E=E.prev;}
  need(E.p===p,"actual comparison predecessor rooted at the same object");
  return out.reverse();
}
// Each tuple stores a fixed first loss and two *attained* second extrema.
function ceCompare(C,p,A,B,{rMax=Infinity}={}){
  const F=C.F,H=F.h,info=C.info.get(p);let states=0,arcs=0,largest=0,miss=0;
  const stats=()=>({states,arcs,largest,miss});
  if(A===B)return {status:"EQ",...stats()};
  if(F.groups.some(G=>!Number.isSafeInteger(G.d))||!Number.isSafeInteger(F.groups.reduce((n,G)=>n+G.d,0)))
    return {status:"OPEN",why:"unsafe integer representation",...stats()};
  const a0=ceCap(C,A|info.forced,false),b0=ceCap(C,B|info.forced,false);
  for(let s=0;s<C.signMasks.length;++s){
    const M=C.signMasks[s]&info.any&~info.forced,aa=M&~A,bb=M&~B;
    if(a0[s]===b0[s]&&aa===bb)continue;
    if(a0[s]-cePop(aa)>=H&&b0[s]-cePop(bb)>=H)continue; // both sides always clipped
    const rec=C.repeat.get(p)&(aa|bb),r=cePop(rec);largest=Math.max(largest,r);
    if(r>rMax){++miss;continue;}
    const start={p,v:0},W={p,m:0n,a:0,lo:start,hi:start};
    let S=new Map([[p,new Map([["0:0",W]])]]);++states;
    for(let j=C.rank.get(p)+1;j<C.rows.length;++j){
      const T=new Map();
      for(const row of S.values())for(const W of row.values())for(const Z of C.moves.get(W.p)){
        ++arcs;const q=Z.X.q,nm=W.m|(Z.hit&rec),a=W.a+cePop(Z.hit&aa&~W.m),b=cePop(Z.hit&bb&~W.m),
          key=nm.toString()+":"+a;
        if(!T.has(q))T.set(q,new Map());
        const R=T.get(q),Y=R.get(key),vlo=W.lo.v+b,vhi=W.hi.v+b;
        const extremum=(v,prev)=>({p:q,Z,v,prev});
        if(!Y){R.set(key,{p:q,m:nm,a,lo:extremum(vlo,W.lo),hi:extremum(vhi,W.hi)});++states;}
        else{
          if(vlo<Y.lo.v)Y.lo=extremum(vlo,W.lo);
          if(vhi>Y.hi.v)Y.hi=extremum(vhi,W.hi);
        }
      }
      S=T;
    }
    for(const row of S.values())for(const Y of row.values()){
      const v=Math.min(H,a0[s]-Y.a);need(v>=0,"unclipped physical supply cannot be negative");
      for(const X of [Y.lo,Y.hi]){
        const w=Math.min(H,b0[s]-X.v);need(w>=0,"second physical supply cannot be negative");
        if(v!==w){
          const suffix=ceDiffPath(C,p,X),J=suffix.reduce((K,Z)=>K|Z.hit,0n),
            raw=[ceCap(C,A|J,false)[s],ceCap(C,B|J,false)[s]],capacity=raw.map(n=>Math.min(H,n));
          need(capacity[0]===v&&capacity[1]===w,"literal distinguishing suffix exactly attains the reported extremum");
          return {status:"DIFF",signature:s,suffix,raw,capacity,...stats()};
        }
      }
    }
  }
  return {status:miss?"OPEN":"EQ",...stats()};
}
function ceSolve(C,{rMax=Infinity,kMax=Infinity}={}){
  if(C.status!=="DATA")return C;
  const F=C.F;let S=new Map(C.P.first.map(p=>[p,[{p,H:0n}]])),states=S.size,arcs=0,peak=S.size,width=Number(S.size>0),
    merges=0,semantic=0,unknown=0,scans=0,flows=0,seen=new Map();
  for(let j=1;j<C.rows.length&&S.size;++j){
    const T=new Map();let total=0;
    for(const A of S.values())for(const W of A)for(const Z of C.moves.get(W.p)){
      ++arcs;const p=Z.X.q,H=W.H|Z.hit,Y=T.get(p)??[];let equal=false;
      for(const V of Y){
        const R=ceCompare(C,p,H,V.H,{rMax});scans+=R.arcs;if(R.status==="OPEN")++unknown;
        if(R.status==="EQ"){++merges;if(H!==V.H)++semantic;equal=true;break;}
      }
      if(equal)continue;
      Y.push({p,H,prev:W,Z});T.set(p,Y);++total;width=Math.max(width,Y.length);
      if(Y.length>kMax)return {status:"OPEN",why:"capacity-language representative budget exceeded",layer:F.L.a+j,states,arcs,peak,width,merges,semantic,unknown,scans,flows};
    }
    S=T;states+=total;peak=Math.max(peak,total);
  }
  for(const A of S.values())for(let W of A){
    const cap=ceCap(C,W.H),key=cap.join(",");
    if(!seen.has(key)){++flows;seen.set(key,fxFlow(F,cap));}
    const flow=seen.get(key);if(!flow)continue;
    const A=[],B=[];
    while(W.prev){A.push(W.Z.X.e);B.push(W.Z.X.f);W=W.prev;}
    const P0={words:[A.reverse(),B.reverse()],root:[W.p.a,W.p.b]},X=fxSupply(F,P0.words.flat());
    need(X.totals.join(",")===key,"literal recovered prefix realizes the capacity language representative");
    return {status:"OK",P0,Q:fxRecover(F,P0,flow,X.cap),states,arcs,peak,width,merges,semantic,unknown,scans,flows};
  }
  return {status:"NONE",states,arcs,peak,width,merges,semantic,unknown,scans,flows};
}

// Four live marked physical rails; in each of two late phases exactly one of the two marks is used.
function ceNative(h=1){
  const n=4,r=h+2,X=0,U=1,R=[2,3,4,5],W=6,J=Array.from({length:6},(_,i)=>7+i),
    P=Array.from({length:7},(_,i)=>13+i),Y=[20,21,22,23],Z=h+2,I=Array.from({length:h+1},(_,i)=>i+1),
    cap=h+1,A=[],K=[2],maps=[],cuts=[],marks=[],keep=new Set([X,U,...R,...J]);let cur=[0,1];
  function emit(E){
    maps.push(cur.slice());const dst=[...new Set(E.map(Q=>Q[1]))].sort((a,b)=>a-b),
      a=new Map(cur.map((u,i)=>[u,i])),b=new Map(dst.map((u,i)=>[u,i]));
    need(E.every(Q=>a.has(Q[0]))&&cur.every(u=>E.some(Q=>Q[0]===u)),"each physical face continues in the original instance");
    need(new Set(E.map(([u,v])=>u+","+v)).size===E.length,"no duplicated input cell");
    A.push(E.map(([u,v,c])=>[a.get(u),b.get(v),c]));K.push(dst.length);cur=dst;
  }
  function S(mark=[],E=[]){emit([...keep].map(u=>[u,u,mark.includes(u)||u===X?1:cap]).concat(E));}
  emit([[0,X,1],[0,U,1],[0,J[0],1],...[...keep].filter(u=>u!==X).map(u=>[1,u,cap])]);
  S([U],[...R,...J.slice(1)].map(u=>[u,J[0],cap]));
  keep.delete(J[0]);S([],[[J[0],P[0],cap]]);S([],[[P[0],P[0],1]]);cuts.push(A.length);
  for(let i=0;i<n+2;++i){
    const T=i<n?[R[i],Y[i]]:R.slice(2*(i-n),2*(i-n+1)),M=i<n?[R[i]]:T,p=P[i],q=P[i+1];
    S([],T.map(v=>[p,v,cap]).concat([[p,W,cap]],i===0?[[U,W,cap]]:[]));keep.add(W);
    S(M,i<n?[[Y[i],Y[i],cap]]:[]);
    marks.push(M.map(v=>({j:A.length-1,wire:v})));
    const E=T.map(v=>[v,q,cap]);if(i+1<n+2){keep.delete(J[i+1]);E.push([J[i+1],q,cap]);}
    S([],E);S([],[[q,q,1]]);cuts.push(A.length);
  }
  emit([[X,0,1],[U,0,cap],[U,1,cap],...R.map(v=>[v,2,cap]),[W,2,cap],[P[n+2],Z,1]]);
  emit([[0,0,1],[Z,0,1],[1,h+1,cap],[2,1,cap]]);
  emit([[0,0,1],[h+1,1,cap],[1,1,cap]]);maps.push(cur.slice());
  const B=bkWorld(K,A,[[0,[0],1],[1,I,cap]],[[0,[0],1],[1,I,cap]],r);
  return {...B,quota:B.h,h,n,k:n+2,cuts,mid:cuts[n],maps,marks,X,U,R,conn:J,P,Y,W,Z,steps:A.length};
}
function ceWords(B,D,early,late){
  const S=new Set(early),A=[0,...Array(B.steps-3).fill(B.U),1,B.h+1,1],
    Q=[1,B.conn[0],B.conn[0],B.P[0],B.P[0]];
  for(let j=0;j<B.k;++j){const v=j<B.n?(S.has(j)?B.R[j]:B.Y[j]):B.R[late[j-B.n]];
    Q.push(v,v,B.P[j+1],B.P[j+1]);}
  Q.push(B.Z,0,0);
  function cells(W){const E=[];for(let j=D.L.a;j<D.L.b;++j){
    const e=D.id.get(j+","+W[j]+","+W[j+1]);need(Number.isInteger(e),"actual ordered one-of-two marked phase");E.push(e);
  }return E;}
  const a=cells(A),b=cells(Q),p=D.F.P.first.find(p=>p.a===D.G.cell[a[0]].a&&p.b===D.G.cell[b[0]].a),path=[p];
  need(p,"earliest actual pair start");
  for(let j=0;j<a.length;++j){const X=path.at(-1).next.find(X=>X.q.good&&X.e===a[j]&&X.f===b[j]);need(X,"both route cells and packet distinctness are literal");path.push(X.q);}
  return {words:[a,b],path,root:[p.a,p.b]};
}
function ceNativeData(h=1){
  const B=ceNative(h),D=sbData(B),F=D.F,A=ceWords(B,D,[],[0,2]);let P=F.P;
  for(const c of B.cuts){const p=A.path[c-D.L.a];P=dmCut(P,D.L,c,p.a,p.b,A.root);}
  const g=B.marks.slice(0,B.n).map(([M])=>F.variable.get(D.id.get(M.j+","+M.wire+","+M.wire)));
  need(B.marks.slice(B.n).flat().every(M=>g[B.R.indexOf(M.wire)]===F.variable.get(D.id.get(M.j+","+M.wire+","+M.wire))),
    "both observed physical stages lose the same genuine bottleneck capacity per rail");
  return {B,D,F,P,g,A};
}

const incidence = {twin:apTwinTest(),lower:apLower(),cxAudit:{...cxAudit},bkAudit:{...bkAudit}};
const originalInput = (() => {
const {B,D,F,P,g,A}=ceNativeData(1),R=dcReach(P,D.L.a,D.L.b),C=apBuild(F,P),W=apProbe(C,A)[B.mid-D.L.a];
return {n:B.G.n,e:B.G.E.length,L:[D.L.a,D.L.b],cuts:B.cuts,h:F.h,g,cap:fxSupply(F,A.words.flat()),scans:C.avoidTests,data:[F.Q,F.groups.map((R,g)=>[g,R.s,R.d,R.lo,R.hi]),F.sign],classes:C.info.get(W.p).classes,old:cxOld(F,A),mins:sbOriginal(B).min};
})();
const clippedCapacity = (() => {
const {B,D,F,P,g,A}=ceNativeData(1),C=ceBuild(F,P),i=B.mid-D.L.a,at=K=>cePrefix(C,ceWords(B,D,K,[0,2]),i),cmp=(I,J,r=Infinity)=>{const a=at(I),b=at(J),Z=ceCompare(C,a.p,a.H,b.H,{rMax:r});return {...Z,suffix:Z.suffix?.map(U=>[U.X.e,U.X.f])};},Y=ceSolve(C),Z=apSolve(C),pins=B.marks.slice(0,B.n).map(([M])=>{const e=D.id.get(M.j+","+M.wire+","+M.wire);return [D.G.cell[e].row,e];}),N=slPin(P,D.L,new Map(pins)),R=ceSolve(ceBuild(F,N));return {eq:cmp([0,1],[2,3]),sat:cmp([],[0]),diff:cmp([0,1],[0,2]),old:{states:Z.states,arcs:Z.arcs,peak:Z.peak},new:{status:Y.status,states:Y.states,arcs:Y.arcs,peak:Y.peak,width:Y.width,merges:Y.merges,semantic:Y.semantic,scans:Y.scans},negative:R.status,oldNegative:fxExact(F,N).status};
})();
return {incidence, originalInput, clippedCapacity};
})();
console.log(JSON.stringify(output,null,2));
