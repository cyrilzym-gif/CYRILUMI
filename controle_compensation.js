"use strict";
// CYRILUMI · Compensation. Cyril Szymanski avec ChatGPT et Codex.
// Tests exacts sur profils synthétiques. Exécution avec node controle_compensation.js.
function checkCompensation() {
  const sums = x => x.reduce((s,u)=>s+u,0);
  const below = (x,t) => sums(x.map(v => +(v<t)));
  const low = (x,t) => sums(x.map(v => Math.max(t-v,0)));
  const high = (x,t) => sums(x.map(v => Math.max(v-t,0)));
  function check(h, tag) { if (!h) throw Error(tag); }
  function lists(vals,n) {
    const out=[];
    function add(x,j) {
      if(x.length) out.push(x);
      if(x.length<n) for(let k=j;k<vals.length;k++) add(x.concat(vals[k]),k);
    }
    add([],0);
    return out;
  }
  const stat={transfer:0, positive:0, tight:0, shifted:0, nonzero:0, beyond:0, noRoom:0};
  const source = lists([-2,-1,0,1,2],4);
  for(const X of source) for(const Y of source) for(const H of [0,1]) {
    const m=X.length,n=Y.length,C=Y.map(y=>-y);
    // 1+beta = p/r, plus petit rapport convenable.
    let p=1,r=1,ok=true;
    for(let t=-3;t<=4;t++) {
      const u=below(X,t)*n,v=below(Y,t-H)*m;
      if(u===0 && v>0) {ok=false; break;}
      if(v*r>p*u) {p=v; r=u;}
    }
    if(!ok) continue;
    for(let c=-2;c<=2;c++) {
      const z=low(C,H-c);
      check(z===high(Y,c-H),"dualité");
      const left=r*m*(sums(C)+z);
      const right=-r*n*sums(X)+r*m*n*H+(p-r)*n*(m*c-sums(X))+p*n*high(X,c);
      check(left<=right,"transfert");
      stat.transfer++;
      if (z>0) stat.positive++;
      if (left===right) stat.tight++;
    }
  }
  // Invariance par translation. On pose q*=0 et q=-Z.
  // Comparaison stricte sous le seuil sur (-R,U] avec eta=e/4.
  const A=lists([-4,-3,-2,-1,0,1,2,3,4],5).filter(x=>sums(x)===0);
  const B=lists([-20,-6,-3,-1,0,1,2,4,8],4);
  for(const X of A) for(const C of B) {
    const U=X[X.length-1],m=X.length,n=C.length;
    for(const R of [1,3,6]) {
      // À chaque entier t les comptages sont constants sur (t-1,t].
      let e=0;
      for(let t=1-R;t<=U;t++) {
        const diff=4*m*below(C,t)-32*n*below(X,t);
        while(e*m*n<diff) e++;
      }
      if(e>2) continue;
      for(let d=-R;d<=1;d++) {
        const z=low(C,d),qn=-z,L=qn-sums(C);
        check(low(C,-R)<=z,"seuil");
        check(L<=R*n,"borne par le rayon");
        check(4*L<=(e*R+(28+e)*U)*n,"borne par intégration");
        const budget=(e*R*(U+R)+32*U*R)*n;
        check(4*(U+R)*L<=budget,"compensation");
        stat.shifted++;
        if(z>0) stat.nonzero++;
        if(C.some(v=>qn-n*v>n*R)) stat.beyond++;
        if(-4*(U+R)*sums(C)>budget) stat.noRoom++;
      }
    }
  }
  {
    const X0=[0,24], Y=[0,80], D=Y.map(t=>-t), R=24;
    const Z=low(D,-24)/2, q=-Z;
    for(let t=-1;t<=81;t++) check(below(Y,t)<=below(X0,t),"exemple codimension");
    for(let t=-23;t<=0;t++) check(below(D,t)<=1+16*below([0],t),"exemple spectral");
    check(q+Z===0 && q+Z-R===-24,"exemple portée");
    check(high(X0,24)===0 && Z===28 && Z===high(Y,24)/2,"exemple dual");
    check(-sums(Y)/2+Z===-sums(X0)/2,"exemple transfert");
    check(q-sums(D)/2===R/2 && q-Math.min(...D)>R,"exemple final");
  }
  // Sans condition de portée, C=(48,0), q*=q=48, U=0, R=24, eta=1/2.
  const C=[48,0];
  for(let t=25;t<=48;t++) check(below(C,t)<=1+16*below([48],t),"comparaison sans portée");
  check(48-24>0 && low(C,24)>0,"portée manquante");
  check(low(C,0)===0 && 2*below(C,48)<=2 && 48-sums(C)/2>12,"contre-exemple");
  return stat;
}
console.log(checkCompensation());
