"use strict";
// CYRILUMI · Plafond de division. Cyril Szymanski avec ChatGPT et Codex.
// Tests exacts sur profils synthétiques. Exécution avec node controle_plafond.js.
function checkPlafond() {
  const sums = x => x.reduce((s,u)=>s+u,0);
  const low = (x,t) => sums(x.map(v=>Math.max(t-v,0)));
  const high = (x,t) => sums(x.map(v=>Math.max(v-t,0)));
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

  const profiles=lists([-2,-1,0,1,2],4);
  const stat={profiles:profiles.length, tests:0, empty:0, feasible:0,
              intervals:0, points:0, positiveMinimum:0, words:0, stricter:0};
  for(const C of profiles) for(const B of [-2,-1,0,1,2]) for(const R of [1,2,4]) {
    const n=C.length,muN=sums(C),dual=C.map(v=>-v);
    for(let S=-3;S<=3;S++) {
      // S est le minimum des plafonds. Les sommes low et high valent n fois les moyennes.
      const t=B+S-R, allowance=n*S-muN, cap=low(C,t)<=allowance;
      const excess=high(C,t), reflected=low(dual,R-B-S);
      check(excess===reflected,"réflexion");
      check(low(C,t)-allowance===excess-n*(R-B),"identité de bilan");
      check(cap===(excess<=n*(R-B)) && cap===(reflected<=n*(R-B)),"critères au plafond");

      // p=k/n parcourt une grille incluant μ, tous les entiers admissibles et S.
      // Le résidu est multiplié par n² pour conserver un calcul entier.
      let found=false,integerFound=false,minimum=Infinity,last=Infinity;
      for(let k=muN;k<=n*S;k++) {
        const deficit=sums(C.map(v=>Math.max(n*(B-R-v)+k,0)));
        const residual=Math.max(0,n*(muN-k)+deficit);
        check(residual<=last,"décroissance du résidu");
        if(deficit<=n*(k-muN)) {
          found=true;
          if(k%n===0) integerFound=true;
        }
        last=residual;
        minimum=Math.min(minimum,residual);
        stat.points++;
      }
      check(found===cap && integerFound===cap,"existence et plafond");
      stat.tests++;
      if(cap) stat.feasible++;
      if(muN>n*S) stat.empty++;
      else {
        check(minimum===n*Math.max(0,low(C,t)-allowance),"résidu minimal au plafond");
        stat.intervals++;
        if(minimum>0) stat.positiveMinimum++;
      }
      for(const m of [B+S,B+S+1,B+S+2]) {
        const word=low(C,m-R)<=allowance;
        check(!word || cap,"condition par mot");
        if(m===B+S) check(word===cap,"égalité des seuils");
        stat.words++;
        if(cap && !word) stat.stricter++;
      }
    }
  }
  // C=(-2,0,2), μ=0, B=1, R=2, S=1 et m=3.
  // Au plafond le déficit vaut 2/3. Le mot donne 4/3 pour une marge de 1.
  const C=[-2,0,2],B=1,R=2,S=1,m=3;
  check(m>=B+S && sums(C)===0 && low(C,B+S-R)===2 && low(C,m-R)===4,
        "exemple de séparation");
  check(stat.stricter>0 && stat.positiveMinimum>0 && stat.empty>0,"cas limites");
  return stat;
}
console.log(checkPlafond());
