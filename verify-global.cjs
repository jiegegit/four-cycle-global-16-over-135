
const c=x=>new Map(x?[[0,BigInt(x)]]:[]), v=i=>new Map([[16**i,1n]]);
function plus(...ps){let r=new Map;for(const p of ps)for(const [k,w] of p){let a=(r.get(k)||0n)+w;if(a)r.set(k,a);else r.delete(k)}return r;}
const scale=(p,n)=>new Map([...p].map(([k,w])=>[k,w*BigInt(n)]));
const sub=(a,b)=>plus(a,scale(b,-1));
function mul(...ps){return ps.reduce((a,b)=>{let r=new Map;for(const [k,w] of a)for(const [l,u] of b){let s=(r.get(k+l)||0n)+w*u;if(s)r.set(k+l,s);else r.delete(k+l)}return r;},c(1));}
function cert(order,parts=[]){
 const X=Array.from({length:5},(_,i)=>v(i)); for(const [i,j] of parts)X[i]=plus(X[i],X[j]); const L=scale(plus(...X),2);
 const A=order.map(j=>plus(...X.slice(0,j+1)));
 const M=A.map(x=>sub(L,x)), P=A.map(x=>plus(L,x));
 const F=sub(mul(L,L,L,L),mul(...A));
 const U=mul(...P);
 const B=A.map((_,i)=>plus(...[0,1,2,3].map(k=>scale(mul(...Array.from({length:k},(_,j)=>A[(i+j)%4]),M[(i+k)%4],...Array(3-k).fill(L)),(-1)**k))));
 const T=plus(...M.map((x,i)=>mul(x,...P.filter((_,j)=>i!==j))));
 const R=plus(...A.map((x,i)=>{let y=sub(x,A[(i+1)%4]);return mul(y,y)}));
 return sub(scale(mul(L,L,sub(mul(F,T),mul(U,plus(...B)))),135),scale(mul(R,F,U),16));
}

function perms(xs) {
  return xs.length ? xs.flatMap((x,i) => perms(xs.filter((_,j) => i !== j)).map(p => [x,...p])) : [[]];
}
let charts = 0, minTerms = Infinity, maxTerms = 0;
for (const order of perms([0,1,2,3])) {
  for (const parts of [[[1,3]],[[3,1]]]) {
    const polynomial = cert(order, parts);
    const valid = [...polynomial].every(([k,n]) =>
      n > 0n && k.toString(16).split('').reduce((a,b) => a + parseInt(b,16),0) === 10);
    if (!valid) throw new Error('Invalid coefficient: ' + JSON.stringify({order,parts}));
    for (const i of [1,2,3]) {
      if ((polynomial.get(10*16**i) ?? 0n) <= 0n) {
        throw new Error('Missing positive pure gap term: ' + JSON.stringify({order,parts,i}));
      }
    }
    charts++;
    minTerms = Math.min(minTerms, polynomial.size);
    maxTerms = Math.max(maxTerms, polynomial.size);
  }
}
if (charts !== 48) throw new Error('Incomplete cover');
console.log(`PASS: ${charts} charts, ${minTerms}-${maxTerms} nonzero monomials per chart, all coefficients nonnegative; strict gap terms verified.`);
