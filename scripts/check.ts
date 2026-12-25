import {readFileSync as read} from 'node:fs'
import assert from 'node:assert/strict'
const source=read('ShortPeriods.typ','utf8')
assert.deepEqual([...source.matchAll(/^\[(\d+)\] /gm)].map(m=>+m[1]),Array.from({length:20},(_,i)=>i+1))
for (const term of ['steven-khimba','6060749d36bf85bb0f0223304becb2e096946949','10.1016/j.crma.2007.01.019','10.2478/udt-2020-0011','10.1007/BF02807410','10.5281/zenodo.25532145','spz_relative','qualitative assertion','outside the two bundled Lean replays']) assert(source.includes(term))
const fac=[0]
for(let i=1;i<=730;i++)fac[i]=Math.floor(i/3)+fac[Math.floor(i/3)]
function v(n:number,k:number){return fac[n]-fac[k]-fac[n-k]}
for(let R=1;R<=364;R=3*R+1)for(let X=0;X<=R;X++)for(let A=0;A<=R;A++){
 const u=v(R+X,A)+v(R+A,X)
 assert.equal(u,v(R+X,X)+v(R+A,A))
 if(9*A===X)assert.equal(u>=2,X.toString(3).includes('2'))
}
function gcd(a:number,b:number):number{return b?gcd(b,a%b):a}
for(let q=2;q<=300;q++)if(q%3){
 for(let z=1;z<q;z++)if(gcd(q,z)===1){
 let D=0,E=0,L=0,r=z
 do{const h=Math.min(r,q-r);D+=Math.max(3*h-q,0);E+=4*h*h-q*h;L++;r=3*r%q}while(r!==z)
 assert.equal(E,q*D)
 const n=3n**BigInt(L)-1n
 if(D>0&&n%BigInt(2*q)===0n)assert(n*BigInt(D*D)>BigInt(4*q*(q+D)))
 }
}
console.log('PASS references, binomial valuations and orbit checks')
