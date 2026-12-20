'use strict';
const assert=require('node:assert/strict'), matches=require('./matches.js');
// Independent definition using starting positions and direct comparison of sorted halves.
function direct(s) {
  const ordered=t=>[...t].sort().join('');
  const result=[];
  for(let start=0;start<s.length;start++) {
    for(let r=1;start+2*r<=s.length;r++) {
      if(ordered(s.slice(start,start+r))===ordered(s.slice(start+r,start+2*r)))
        result.push([start+r,r]);
    }
  }
  return result.sort(([i,r],[j,t])=>r-t||i-j);
}
assert.deepEqual(matches('0000'),[[1,1],[2,1],[3,1],[2,2]]);
assert.deepEqual(matches('0110'),[[2,1],[2,2]]);
assert.deepEqual(matches(''),[]);
// OEIS A268084, offset 1, initial terms for regression testing.
const reference=[0,0,0,1,2,3,4,4,5,6,7,8,10,11,12,14,15,17];
let count=0;
for(let n=1;n<=reference.length;n++){
  let best=Infinity,witness;
  for(let m=0;m<2**n;m++) {
    const s=m.toString(2).padStart(n,'0'), a=matches(s);
    if(n<=14) assert.deepEqual(a,direct(s));
    if(a.length<best){best=a.length;witness=s;}
    count++;
  }
  assert.equal(best,reference[n-1]);
  console.log(n,best,witness);
}
console.log('All',count,'words passed the minimum checks through length 18. Pair lists agree through length 14.');
