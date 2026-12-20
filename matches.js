'use strict';
// Pairs are stored as [center, half-length]. Bit positions start at zero.
function matches(word) {
  const p=[0], found=[];
  for(const bit of word) p.push(p[p.length-1]+Number(bit));
  for(let r=1;2*r<=word.length;r++) {
    for(let i=r;i+r<=word.length;i++) {
      if(p[i-r]+p[i+r]===2*p[i]) found.push([i,r]);
    }
  }
  return found;
}
if(typeof module!=='undefined') module.exports=matches;
