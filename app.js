'use strict';
const $=id=>document.getElementById(id);
let word, list, selected;
const button=(text,action,label)=>{
  const b=document.createElement('button');
  b.type='button'; b.textContent=text; b.onclick=action;
  b.title=label; b.setAttribute('aria-label',label); return b;
};
function loadWord(s){
  word=s; $('word').value=s; list=matches(word); select(list.length-1);
}
function select(index) {
  selected=list.length?(index+list.length)%list.length:0;
  const [i,r]=list[selected]||[0,0];
  $('length').textContent=word.length+' bit'+(word.length===1?'':'s');
  $('total').textContent=list.length+(list.length===1?' match':' matches');
  $('bits').replaceChildren(...[...word].map((bit,j)=>{
    const b=button(bit,()=>{
      loadWord(word.slice(0,j)+(1-Number(bit))+word.slice(j+1));
      $('bits').children[j].focus({preventScroll:true});
    },'Bit '+(j+1)+' is '+bit+'. Flip bit');
    if(j>=i-r&&j<i+r)b.className=j<i?'a':'b';
    return b;
  }));
  const ones=[...word.slice(i,i+r)].filter(x=>x==='1').length;
  const counts=(r-ones)+' zero'+(r-ones===1?'':'s')+' · '+ones+' one'+(ones===1?'':'s');
  $('left').textContent=r?'Left '+counts:'No matching neighbors';
  $('right').textContent=r?'Right '+counts:'';
  $('chart').replaceChildren(...list.map(([c,h],j)=>{
    const b=button('',()=>{ select(j); $('chart').children[j].focus({preventScroll:true}); },
      'Split after bit '+c+', half-length '+h);
    b.style.left=100*c/word.length+'%';
    b.style.bottom=100*h/(Math.floor(word.length/2)+1)+'%';
    b.classList.toggle('active',j===selected); b.setAttribute('aria-pressed',String(j===selected));
    return b;
  }));
  $('where').textContent=r?'Split '+i+' · '+r+' bit'+(r===1?'':'s')+' per half':'Try 0110';
  $('next').disabled=$('prev').disabled=list.length<2;
}
$('prev').onclick=()=>select(selected-1);
$('next').onclick=()=>select(selected+1);
document.querySelectorAll('[data-word]').forEach(b=>b.onclick=()=>loadWord(b.dataset.word));
document.querySelector('form').onsubmit=e=>{e.preventDefault();loadWord($('word').value);};
loadWord('011010011010');
