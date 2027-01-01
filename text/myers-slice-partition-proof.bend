import Base
import ./myers-clip-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ./myers-frontier-score-proof.bend as Score
import ./myers-index-probe-proof.bend as W
import ./myers-match-proof.bend as M
import ./myers-split-slice-proof.bend as Slice
import ./myers-segment-word-proof.bend as Word
import ./myers-trim-proof.bend as T
import ./patch-replay-effect.bend as Assoc
import ../lemmas/word-arithmetic-proof.bend as WA
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as ListL

def Width(+a: C.Chars(),+l: C.Chars(),+r: C.Chars(),e: {a == T.cat(l,r) : C.Chars()}) -> {W.width(a) == Nat.add(W.width(l),W.width(r)) : Nat}:
  %Equal.sym(C.Chars(),a,T.cat(l,r),e) : {W.width(_) == Nat.add(W.width(l),W.width(r)) : Nat}
  ListL.length_append(&2,Char,l,r)

def room_left(+offset: Nat,+x: Nat,+y: Nat,+cap: Nat,room: N.lt(Nat.add(offset,Nat.add(x,y)),cap)) -> N.lt(Nat.add(offset,x),cap):
  N.lt_of_le_of_lt(Nat.add(offset,x),Nat.add(offset,Nat.add(x,y)),cap,N.add_le_add_left(x,Nat.add(x,y),offset,N.le_add_right(x,y)),room)

def sub_width(+old: U32,+cut: U32,+x: Nat,+y: Nat,+len: {U32.to_nat(old) == Nat.add(x,y) : Nat},+left: {U32.to_nat(cut) == x : Nat}) ->
  {U32.to_nat(U32.sub(old,cut)) == y : Nat}:
  +a = U32.to_nat(old)
  +b = U32.to_nat(cut)
  +fit : N.le(b,a) = (%Equal.sym(Nat,b,x,left) : N.le(_,a); %Equal.sym(Nat,a,Nat.add(x,y),len) : N.le(x,_); N.le_add_right(x,y))
  Equal.trans(Nat,U32.to_nat(U32.sub(old,cut)),Nat.sub(a,b),y,L.u32_sub_nat(old,cut,fit),
    (%Equal.sym(Nat,a,Nat.add(x,y),len) : {Nat.sub(_,b) == y : Nat}; %Equal.sym(Nat,b,x,left) : {Nat.sub(Nat.add(x,y),_) == y : Nat}; N.add_sub_cancel_left(x,y)))

type Parts<-source: C.Chars(),-cap: Nat,-base: U32,-count: U32,-cut: U32,-l: C.Chars(),-r: C.Chars()> is Data:
  Parts{left: Word.Slice<base,cut,cap,source,l>,right: Word.Slice<U32.add(base,cut),U32.sub(count,cut),cap,source,r>}

def cut(+source: C.Chars(),+part: C.Chars(),+l: C.Chars(),+r: C.Chars(),+cap: Nat,+base: U32,+count: U32,+cut: U32,
  view: Word.Slice<base,count,cap,source,part>,+split: {part == T.cat(l,r) : C.Chars()},+bits: {U32.to_nat(cut) == W.width(l) : Nat},
  pow: {cap == L.pow2(32n) : Nat}) -> Parts<source,cap,base,count,cut,l,r>:
  Word.Slice{+pre,+post,+whole,+start,len,room} = view
  +z = W.width(pre)
  +x = W.width(l)
  +y = W.width(r)
  +pc = T.cat(pre,l)
  +cs = T.cat(r,post)
  +n = Width(part,l,r,split)
  +e : {U32.to_nat(count) == Nat.add(x,y) : Nat} = Equal.trans(Nat,U32.to_nat(count),W.width(part),Nat.add(x,y),len,n)
  +dom : N.lt(Nat.add(z,Nat.add(x,y)),cap) = (%n : N.lt(Nat.add(z,_),cap); room)
  +safe = room_left(z,x,y,cap,dom)
  +low : {source == T.cat(pre,T.cat(l,cs)) : C.Chars()} = (
    %Assoc.append_assoc(Char,l,r,post) : {source == T.cat(pre,_) : C.Chars()};
    %split : {source == T.cat(pre,T.cat(_,post)) : C.Chars()}; whole)
  +high : {source == T.cat(pc,cs) : C.Chars()} = (
    %Equal.sym(C.Chars(),T.cat(pc,cs),T.cat(pre,T.cat(l,cs)),Assoc.append_assoc(Char,pre,l,cs)) : {source == _ : C.Chars()}; low)
  +p : {U32.to_nat(U32.add(base,cut)) == W.width(pc) : Nat} = (
    %Equal.sym(Nat,W.width(pc),Nat.add(z,x),ListL.length_append(&2,Char,pre,l)) : {U32.to_nat(U32.add(base,cut)) == _ : Nat}; Word.add_bound(base,cut,z,x,cap,start,bits,pow,safe))
  +fit : N.lt(Nat.add(W.width(pc),y),cap) = (
    %Equal.sym(Nat,W.width(pc),Nat.add(z,x),ListL.length_append(&2,Char,pre,l)) : N.lt(Nat.add(_,y),cap);
    %Equal.sym(Nat,Nat.add(Nat.add(z,x),y),Nat.add(z,Nat.add(x,y)),N.add_assoc(z,x,y)) : N.lt(_,cap); dom)
  Parts{Word.Slice{pre,cs,low,start,bits,safe},Word.Slice{pc,post,high,p,sub_width(count,cut,x,y,e,bits),fit}}

def distance(+base: U32,+end: U32,+x: Nat,e: {U32.to_nat(end) == Nat.add(U32.to_nat(base),x) : Nat}) ->
  {U32.to_nat(U32.sub(end,base)) == x : Nat}:
  sub_width(end,base,U32.to_nat(base),x,e,{==})

def rebase(+base: U32,+end: U32,+mid: U32) -> {U32.sub(U32.sub(end,base),U32.sub(mid,base)) == U32.sub(end,mid) : U32}:
  +x = U32.sub(end,mid)
  +y = U32.sub(mid,base)
  +z = U32.sub(end,base)
  +w = U32.sub(U32.add(x,mid),base)
  K.restore(x,z,y,Equal.trans(U32,U32.add(x,y),w,z,K.bias(x,mid,base),
    Equal.cong(U32,U32,j => U32.sub(j,base),U32.add(x,mid),end,WA.u32_sub_add(end,mid))))

type Cut<-source: C.Chars(),-part: C.Chars(),-cap: Nat,-base: U32,-end: U32,-mid: U32,-x: Nat> is Data:
  Cut{left: Word.Slice<base,U32.sub(mid,base),cap,source,M.take(part,x)>,
    right: Word.Slice<mid,U32.sub(end,mid),cap,source,M.drop(part,x)>}

def fix_cut(+source: C.Chars(),+part: C.Chars(),+cap: Nat,+base: U32,+end: U32,+mid: U32,+x: Nat,
  sides: Parts<source,cap,base,U32.sub(end,base),U32.sub(mid,base),M.take(part,x),M.drop(part,x)>) -> Cut<source,part,cap,base,end,mid,x>:
  Parts{left,right} = sides
  +w = U32.sub(mid,base)
  Cut{left,(%WA.u32_sub_add(mid,base) : Word.Slice<_,U32.sub(end,mid),cap,source,M.drop(part,x)>;
    %U32.add_comm(base,w) : Word.Slice<_,U32.sub(end,mid),cap,source,M.drop(part,x)>;
    %rebase(base,end,mid) : Word.Slice<U32.add(base,w),_,cap,source,M.drop(part,x)>; right)}

def at_point(+source: C.Chars(),+part: C.Chars(),+cap: Nat,+base: U32,+end: U32,+mid: U32,+x: Nat,
  view: Word.Slice<base,U32.sub(end,base),cap,source,part>,point: {U32.to_nat(mid) == Nat.add(U32.to_nat(base),x) : Nat},
  pow: {cap == L.pow2(32n) : Nat},within: N.le(x,W.width(part))) -> Cut<source,part,cap,base,end,mid,x>:
  +l = M.take(part,x)
  +r = M.drop(part,x)
  +w = U32.sub(mid,base)
  fix_cut(source,part,cap,base,end,mid,x,cut(source,part,l,r,cap,base,U32.sub(end,base),w,view,
    Equal.sym(C.Chars(),T.cat(l,r),part,Score.cut(x,part)),
    Equal.trans(Nat,U32.to_nat(w),x,W.width(l),distance(base,mid,x,point),Equal.sym(Nat,W.width(l),x,Slice.width_take(x,part,within))),pow))

def prefix_count(+base: U32,+end: U32,+p: U32) -> {U32.sub(U32.sub(end,base),p) == U32.sub(end,U32.add(base,p)) : U32}:
  +point = U32.add(base,p)
  +e : {U32.sub(point,base) == p : U32} = (%U32.add_comm(p,base) : {U32.sub(_,base) == p : U32}; WA.u32_add_sub(p,base))
  %e : {U32.sub(U32.sub(end,base),_) == U32.sub(end,point) : U32}
  rebase(base,end,point)

def suffix_count(+base: U32,+end: U32,+s: U32) -> {U32.sub(U32.sub(end,base),s) == U32.sub(U32.sub(end,s),base) : U32}:
  +u = U32.add(base,s)
  +v = U32.add(s,base)
  +w = U32.sub(end,u)
  Equal.trans(U32,U32.sub(U32.sub(end,base),s),w,U32.sub(U32.sub(end,s),base),prefix_count(base,end,s),
    Equal.trans(U32,w,U32.sub(end,v),U32.sub(U32.sub(end,s),base),Equal.cong(U32,U32,x => U32.sub(end,x),u,v,U32.add_comm(base,s)),
      Equal.sym(U32,U32.sub(U32.sub(end,s),base),U32.sub(end,v),prefix_count(s,end,base))))
