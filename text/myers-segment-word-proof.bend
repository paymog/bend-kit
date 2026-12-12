import Base
import ./myers-clip-proof.bend as C
import ./myers-index-probe-proof.bend as I
import ./myers-segment-proof.bend as G
import ./myers-trim-proof.bend as T
import ../bytes/copy-model.bend as Copy
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def mirrored(+base: Nat,+len: Nat,+x: Nat,h: N.le(1n+x,len)) ->
  {Nat.sub(Nat.sub(Nat.add(base,len),1n),x) == Nat.add(base,Nat.sub(len,1n+x)) : Nat}:
  +r = Nat.sub(len,1n+x)
  %N.sub_add_cancel(len,1n+x,h) : {Nat.sub(Nat.sub(Nat.add(base,_),1n),x) == Nat.add(base,r) : Nat}
  %Equal.sym(Nat,Nat.add(r,1n+x),1n+Nat.add(r,x),N.add_succ(r,x)) : {Nat.sub(Nat.sub(Nat.add(base,_),1n),x) == Nat.add(base,r) : Nat}
  %Equal.sym(Nat,Nat.add(base,1n+Nat.add(r,x)),1n+Nat.add(base,Nat.add(r,x)),N.add_succ(base,Nat.add(r,x))) :
    {Nat.sub(Nat.sub(_,1n),x) == Nat.add(base,r) : Nat}
  %P.sub_zero(Nat.add(base,Nat.add(r,x))) : {Nat.sub(_,x) == Nat.add(base,r) : Nat}
  %N.add_assoc(base,r,x) : {Nat.sub(_,x) == Nat.add(base,r) : Nat}
  N.add_sub_cancel(Nat.add(base,r),x)

def add_bound(+aw: U32,+bw: U32,+a: Nat,+b: Nat,+cap: Nat,+ea: {U32.to_nat(aw) == a : Nat},+eb: {U32.to_nat(bw) == b : Nat},
  pow: {cap == L.pow2(32n) : Nat},fit: N.lt(Nat.add(a,b),cap)) -> {U32.to_nat(U32.add(aw,bw)) == Nat.add(a,b) : Nat}:
  +room : N.lt(Nat.add(U32.to_nat(aw),U32.to_nat(bw)),L.pow2(32n)) = (
    %Equal.sym(Nat,U32.to_nat(aw),a,ea) : N.lt(Nat.add(_,U32.to_nat(bw)),L.pow2(32n))
    %Equal.sym(Nat,U32.to_nat(bw),b,eb) : N.lt(Nat.add(a,_),L.pow2(32n))
    %pow : N.lt(Nat.add(a,b),_)
    fit)
  %ea : {U32.to_nat(U32.add(aw,bw)) == Nat.add(_,b) : Nat}
  %eb : {U32.to_nat(U32.add(aw,bw)) == Nat.add(U32.to_nat(aw),_) : Nat}
  L.u32_add_nat(aw,bw,room)

def reverse_word(+base: U32,+count: U32,+w: U32,+a: Nat,+n: Nat,+x: Nat,
  +ee: {U32.to_nat(U32.add(base,count)) == Nat.add(a,n) : Nat},+ex: {U32.to_nat(w) == x : Nat},inside: N.lt(x,n)) ->
  {U32.to_nat(U32.sub(U32.sub(U32.add(base,count),1),w)) == Nat.add(a,Nat.sub(n,1n+x)) : Nat}:
  +end = U32.add(base,count)
  +last = U32.sub(end,1)
  +size = Nat.add(a,n)
  +fit = N.succ_le_of_lt(x,n,inside)
  +sum : N.le(1n+x,size) = N.le_trans(1n+x,n,size,fit,N.le_add_left(n,a))
  +one : N.le(1n,U32.to_nat(end)) = (
    %Equal.sym(Nat,U32.to_nat(end),size,ee) : N.le(1n,_)
    N.le_trans(1n,1n+x,size,N.le_add_right(1n,x),sum))
  +ep = Equal.trans(Nat,U32.to_nat(last),Nat.sub(U32.to_nat(end),1n),Nat.sub(size,1n),L.u32_sub_nat(end,1,one),
    Equal.cong(Nat,Nat,j => Nat.sub(j,1n),U32.to_nat(end),size,ee))
  +bounds : N.le(U32.to_nat(w),U32.to_nat(last)) = (
    %Equal.sym(Nat,U32.to_nat(w),x,ex) : N.le(_,U32.to_nat(last))
    %Equal.sym(Nat,U32.to_nat(last),Nat.sub(size,1n),ep) : N.le(x,_)
    Copy.le_sub_of_add_le(1n,x,size,sum))
  %Equal.sym(Nat,U32.to_nat(U32.sub(last,w)),Nat.sub(U32.to_nat(last),U32.to_nat(w)),L.u32_sub_nat(last,w,bounds)) : {_ == Nat.add(a,Nat.sub(n,1n+x)) : Nat}
  %Equal.sym(Nat,U32.to_nat(last),Nat.sub(size,1n),ep) : {Nat.sub(_,U32.to_nat(w)) == Nat.add(a,Nat.sub(n,1n+x)) : Nat}
  %Equal.sym(Nat,U32.to_nat(w),x,ex) : {Nat.sub(Nat.sub(size,1n),_) == Nat.add(a,Nat.sub(n,1n+x)) : Nat}
  mirrored(a,n,x,fit)

def address(rev: Bool,+base: U32,+count: U32,+w: U32,+a: Nat,+n: Nat,+x: Nat,+cap: Nat,
  eb: {U32.to_nat(base) == a : Nat},en: {U32.to_nat(count) == n : Nat},ex: {U32.to_nat(w) == x : Nat},
  pow: {cap == L.pow2(32n) : Nat},end: N.lt(Nat.add(a,n),cap),inside: N.lt(x,n)) ->
  {U32.to_nat(Bool.pick(U32,rev,U32.sub(U32.sub(U32.add(base,count),1),w),U32.add(base,w))) ==
   Nat.add(a,Bool.pick(Nat,rev,Nat.sub(n,1n+x),x)) : Nat}:
  match rev:
    case True{}: reverse_word(base,count,w,a,n,x,add_bound(base,count,a,n,cap,eb,en,pow,end),ex,inside)
    case False{}: add_bound(base,w,a,x,cap,eb,ex,pow,
      N.lt_of_le_of_lt(Nat.add(a,x),Nat.add(a,n),cap,N.add_le_add_left(x,n,a,N.le_of_lt(x,n,inside)),end))

def packed(rev: Bool,+base: U32,+count: U32,+w: U32) -> U32:
  Bool.pick(U32,rev,U32.sub(U32.sub(U32.add(base,count),1),w),U32.add(base,w))

type Slice<-base: U32,-count: U32,-cap: Nat,-source: C.Chars(),-part: C.Chars()> is Data:
  Slice{pre: C.Chars(), post: C.Chars(), whole: {source == T.cat(pre,T.cat(part,post)) : C.Chars()},
    start: {U32.to_nat(base) == I.width(pre) : Nat}, count: {U32.to_nat(count) == I.width(part) : Nat},
    room: N.lt(Nat.add(I.width(pre),I.width(part)),cap)}

def lookup(+rev: Bool,+base: U32,+count: U32,+w: U32,+x: Nat,+cap: Nat,+source: C.Chars(),+part: C.Chars(),+seed: Char,
  view: Slice<base,count,cap,source,part>,ew: {U32.to_nat(w) == x : Nat},pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(x,I.width(part))) ->
  {G.get(seed,source,U32.to_nat(packed(rev,base,count,w))) == G.get(seed,G.orient(rev,part),x) : Char}:
  Slice{+pre,+post,all,start,count_eq,room} = view
  +k = Nat.add(I.width(pre),G.local_index(rev,part,x))
  %Equal.sym(Nat,U32.to_nat(packed(rev,base,count,w)),k,address(rev,base,count,w,I.width(pre),I.width(part),x,cap,start,count_eq,ew,pow,room,fit)) :
    {G.get(seed,source,_) == G.get(seed,G.orient(rev,part),x) : Char}
  %Equal.sym(C.Chars(),source,T.cat(pre,T.cat(part,post)),all) : {G.get(seed,_,k) == G.get(seed,G.orient(rev,part),x) : Char}
  G.region(pre,part,post,rev,x,seed,fit)

def data_index(+rev: Bool,+base: U32,+count: U32,+w: U32,+x: Nat,+cap: Nat,+source: C.Chars(),+part: C.Chars(),
  view: Slice<base,count,cap,source,part>,ew: {U32.to_nat(w) == x : Nat},pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(x,I.width(part))) ->
  N.lt(U32.to_nat(packed(rev,base,count,w)),I.width(source)):
  Slice{+pre,+post,all,start,count_eq,room} = view
  +k = Nat.add(I.width(pre),G.local_index(rev,part,x))
  %Equal.sym(Nat,U32.to_nat(packed(rev,base,count,w)),k,address(rev,base,count,w,I.width(pre),I.width(part),x,cap,start,count_eq,ew,pow,room,fit)) :
    N.lt(_,I.width(source))
  %Equal.sym(C.Chars(),source,T.cat(pre,T.cat(part,post)),all) : N.lt(k,I.width(_))
  G.region_fits(pre,part,post,rev,x,fit)
