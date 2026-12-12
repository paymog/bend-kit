import Base
import ./cursor-proof.bend as K
import ./cursor-shift-proof.bend as S
import ./window-proof.bend as W
import ./window-rest-proof.bend as R
import ./frame-header-proof.bend as H
import ./feed-proof.bend as F
import ./uint-proof.bend as U
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def move(+len: U32,+i: U32,+n: U32,fit: N.le(Nat.add(U32.to_nat(i),U32.to_nat(n)),U32.to_nat(len))) ->
  {U32.to_nat(U32.add(i,n)) == Nat.add(U32.to_nat(i),U32.to_nat(n)) : Nat}:
  +end = Nat.add(U32.to_nat(i),U32.to_nat(n))
  +top = U32.to_nat(len)
  L.u32_add_nat(i,n,N.lt_of_le_of_lt(end,top,L.pow2(32n),fit,L.u32_to_nat_lt(len)))

def after_header(+h: H.Header,+len: U32,+t: T.Tree<U32>,+i: U32,+rest: String,+span: K.Span<len,t,i,len,H.text(h) ++ rest>) ->
  K.Span<len,t,U32.add(i,5),len,rest>:
  match h:
    case H.Header{+tag,+a,+b,+c,+d}:
      +head = H.text(H.Header{tag,a,b,c,d})
      %R.drop_prefix(SNil{},rest) : K.Span<len,t,U32.add(i,5),len,_>
      S.shift(len,t,i,len,head ++ rest,5,span,H.room(head,rest,5n,{==}))

def subspan(+len: U32,+t: T.Tree<U32>,+i: U32,+j: U32,+p: String,+q: String,
  +next: {U32.to_nat(j) == Nat.add(U32.to_nat(i),String.length(p)) : Nat},span: K.Span<len,t,i,len,p ++ q>) -> K.Span<len,t,i,j,p>:
  K.Span{edge,loaded,view} = span
  +n = String.length(p)
  +fit = H.room(p,q,n,{==})
  K.Span{next,
    (%Equal.sym(Nat,U32.to_nat(j),Nat.add(U32.to_nat(i),n),next) : N.le(_,U32.to_nat(len)); K.size_fit(i,len,len,n,String.length(p ++ q),edge,loaded,fit)),
    H.prefix(F.octets(len,t),i,p,q,n,{==},view)}

def extent(+j: Nat,+i: Nat,+b: Nat,+size: Nat,at: {j == Nat.add(i,1n) : Nat},width: {size == Nat.add(4n,b) : Nat}) ->
  {Nat.add(j,size) == Nat.add(Nat.add(i,5n),b) : Nat}:
  %Equal.sym(Nat,j,Nat.add(i,1n),at) : {Nat.add(_,size) == Nat.add(Nat.add(i,5n),b) : Nat}
  %Equal.sym(Nat,size,Nat.add(4n,b),width) : {Nat.add(Nat.add(i,1n),_) == Nat.add(Nat.add(i,5n),b) : Nat}
  Equal.trans(Nat,Nat.add(Nat.add(i,1n),Nat.add(4n,b)),Nat.add(i,Nat.add(5n,b)),Nat.add(Nat.add(i,5n),b),
    N.add_assoc(i,1n,Nat.add(4n,b)),Equal.sym(Nat,Nat.add(Nat.add(i,5n),b),Nat.add(i,Nat.add(5n,b)),N.add_assoc(i,5n,b)))

type Parts<-len: U32,-t: T.Tree<U32>,-i: U32,-size: U32,-body: String,-rest: String> is Data:
  Parts{fits: {Bytes.fits(len,U32.add(i,1),size) == True{} : Bool},
    payload: K.Span<len,t,U32.add(i,5),U32.add(U32.add(i,1),size),body>, unread: K.Span<len,t,U32.add(U32.add(i,1),size),len,rest>}

def body_parts(+len: U32,+t: T.Tree<U32>,+i: U32,+size: U32,+body: String,+rest: String,
  +after: K.Span<len,t,U32.add(i,5),len,body ++ rest>,+one: {U32.to_nat(U32.add(i,1)) == Nat.add(U32.to_nat(i),1n) : Nat},
  five: {U32.to_nat(U32.add(i,5)) == Nat.add(U32.to_nat(i),5n) : Nat},width: {U32.to_nat(size) == Nat.add(4n,String.length(body)) : Nat}) ->
  Parts<len,t,i,size,body,rest>:
  K.Span{edge,loaded,_} = after
  +j = U32.add(i,1)
  +start = U32.add(i,5)
  +end = U32.add(j,size)
  +n = String.length(body)
  +sum = Nat.add(U32.to_nat(start),n)
  +eq = Equal.trans(Nat,Nat.add(U32.to_nat(j),U32.to_nat(size)),Nat.add(Nat.add(U32.to_nat(i),5n),n),sum,
    extent(U32.to_nat(j),U32.to_nat(i),n,U32.to_nat(size),one,width),Equal.cong(Nat,Nat,x => Nat.add(x,n),Nat.add(U32.to_nat(i),5n),U32.to_nat(start),Equal.sym(Nat,U32.to_nat(start),Nat.add(U32.to_nat(i),5n),five)))
  +space = K.size_fit(start,len,len,n,String.length(body ++ rest),edge,loaded,H.room(body,rest,n,{==}))
  +fit : N.le(Nat.add(U32.to_nat(j),U32.to_nat(size)),U32.to_nat(len)) = (%Equal.sym(Nat,Nat.add(U32.to_nat(j),U32.to_nat(size)),sum,eq) : N.le(_,U32.to_nat(len)); space)
  +step = Equal.trans(Nat,U32.to_nat(end),Nat.add(U32.to_nat(j),U32.to_nat(size)),sum,move(len,j,size,fit),eq)
  Parts{U.fits(len,j,size,fit),subspan(len,t,start,end,body,rest,step,after),R.advance(len,t,start,end,len,body,rest,step,after)}

def parts(+h: H.Header,+len: U32,+t: T.Tree<U32>,+i: U32,+body: String,+rest: String,
  +span: K.Span<len,t,i,len,H.text(h) ++ (body ++ rest)>,width: {U32.to_nat(H.size(h)) == Nat.add(4n,String.length(body)) : Nat}) ->
  Parts<len,t,i,H.size(h),body,rest>:
  K.Span{edge,loaded,_} = span
  +fit = K.size_fit(i,len,len,5n,String.length(H.text(h) ++ (body ++ rest)),edge,loaded,H.room(H.text(h),body ++ rest,5n,H.wide(h)))
  body_parts(len,t,i,H.size(h),body,rest,after_header(h,len,t,i,body ++ rest,span),
    move(len,i,1,U.tag_room(U32.to_nat(i),U32.to_nat(len),fit)),move(len,i,5,fit),width)
