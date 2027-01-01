import Base
import ./list-view-proof.bend as V
import ./layout-proof.bend as G
import ./trace-layout.bend as Trace
import ../lemmas/lemmas.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/u32.bend as W

def start(+s: Nat,+n: Nat) -> Nat: Nat.min(s,n)

def width(+s: Nat,+m: Nat,+n: Nat) -> Nat: Nat.min(m,Nat.sub(n,start(s,n)))

def view(+xs: List<&2,F32>,+s: Nat,+m: Nat) -> List<&2,F32>:
  List.take(&2,F32,List.drop(&2,F32,xs,start(s,V.length(xs))),width(s,m,V.length(xs)))

def clamp(+len: U32,+from: U32,+count: U32) ->
  {U32.to_nat(U32.min(count,U32.sub(len,U32.min(from,len)))) == width(U32.to_nat(from),U32.to_nat(count),U32.to_nat(len)) : Nat}:
  +s = U32.min(from,len)
  +n = U32.to_nat(len)
  +m = U32.to_nat(count)
  +a = U32.to_nat(from)
  +rest = U32.sub(len,s)
  +e = W.u32_min_to_nat(from,len)
  +h : P.le(U32.to_nat(s),n) = (%Equal.sym(Nat,U32.to_nat(s),start(a,n),e) : P.le(_,n); N.min_le_right(a,n))
  +sub = L.u32_sub_nat(len,s,h)
  Equal.trans(Nat,U32.to_nat(U32.min(count,rest)),Nat.min(m,U32.to_nat(rest)),width(a,m,n),W.u32_min_to_nat(count,rest),
    Equal.cong(Nat,Nat,x => Nat.min(m,x),U32.to_nat(rest),Nat.sub(n,start(a,n)),
      Equal.trans(Nat,U32.to_nat(rest),Nat.sub(n,U32.to_nat(s)),Nat.sub(n,start(a,n)),sub,
        Equal.cong(Nat,Nat,x => Nat.sub(n,x),U32.to_nat(s),start(a,n),e))))

def span(+s: Nat,+m: Nat,+n: Nat) -> P.le(Nat.add(start(s,n),width(s,m,n)),n):
  +i = start(s,n)
  +rest = Nat.sub(n,i)
  +k = width(s,m,n)
  +h = N.min_le_right(s,n)
  +e = Equal.trans(Nat,Nat.add(i,rest),Nat.add(rest,i),n,N.add_comm(i,rest),N.sub_add_cancel(n,i,h))
  %e : P.le(Nat.add(i,k),_)
  N.add_le_add_left(k,rest,i,N.min_le_right(m,rest))

def buffer_span(+len: U32,+from: U32,+count: U32) ->
  P.le(Nat.add(U32.to_nat(U32.min(from,len)),U32.to_nat(U32.min(count,U32.sub(len,U32.min(from,len))))),U32.to_nat(len)):
  +a = U32.to_nat(from)
  +b = U32.to_nat(count)
  +n = U32.to_nat(len)
  +s = U32.min(from,len)
  +m = U32.min(count,U32.sub(len,s))
  %Equal.sym(Nat,U32.to_nat(s),start(a,n),W.u32_min_to_nat(from,len)) : P.le(Nat.add(_,U32.to_nat(m)),n)
  %Equal.sym(Nat,U32.to_nat(m),width(a,b,n),clamp(len,from,count)) : P.le(Nat.add(start(a,n),_),n)
  span(a,b,n)

def drop_length(+xs: List<&2,F32>,n: Nat) ->
  {V.length(List.drop(&2,F32,xs,n)) == Nat.sub(V.length(xs),n) : Nat}:
  match xs n:
    case Nil{} 0n: {==}
    case Nil{} 1n++p: {==}
    case Con{x,t} 0n: {==}
    case Con{x,t} 1n++p: drop_length(t,p)

def take_length(+xs: List<&2,F32>,n: Nat,h: P.le(n,V.length(xs))) -> {V.length(List.take(&2,F32,xs,n)) == n : Nat}:
  match xs n:
    case Nil{} 0n: {==}
    case Nil{} 1n++p: Empty.absurd({0n == 1n+p : Nat},P.ft(h))
    case Con{x,t} 0n: {==}
    case Con{x,t} 1n++p:
      Equal.cong(Nat,Nat,i => 1n+i,V.length(List.take(&2,F32,t,p)),p,take_length(t,p,h))

def drop_at(+xs: List<&2,F32>,n: Nat,+j: Nat) -> {V.nth(List.drop(&2,F32,xs,n),j) == V.nth(xs,Nat.add(n,j)) : F32}:
  match xs n:
    case Nil{} 0n: {==}
    case Nil{} 1n++p: {==}
    case Con{x,t} 0n: {==}
    case Con{x,t} 1n++p: drop_at(t,p,j)

def take_at(+xs: List<&2,F32>,n: Nat,j: Nat,h: P.lt(j,n)) -> {V.nth(List.take(&2,F32,xs,n),j) == V.nth(xs,j) : F32}:
  match xs n j:
    case Nil{} _ _: {==}
    case Con{x,t} 0n j: Empty.absurd({V.nth(Nil{},j) == V.nth(Con{x,t},j) : F32},P.lt_zero(j,h))
    case Con{x,t} 1n++p 0n: {==}
    case Con{x,t} 1n++p 1n++k: take_at(t,p,k,h)

def length(+xs: List<&2,F32>,+s: Nat,+m: Nat) -> {V.length(view(xs,s,m)) == width(s,m,V.length(xs)) : Nat}:
  +n = V.length(xs)
  +i = start(s,n)
  +k = width(s,m,n)
  +rest = List.drop(&2,F32,xs,i)
  take_length(rest,k,
    (%Equal.sym(Nat,V.length(rest),Nat.sub(n,i),drop_length(xs,i)) : P.le(k,_); N.min_le_right(m,Nat.sub(n,i))))

def at(+xs: List<&2,F32>,+s: Nat,+m: Nat,+j: Nat,h: P.lt(j,width(s,m,V.length(xs)))) ->
  {V.nth(view(xs,s,m),j) == V.nth(xs,Nat.add(start(s,V.length(xs)),j)) : F32}:
  +n = V.length(xs)
  +i = start(s,n)
  +k = width(s,m,n)
  +rest = List.drop(&2,F32,xs,i)
  Equal.trans(F32,V.nth(view(xs,s,m),j),V.nth(rest,j),V.nth(xs,Nat.add(i,j)),take_at(rest,k,j,h),drop_at(xs,i,j))

def word_width(+len: U32,+from: U32,+count: U32) -> U32:
  U32.min(count,U32.sub(len,U32.min(from,len)))
