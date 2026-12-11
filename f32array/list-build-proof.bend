import Base
import ./f32array.bend as A
import ./codec-model.bend as C
import ./packed-proof.bend as B
import ./frame-proof.bend as F
import ./trace-layout.bend as Trace
import ./layout-proof.bend as G
import ./list-view-proof.bend as View
import ../lemmas/lemmas.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def end(+i: Nat,+xs: List<&2,F32>) -> Nat: Nat.add(i,View.length(xs))

def step_sum(+i: Nat,+n: Nat) -> {Nat.add(1n+i,n) == Nat.add(i,1n+n) : Nat}:
  P.add_succ(i,n)

def count(+xs: List<&2,F32>,+i: Nat) -> {A.count(xs,U32.from_nat(i)) == U32.from_nat(end(i,xs)) : U32}:
  match xs:
    case Nil{}:
      Equal.cong(Nat,U32,U32.from_nat,i,Nat.add(i,0n),P.add_zero(i))
    case Con{_,+t}:
      +w = U32.from_nat(i)
      +j = U32.from_nat(1n+i)
      +p = View.length(t)
      +start = Equal.cong(U32,U32,k => A.count(t,k),(w + 1 : U32),j,L.u32_add_one(w))
      +stop = Equal.cong(Nat,U32,U32.from_nat,end(1n+i,t),Nat.add(i,1n+p),step_sum(i,p))
      Equal.trans(U32,A.count(t,(w + 1 : U32)),A.count(t,j),U32.from_nat(Nat.add(i,1n+p)),start,
        Equal.trans(U32,A.count(t,j),U32.from_nat(end(1n+i,t)),U32.from_nat(Nat.add(i,1n+p)),count(t,1n+i),stop))

def count0(+xs: List<&2,F32>,h: P.lt(View.length(xs),L.pow2(32n))) -> {U32.to_nat(A.count(xs,0)) == View.length(xs) : Nat}:
  +n = View.length(xs)
  Equal.trans(Nat,U32.to_nat(A.count(xs,0)),U32.to_nat(U32.from_nat(n)),n,
    Equal.cong(U32,Nat,U32.to_nat,A.count(xs,0),U32.from_nat(n),count(xs,0n)),
    L.u32_to_from_nat(n,G.nat_lt(n,L.pow2(32n),h)))

def address(+i: Nat,+len: U32,h: P.lt(i,U32.to_nat(len))) -> {U32.to_nat(U32.from_nat(i)) == i : Nat}:
  +n = U32.to_nat(len)
  +max = L.pow2(32n)
  L.u32_to_from_nat(i,N.lt_trans(i,n,max,G.nat_lt(i,n,h),L.u32_to_nat_lt(len)))

def writes(+xs: List<&2,F32>,out: List<&2,A.Cell>,+i: Nat) -> List<&2,A.Cell>:
  match xs:
    case Nil{}: out
    case Con{x,t}: writes(t,B.update(out,U32.from_nat(i),x),1n+i)

def writes_keeps_size(+xs: List<&2,F32>,+out: List<&2,A.Cell>,+i: Nat,+d: Nat,h: P.le(Nat.pow(2n,d),B.size(out))) ->
  P.le(Nat.pow(2n,d),B.size(writes(xs,out,i))):
  match xs:
    case Nil{}: h
    case Con{+x,+t}:
      +w = U32.from_nat(i)
      writes_keeps_size(t,B.update(out,w,x),1n+i,d,B.capacity(d,out,w,x,h))

def build(+xs: List<&2,F32>,+out: List<&2,A.Cell>,+i: Nat,+len: U32,+d: Nat,+hd: P.lt(d,32n),
  +hc: P.le(Nat.pow(2n,d),B.size(out)),+cover: F.covers(len,d),+h: P.le(end(i,xs),U32.to_nat(len))) ->
  {A.from_list.go(xs,B.heap(d,out),U32.from_nat(i)) == B.heap(d,writes(xs,out,i)) : Array<A.Cell>}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}:
      +w = U32.from_nat(i)
      +j = U32.from_nat(1n+i)
      +p = View.length(t)
      +n = U32.to_nat(len)
      +lo = Trace.strict_sum_left_bound(i,p,n,h)
      +hi = F.slot_bound(d,len,w,cover,G.move_lt(U32.to_nat(w),i,n,address(i,len,lo),lo))
      +out1 = B.update(out,w,x)
      %B.poke(d,out,w,x,hd,hi,hc) : {A.from_list.go(t,_,(w + 1 : U32)) == B.heap(d,writes(t,out1,1n+i)) : Array<A.Cell>}
      %Equal.sym(U32,(w + 1 : U32),j,L.u32_add_one(w)) : {A.from_list.go(t,B.heap(d,out1),_) == B.heap(d,writes(t,out1,1n+i)) : Array<A.Cell>}
      build(t,out1,1n+i,len,d,hd,B.capacity(d,out,w,x,hc),cover,Trace.move_le(end(1n+i,t),Nat.add(i,1n+p),n,step_sum(i,p),h))

def writes_before(+xs: List<&2,F32>,+out: List<&2,A.Cell>,+i: Nat,+k: Nat,+len: U32,+d: Nat,
  +cap: P.le(Nat.pow(2n,d),B.size(out)),+cover: F.covers(len,d),
  +h: P.le(end(i,xs),U32.to_nat(len)),+hk: P.lt(k,i)) ->
  {C.peek(writes(xs,out,i),U32.from_nat(k)) == C.peek(out,U32.from_nat(k)) : F32}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}:
      +p = View.length(t)
      +n = U32.to_nat(len)
      +at = U32.from_nat(i)
      +observed = U32.from_nat(k)
      +out1 = B.update(out,at,x)
      +hi = Trace.strict_sum_left_bound(i,p,n,h)
      +kb = N.lt_trans(k,i,n,hk,hi)
      +e0 = address(i,len,hi)
      +e1 = address(k,len,kb)
      +hs = F.slot_bound(d,len,observed,cover,G.move_lt(U32.to_nat(observed),k,n,e1,kb))
      +neq : {Nat.is_eq(U32.to_nat(at),U32.to_nat(observed)) == False{} : Bool} =
        (%Equal.sym(Nat,U32.to_nat(at),i,e0) : {Nat.is_eq(_,U32.to_nat(observed)) == False{} : Bool}
         %Equal.sym(Nat,U32.to_nat(observed),k,e1) : {Nat.is_eq(i,_) == False{} : Bool}
         %B.eq_comm(k,i) : {_ == False{} : Bool}
         Trace.ne_of_lt(k,i,hk))
      Equal.trans(F32,C.peek(writes(t,out1,1n+i),observed),C.peek(out1,observed),C.peek(out,observed),
        writes_before(t,out1,1n+i,k,len,d,B.capacity(d,out,at,x,cap),cover,
          Trace.move_le(end(1n+i,t),Nat.add(i,1n+p),n,step_sum(i,p),h),N.lt_trans(k,i,1n+i,hk,N.lt_succ_self(i))),
        B.peek_frame(out,at,observed,x,neq,N.lt_of_lt_of_le(U32.to_nat(B.slot(observed)),Nat.pow(2n,d),B.size(out),hs,cap)))

def point(+xs: List<&2,F32>,+out: List<&2,A.Cell>,+i: Nat,j: Nat,+len: U32,+d: Nat,
  +cap: P.le(Nat.pow(2n,d),B.size(out)),+cover: F.covers(len,d),
  +h: P.le(end(i,xs),U32.to_nat(len)),hj: P.lt(j,View.length(xs))) ->
  {C.peek(writes(xs,out,i),U32.from_nat(Nat.add(i,j))) == View.nth(xs,j) : F32}:
  match xs:
    case Nil{}: Empty.absurd({C.peek(out,U32.from_nat(Nat.add(i,j))) == View.nth(Nil{},j) : F32},P.lt_zero(j,hj))
    case Con{+x,+t}:
      match j:
        case 0n:
          +p = View.length(t)
          +n = U32.to_nat(len)
          +at = U32.from_nat(i)
          +out1 = B.update(out,at,x)
          +hi = Trace.strict_sum_left_bound(i,p,n,h)
          +e = address(i,len,hi)
          +hs = F.slot_bound(d,len,at,cover,G.move_lt(U32.to_nat(at),i,n,e,hi))
          %Equal.sym(Nat,Nat.add(i,0n),i,N.add_zero(i)) : {C.peek(writes(t,out1,1n+i),U32.from_nat(_)) == x : F32}
          Equal.trans(F32,C.peek(writes(t,out1,1n+i),at),C.peek(out1,at),x,
            writes_before(t,out1,1n+i,i,len,d,B.capacity(d,out,at,x,cap),cover,
              Trace.move_le(end(1n+i,t),Nat.add(i,1n+p),n,step_sum(i,p),h),N.lt_succ_self(i)),
            B.peek_hit(out,at,x,N.lt_of_lt_of_le(U32.to_nat(B.slot(at)),Nat.pow(2n,d),B.size(out),hs,cap)))
        case 1n++q:
          +p = View.length(t)
          +n = U32.to_nat(len)
          +at = U32.from_nat(i)
          +out1 = B.update(out,at,x)
          %step_sum(i,q) : {C.peek(writes(t,out1,1n+i),U32.from_nat(_)) == View.nth(t,q) : F32}
          point(t,out1,1n+i,q,len,d,B.capacity(d,out,at,x,cap),cover,
            Trace.move_le(end(1n+i,t),Nat.add(i,1n+p),n,step_sum(i,p),h),hj)
