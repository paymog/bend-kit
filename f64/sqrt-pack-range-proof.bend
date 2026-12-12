import Base
import ./sqrt-input-proof.bend as Input
import ./sqrt-midpoint-proof.bend as Mid
import ./mul-round-constants-proof.bend as Known
import ./round-forward-pack-route-proof.bend as Pack
import ./decimal-fast-floor-proof.bend as Strict
import ./decimal-cache-product-interval-proof.bend as Order
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exponent(+e: U32) -> Nat: U32.to_nat(U32.sub(e,4096))

type Normal<-base: Nat,-e: U32> is Data:
  Normal{ledger: {Nat.add(U32.to_nat(4096),exponent(e)) == U32.to_nat(e) : Nat},
    headroom: N.lt(1n+U32.to_nat(e),base),low: N.lt(1n,exponent(e)),high: N.lt(1n+exponent(e),U32.to_nat(2047))}

def headroom(+base: Nat,word: {L.pow2(32n) == base : Nat}) -> N.lt(U32.to_nat(5631),base):
  +w = U32.to_nat(8192)
  +p = L.pow2(13n)
  +rank = Equal.trans(Nat,w,U32.to_nat(U32.shln(1,13n)),p,Equal.cong(U32,Nat,U32.to_nat,8192,U32.shln(1,13n),{==}),Field.shln_one_nat(13n,{==}))
  +bit_lt : N.lt(U32.to_nat(5631),w) = (%L.u32_is_lt_nat(5631,8192) : {_ == True{} : Bool}; {==})
  +lo = Strict.lt_right_at(U32.to_nat(5631),w,p,rank,bit_lt)
  N.lt_trans(U32.to_nat(5631),p,base,lo,Strict.lt_right_at(p,L.pow2(32n),base,word,Field.pow2_lt(13n,32n,{==})))

def low_at(+b: Nat,+e: Nat,+offset: Nat,+bound: Nat,+encoding: {Nat.add(offset,b) == e : Nat},
    floor: N.le(Nat.add(offset,2n),bound),low: N.le(bound,e)) -> N.lt(1n,b):
  +a = Nat.add(2n,offset)
  +v = Nat.add(b,offset)
  +small = Order.le_left_at(a,Nat.add(offset,2n),bound,N.add_comm(2n,offset),floor)
  +end = Order.le_right_at(bound,e,v,Equal.sym(Nat,v,e,Equal.trans(Nat,v,Nat.add(offset,b),e,N.add_comm(b,offset),encoding)),low)
  N.lt_of_lt_of_le(1n,2n,b,{==},Input.remove_right(2n,b,offset,N.le_trans(a,bound,v,small,end)))

def high_at(+b: Nat,+e: Nat,+offset: Nat,+bound: Nat,+max: Nat,encoding: {Nat.add(offset,b) == e : Nat},
    ceiling: N.lt(bound,Nat.add(max,offset)),high: N.lt(e,bound)) -> N.lt(1n+b,max):
  +t = Nat.add(b,offset)
  +a = Nat.add(1n+b,offset)
  +u : Nat = 1n+e
  +v = Nat.add(max,offset)
  +eq = Equal.cong(Nat,Nat,z => 1n+z,t,e,Equal.trans(Nat,t,Nat.add(offset,b),e,N.add_comm(b,offset),encoding))
  N.lt_of_add_lt_add_right(1n+b,max,offset,Mid.lt_left(a,u,v,eq,N.lt_of_le_of_lt(u,bound,v,N.succ_le_of_lt(e,bound,high),ceiling)))

def exact(+base: Nat,+e: U32,+word: {L.pow2(32n) == base : Nat},+lo: N.le(U32.to_nat(4582),U32.to_nat(e)),+hi: N.lt(U32.to_nat(e),U32.to_nat(5631))) -> Normal<base,e>:
  +a = U32.to_nat(e)
  +b = exponent(e)
  +bias = U32.to_nat(4096)
  +cut = U32.to_nat(2047)
  +floor = U32.to_nat(4582)
  +ceiling = U32.to_nat(5631)
  +floor_le : N.le(bias,floor) = (%L.u32_is_le_nat(4096,4582) : {_ == True{} : Bool}; {==})
  +lower : N.le(U32.to_nat(4098),floor) = (%L.u32_is_le_nat(4098,4582) : {_ == True{} : Bool}; {==})
  +upper : N.lt(ceiling,U32.to_nat(6143)) = (%L.u32_is_lt_nat(5631,6143) : {_ == True{} : Bool}; {==})
  +lower_sum = Known.add_ranks(4096,2,4098,bias,2n,base,word,{==},{==},{==},{==},{==})
  +upper_sum = Known.add_known(2047,4096,6143,base,word,{==},{==},{==})
  +encoding = Pack.encoding(e,4096,N.le_trans(bias,floor,a,floor_le,lo))
  Normal{encoding,N.lt_of_le_of_lt(1n+a,ceiling,base,N.succ_le_of_lt(a,ceiling,hi),headroom(base,word)),
    low_at(b,a,bias,floor,encoding,Order.le_left_at(Nat.add(bias,2n),U32.to_nat(4098),floor,lower_sum,lower),lo),
    high_at(b,a,bias,ceiling,cut,encoding,Strict.lt_right_at(ceiling,U32.to_nat(6143),Nat.add(cut,bias),Equal.sym(Nat,Nat.add(cut,bias),U32.to_nat(6143),upper_sum),upper),hi)}
