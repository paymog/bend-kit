import Base
import ./f64.bend as F
import ./sqrt-exponent-bits-proof.bend as Bits
import ./sqrt-radicand-proof.bend as Rad
import ./sqrt-midpoint-proof.bend as Mid
import ./mul-round-constants-proof.bend as Known
import ./mul-exponent-proof.bend as MulExp
import ./decimal-limb-proof.bend as Big
import ./decimal-cache-product-interval-proof.bend as Order
import ./decimal-fast-floor-proof.bend as Strict
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def small_bit(b: Bool) -> N.lt(L.scale(b,1n),2n):
  match b:
    case False{}: {==}
    case True{}: {==}

def low_at(small: Bool,+lo: Nat,+q: Nat,+r: Nat,cmp: {Nat.is_lt(q,lo) == small : Bool},
    floor: N.le(Nat.double(lo),Nat.add(Nat.double(q),r)),bit: N.lt(r,2n)) -> N.le(lo,q):
  match small:
    case False{}: N.le_of_not_lt(q,lo,cmp)
    case True{}:
      +d = Nat.double(q)
      +s = Nat.add(d,r)
      +b = Nat.double(lo)
      +v = Nat.double(1n+q)
      +next = Strict.lt_right_at(s,Nat.add(d,2n),v,N.add_comm(d,2n),N.add_lt_add_left(r,2n,d,bit))
      +upper = N.double_le_double(1n+q,lo,N.succ_le_of_lt(q,lo,cmp))
      Empty.absurd(N.le(lo,q),N.lt_irrefl(s)(N.lt_of_lt_of_le(s,v,s,next,N.le_trans(v,b,s,upper,floor))))

def high_at(small: Bool,+hi: Nat,+q: Nat,+r: Nat,cmp: {Nat.is_lt(q,hi) == small : Bool},
    ceiling: N.lt(Nat.add(Nat.double(q),r),Nat.double(hi))) -> N.lt(q,hi):
  match small:
    case True{}: cmp
    case False{}:
      +d = Nat.double(q)
      +s = Nat.add(d,r)
      +b = Nat.double(hi)
      +how = N.double_le_double(hi,q,N.le_of_not_lt(q,hi,cmp))
      Empty.absurd(N.lt(q,hi),N.lt_irrefl(s)(N.lt_of_lt_of_le(s,b,s,ceiling,N.le_trans(b,d,s,how,N.le_add_right(d,r)))))

# Both ends of the exponent interval stay symbolic while converting the quotient and remainder.
def limits(+lo: Nat,+hi: Nat,+q: Nat,+r: Nat,+sum: Nat,+eq: {Nat.add(Nat.double(q),r) == sum : Nat},
    floor: N.le(Nat.double(lo),sum),ceiling: N.lt(sum,Nat.double(hi)),bit: N.lt(r,2n)) -> N.le(lo,q) & N.lt(q,hi):
  +n = Nat.add(Nat.double(q),r)
  (low_at(Nat.is_lt(q,lo),lo,q,r,{==},Order.le_right_at(Nat.double(lo),sum,n,Equal.sym(Nat,n,sum,eq),floor),bit),
    high_at(Nat.is_lt(q,hi),hi,q,r,{==},Mid.lt_left(n,sum,Nat.double(hi),eq,ceiling)))

def rank(+base: Nat,+e: U32,+word: {L.pow2(32n) == base : Nat},hi: N.le(U32.to_nat(e),U32.to_nat(6142))) ->
    {Nat.add(U32.to_nat(e),U32.to_nat(5119)) == U32.to_nat(Bits.biased(e)) : Nat}:
  +m = U32.to_nat(5119)
  +s = Nat.add(U32.to_nat(e),m)
  +b = U32.to_nat(6142)
  +bound = MulExp.sum_upper(U32.to_nat(e),m,hi,MulExp.literal_le(5119,6142,{==}))
  +fit = N.lt_of_le_of_lt(s,Nat.add(b,b),base,bound,MulExp.pow_room(base,word))
  +u = U32.add(e,5119)
  +cast = L.u32_add_nat(e,5119,Big.below_word(s,base,word,fit))
  Equal.trans(Nat,s,U32.to_nat(u),U32.to_nat(Bits.biased(e)),Equal.sym(Nat,U32.to_nat(u),s,cast),
    Equal.cong(U32,Nat,U32.to_nat,u,Bits.biased(e),{==}))

def endpoints(+base: Nat,+e: U32,+word: {L.pow2(32n) == base : Nat},low: N.le(U32.to_nat(4045),U32.to_nat(e)),hi: N.le(U32.to_nat(e),U32.to_nat(6142))) ->
    N.le(Nat.double(U32.to_nat(4582)),Nat.add(U32.to_nat(e),U32.to_nat(5119))) &
    N.lt(Nat.add(U32.to_nat(e),U32.to_nat(5119)),Nat.double(U32.to_nat(5631))):
  +a = U32.to_nat(4045)
  +b = U32.to_nat(6142)
  +m = U32.to_nat(5119)
  +s = Nat.add(U32.to_nat(e),m)
  +lo = U32.to_nat(4582)
  +up = U32.to_nat(5631)
  +x = U32.to_nat(9164)
  +y = U32.to_nat(11261)
  +z = U32.to_nat(11262)
  +lo_rank = Equal.trans(Nat,Nat.double(lo),Nat.add(lo,lo),x,N.double_eq_add(lo),Known.add_known(4582,4582,9164,base,word,{==},{==},{==}))
  +up_rank = Equal.trans(Nat,Nat.double(up),Nat.add(up,up),z,N.double_eq_add(up),Known.add_known(5631,5631,11262,base,word,{==},{==},{==}))
  +floor = Equal.trans(Nat,Nat.double(lo),x,Nat.add(a,m),lo_rank,
    Equal.sym(Nat,Nat.add(a,m),x,Known.add_known(4045,5119,9164,base,word,{==},{==},{==})))
  +lt : N.lt(y,z) = (%L.u32_is_lt_nat(11261,11262) : {_ == True{} : Bool}; {==})
  +s_fit = N.le_trans(s,Nat.add(b,m),y,N.add_le_add_right(U32.to_nat(e),b,m,hi),Order.le_right_at(Nat.add(b,m),Nat.add(b,m),y,
    Known.add_known(6142,5119,11261,base,word,{==},{==},{==}),N.le_refl(Nat.add(b,m))))
  (Order.le_left_at(Nat.double(lo),Nat.add(a,m),s,floor,N.add_le_add_right(a,U32.to_nat(e),m,low)),
    Strict.lt_right_at(s,z,Nat.double(up),Equal.sym(Nat,Nat.double(up),z,up_rank),N.lt_of_le_of_lt(s,y,z,s_fit,lt)))

type Exponent<-e: U32,-bit: Bool> is Data:
  Exponent{half: {Nat.add(Nat.double(U32.to_nat(Rad.exponent(e))),L.scale(bit,1n)) == Nat.add(U32.to_nat(e),U32.to_nat(5119)) : Nat},
    lo: N.le(U32.to_nat(4582),U32.to_nat(Rad.exponent(e))),hi: N.lt(U32.to_nat(Rad.exponent(e)),U32.to_nat(5631))}

def finish(+e: U32,+bit: Bool,+join: {Nat.add(Nat.double(U32.to_nat(Rad.exponent(e))),L.scale(bit,1n)) == Nat.add(U32.to_nat(e),U32.to_nat(5119)) : Nat},
    bounds: N.le(U32.to_nat(4582),U32.to_nat(Rad.exponent(e))) & N.lt(U32.to_nat(Rad.exponent(e)),U32.to_nat(5631))) -> Exponent<e,bit>:
  (lo,hi) = bounds
  Exponent{join,lo,hi}

def with_limits(+e: U32,+bit: Bool,+join: {Nat.add(Nat.double(U32.to_nat(Rad.exponent(e))),L.scale(bit,1n)) == Nat.add(U32.to_nat(e),U32.to_nat(5119)) : Nat},
    ends: N.le(Nat.double(U32.to_nat(4582)),Nat.add(U32.to_nat(e),U32.to_nat(5119))) &
     N.lt(Nat.add(U32.to_nat(e),U32.to_nat(5119)),Nat.double(U32.to_nat(5631)))) -> Exponent<e,bit>:
  (floor,ceil) = ends
  finish(e,bit,join,limits(U32.to_nat(4582),U32.to_nat(5631),U32.to_nat(Rad.exponent(e)),L.scale(bit,1n),Nat.add(U32.to_nat(e),U32.to_nat(5119)),join,floor,ceil,small_bit(bit)))

def exact(+base: Nat,+e: U32,+bit: Bool,+word: {L.pow2(32n) == base : Nat},flag: {Bits.parity(e) == F.u01(bit) : U32},
    low: N.le(U32.to_nat(4045),U32.to_nat(e)),+high: N.le(U32.to_nat(e),U32.to_nat(6142))) -> Exponent<e,bit>:
  +q = U32.to_nat(Rad.exponent(e))
  +r = L.scale(bit,1n)
  +sum = Nat.add(U32.to_nat(e),U32.to_nat(5119))
  +out = U32.to_nat(Bits.biased(e))
  +join : {Nat.add(Nat.double(q),r) == sum : Nat} = Equal.trans(Nat,Nat.add(Nat.double(q),r),out,sum,Bits.half(e,bit,flag),Equal.sym(Nat,sum,out,rank(base,e,word,high)))
  with_limits(e,bit,join,endpoints(base,e,word,low,high))
