import Base
import ./bigint.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Limbs() -> Data: List<&2,U32>

def value(+radix: Nat,xs: Limbs) -> Nat:
  match xs:
    case Nil{}: 0n
    case h <> t: Nat.add(U32.to_nat(h),Nat.mul(radix,value(radix,t)))

def digits(+base: U32,xs: Limbs) -> Data:
  match xs:
    case Nil{}: Unit
    case +h <> t: +Sigma<N.lt(U32.to_nat(h),U32.to_nat(base)),_ => digits(base,t)>

def top.ok(xs: Limbs) -> Data:
  match xs:
    case Nil{}: Unit
    case h <> Nil{}: N.lt(0n,U32.to_nat(h))
    case h <> x <> t: top.ok(x <> t)

def Canon(+base: U32,xs: Limbs) -> Data:
  +Sigma<digits(base,xs),_ => top.ok(xs)>

def zero.eq(+x: U32,e: {U32.is_zero(x) == True{} : Bool}) -> {U32.to_nat(x) == 0n : Nat}:
  N.eq_of_is_eq(U32.to_nat(x),0n,(%L.u32_is_eq_nat(x,0) : {_ == True{} : Bool}; e))

def lone(z: Bool,+radix: Nat,+x: U32,e: {U32.is_zero(x) == z : Bool}) -> {value(radix,B.Mag.lone(z,x)) == U32.to_nat(x) : Nat}:
  match z:
    case True{}: Equal.sym(Nat,U32.to_nat(x),0n,zero.eq(x,e))
    case False{}:
      %Equal.sym(Nat,Nat.mul(radix,0n),0n,N.mul_zero(radix)) : {Nat.add(U32.to_nat(x),_) == U32.to_nat(x) : Nat}
      N.add_zero(U32.to_nat(x))

def cons(+radix: Nat,+x: U32,+r: Limbs) -> {value(radix,B.Mag.cons(x,r)) == Nat.add(U32.to_nat(x),Nat.mul(radix,value(radix,r))) : Nat}:
  match r:
    case Nil{}:
      %Equal.sym(Nat,Nat.mul(radix,0n),0n,N.mul_zero(radix)) : {value(radix,B.Mag.lone(U32.is_zero(x),x)) == Nat.add(U32.to_nat(x),_) : Nat}
      %Equal.sym(Nat,Nat.add(U32.to_nat(x),0n),U32.to_nat(x),N.add_zero(U32.to_nat(x))) : {value(radix,B.Mag.lone(U32.is_zero(x),x)) == _ : Nat}
      lone(U32.is_zero(x),radix,x,{==})
    case h <> t: {==}

def norm(+radix: Nat,+xs: Limbs) -> {value(radix,B.Mag.norm(xs)) == value(radix,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      +r = B.Mag.norm(t)
      Equal.trans(Nat,value(radix,B.Mag.cons(h,r)),Nat.add(U32.to_nat(h),Nat.mul(radix,value(radix,r))),value(radix,h <> t),cons(radix,h,r),
        Equal.cong(Nat,Nat,v => Nat.add(U32.to_nat(h),Nat.mul(radix,v)),value(radix,r),value(radix,t),norm(radix,t)))

def positive.mul(base: Nat,+n: Nat,hb: N.lt(0n,base),hn: N.lt(0n,n)) -> N.lt(0n,Nat.mul(base,n)):
  match base:
    case 0n: Empty.absurd(N.lt(0n,Nat.mul(0n,n)),N.lt_zero(0n)(hb))
    case 1n+ +p:
      N.lt_of_lt_of_le(0n,n,Nat.add(n,Nat.mul(p,n)),hn,N.le_add_right(n,Nat.mul(p,n)))

def positive(+base: Nat,+t: Limbs,+h: U32,+hb: N.lt(0n,base),ht: top.ok(h <> t)) -> N.lt(0n,value(base,h <> t)):
  match t:
    case Nil{}:
      N.lt_of_lt_of_le(0n,U32.to_nat(h),value(base,h <> Nil{}),ht,N.le_add_right(U32.to_nat(h),Nat.mul(base,0n)))
    case +x <> +r:
      +tail = value(base,x <> r)
      +suffix = Nat.mul(base,tail)
      N.lt_of_lt_of_le(0n,suffix,value(base,h <> x <> r),positive.mul(base,tail,hb,positive(base,r,x,hb,ht)),N.le_add_left(suffix,U32.to_nat(h)))

def magnitude(+base: Nat,x: B.BigInt) -> Nat:
  B.BigInt{s,m} = x
  value(base,m)

def canonical_in(+base: U32,x: B.BigInt) -> Data:
  B.BigInt{s,m} = x
  Canon(base,m)

def Canonical(x: B.BigInt) -> Data: canonical_in(10000,x)

def nonzero(n: Nat,h: N.lt(0n,n)) -> {Nat.is_eq(n,0n) == False{} : Bool}:
  match n:
    case 0n: Empty.absurd({True{} == False{} : Bool},N.lt_zero(0n)(h))
    case 1n+p: {==}

def numeric.zero(+base: Nat,x: B.BigInt,hb: N.lt(0n,base),good: Canonical(x)) ->
  {B.BigInt.is_zero(x) == Nat.is_eq(magnitude(base,x),0n) : Bool}:
  match x:
    case B.BigInt{s,Nil{}}: {==}
    case B.BigInt{s,Con{+h,+t}}:
      (d,top) = good
      +n = value(base,h <> t)
      Equal.sym(Bool,Nat.is_eq(n,0n),False{},nonzero(n,positive(base,t,h,hb,top)))
