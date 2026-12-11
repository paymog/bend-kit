import Base
import ./shrink.bend as S
import ../bits/field-proof.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def Below(~A: Type,~rank: A -> Nat,+bound: Nat,xs: List<&1,A>) -> Data:
  match xs:
    case Nil{}: Unit
    case x <> t: +Sigma<N.lt(rank(x),bound), _ => Below(~A,~rank,bound,t)>

def nat.rank(x: Nat) -> Nat: x

def positive(n: Nat,e: {Nat.is_eq(n,0n) == False{} : Bool}) -> N.lt(0n,n):
  match n:
    case 0n: Empty.absurd(N.lt(0n,0n),B.true_ne_false(e))
    case 1n+p: {==}

def sub.lt(+n: Nat,+d: Nat,fit: N.le(d,n),pos: N.lt(0n,d)) -> N.lt(Nat.sub(n,d),n):
  +a = Nat.sub(n,d)
  %N.sub_add_cancel(n,d,fit) : N.lt(a,_)
  %N.add_zero(a) : N.lt(_,Nat.add(a,d))
  N.add_lt_add_left(0n,d,a,pos)

def nat.go(f: Nat,stop: Bool,+n: Nat,+d: Nat,+fit: N.le(d,n),eq: {Nat.is_eq(d,0n) == stop : Bool}) ->
  Below(~Nat,~nat.rank,n,S.nat.go(f,stop,n,d)):
  match f stop:
    case 0n _: Unit{}
    case 1n+p True{}: Unit{}
    case 1n+p False{}:
      +h = Nat.div(d,2n)
      (sub.lt(n,d,fit,positive(d,eq)),nat.go(p,Nat.is_eq(h,0n),n,h,N.le_trans(h,d,n,N.div_le_self(d,2n),fit),{==}))

def nat(+n: Nat) -> Below(~Nat,~nat.rank,n,S.nat(n)):
  nat.go(n,Nat.is_eq(n,0n),n,n,N.le_refl(n),{==})

def word.positive(+d: U32,e: {U32.is_eq(d,0) == False{} : Bool}) -> N.lt(0n,U32.to_nat(d)):
  positive(U32.to_nat(d),(%L.u32_is_eq_nat(d,0) : {_ == False{} : Bool}; e))

def word.half(+d: U32) -> N.le(U32.to_nat(U32.shrn(d,1n)),U32.to_nat(d)):
  %Equal.sym(Nat,U32.to_nat(U32.shrn(d,1n)),Nat.div(U32.to_nat(d),2n),Bits.shrn_nat(d,1n)) : N.le(_,U32.to_nat(d))
  N.div_le_self(U32.to_nat(d),2n)

def word.sub(+n: U32,+d: U32,+fit: N.le(U32.to_nat(d),U32.to_nat(n)),pos: N.lt(0n,U32.to_nat(d))) -> N.lt(U32.to_nat(U32.sub(n,d)),U32.to_nat(n)):
  %Equal.sym(Nat,U32.to_nat(U32.sub(n,d)),Nat.sub(U32.to_nat(n),U32.to_nat(d)),L.u32_sub_nat(n,d,fit)) : N.lt(_,U32.to_nat(n))
  sub.lt(U32.to_nat(n),U32.to_nat(d),fit,pos)

def word.go(f: Nat,stop: Bool,+n: U32,+d: U32,+fit: N.le(U32.to_nat(d),U32.to_nat(n)),eq: {U32.is_eq(d,0) == stop : Bool}) ->
  Below(~U32,~U32.to_nat,U32.to_nat(n),S.u32.go(f,stop,n,d)):
  match f stop:
    case 0n _: Unit{}
    case 1n+p True{}: Unit{}
    case 1n+p False{}:
      +h = U32.shrn(d,1n)
      (word.sub(n,d,fit,word.positive(d,eq)),
       word.go(p,U32.is_eq(h,0),n,h,N.le_trans(U32.to_nat(h),U32.to_nat(d),U32.to_nat(n),word.half(d),fit),{==}))

def word(+n: U32) -> Below(~U32,~U32.to_nat,U32.to_nat(n),S.u32(n)):
  word.go(33n,U32.is_eq(n,0),n,n,N.le_refl(U32.to_nat(n)),{==})
