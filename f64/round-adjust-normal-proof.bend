import Base
import ./f64.bend as F
import ./round-normal-proof.bend as P
import ./round-wide-normal-proof.bend as W
import ./round-remainder-proof.bend as R
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def PackedCase(+s: U32, +e: U32, +a: U32, +b: U32, +m: Nat, +lo: Nat, +hi: Nat) -> Type:
  Or({F.norm.go(F.Norm{s,e,F.W4{a,b,0,0},False{}}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64} &
    N.le(lo,U32.to_nat(a)) & N.lt(U32.to_nat(a),hi),
    {F.norm.go(F.Norm{s,e,F.W4{a,b,0,0},False{}}) == F.F64.pack(s,U32.sub(U32.add(e,1),4096),1048576,0) : F.F64} &
    {R.value(m,U32.to_nat(a),U32.to_nat(b)) == Nat.mul(hi,m) : Nat})

def InRange(+a: U32, +b: U32, +m: Nat, +lo: Nat, +hi: Nat) -> Type:
  N.le(Nat.mul(lo,m),R.value(m,U32.to_nat(a),U32.to_nat(b))) & N.le(R.value(m,U32.to_nat(a),U32.to_nat(b)),Nat.mul(hi,m))

def dispatch(small: Bool, +s: U32, +e: U32, +a: U32, +b: U32, +m: Nat, +lo: Nat, +hi: Nat,
    test: {Nat.is_lt(R.value(m,U32.to_nat(a),U32.to_nat(b)),Nat.mul(hi,m)) == small : Bool},
    +hb: N.lt(U32.to_nat(b),m), pos: N.lt(0n,m), limit: {U32.to_nat(2097152) == hi : Nat},
    interval: InRange(a,b,m,lo,hi),
    pack: (N.le(lo,U32.to_nat(a)) -> N.lt(U32.to_nat(a),hi) ->
      {F.norm.go(F.Norm{s,e,F.W4{a,b,0,0},False{}}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}),
    fin: {U32.is_ge(U32.sub(U32.add(e,1),4096),2047) == False{} : Bool}) -> PackedCase(s,e,a,b,m,lo,hi):
  match small:
    case True{}:
      (lower,_) = interval
      +an = U32.to_nat(a)
      +bn = U32.to_nat(b)
      +l = W.lower_digits(Nat.is_lt(an,lo),an,bn,m,lo,lower,hb,{==})
      +u = W.upper_digits(Nat.is_lt(an,hi),an,bn,m,hi,test,{==})
      Inl{(pack(l,u),(l,u))}
    case False{}:
      (_,upper) = interval
      +v = R.value(m,U32.to_nat(a),U32.to_nat(b))
      +top = Nat.mul(hi,m)
      +eq = N.le_antisymm(v,top,upper,N.le_of_not_lt(v,top,test))
      +w = {F.W4{a,b,0,0} : F.W4}
      +edge = {F.W4{2097152,0,0,0} : F.W4}
      +p = F.F64.pack(s,U32.sub(U32.add(e,1),4096),1048576,0)
      +to_edge = Equal.cong(F.W4,F.F64,g => F.norm.go(F.Norm{s,e,g,False{}}),w,edge,W.carry_value(a,b,m,hi,pos,hb,limit,eq))
      Inr{(Equal.trans(F.F64,F.norm.go(F.Norm{s,e,w,False{}}),F.norm.go(F.Norm{s,e,edge,False{}}),p,to_edge,P.carry_align(s,e,fin)),eq)}
