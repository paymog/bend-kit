import Base
import ./bigint.bend as Big
import ./magnitude-proof.bend as M
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def mix(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(a,b),Nat.add(c,d)),Nat.add(a,Nat.add(b,Nat.add(c,d))),N.add_assoc(a,b,Nat.add(c,d))) : {_ == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}
  %N.add_assoc(b,c,d) : {Nat.add(a,_) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}
  %Equal.sym(Nat,Nat.add(b,c),Nat.add(c,b),N.add_comm(b,c)) : {Nat.add(a,Nat.add(_,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(c,b),d),Nat.add(c,Nat.add(b,d)),N.add_assoc(c,b,d)) : {Nat.add(a,_) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(a,c),Nat.add(b,d)),Nat.add(a,Nat.add(c,Nat.add(b,d))),N.add_assoc(a,c,Nat.add(b,d)))

def divmod(+v: Nat,b: Nat,pos: N.lt(0n,b)) -> {Nat.add(Nat.mul(Nat.div(v,b),b),Nat.mod(v,b)) == v : Nat}:
  match b:
    case 0n: Empty.absurd({Nat.add(Nat.mul(Nat.div(v,0n),0n),Nat.mod(v,0n)) == v : Nat},N.lt_zero(0n)(pos))
    case 1n+p: N.div_mod_eq(v,p)

def peel(+word: U32,+base: U32,+radix: Nat,eb: {U32.to_nat(base) == radix : Nat},+pos: N.lt(0n,U32.to_nat(base))) ->
  {Nat.add(U32.to_nat(U32.mod(word,base)),Nat.mul(radix,U32.to_nat(U32.div(word,base)))) == U32.to_nat(word) : Nat}:
  +v = U32.to_nat(word)
  +b = U32.to_nat(base)
  +q = Nat.div(v,b)
  +r = Nat.mod(v,b)
  %eb : {Nat.add(U32.to_nat(U32.mod(word,base)),Nat.mul(_,U32.to_nat(U32.div(word,base)))) == v : Nat}
  %Equal.sym(Nat,U32.to_nat(U32.mod(word,base)),r,L.u32_mod_nat(word,base,pos)) : {Nat.add(_,Nat.mul(b,U32.to_nat(U32.div(word,base)))) == v : Nat}
  %Equal.sym(Nat,U32.to_nat(U32.div(word,base)),q,L.u32_div_nat(word,base,pos)) : {Nat.add(r,Nat.mul(b,_)) == v : Nat}
  %Equal.sym(Nat,Nat.add(r,Nat.mul(b,q)),Nat.add(Nat.mul(b,q),r),N.add_comm(r,Nat.mul(b,q))) : {_ == v : Nat}
  %Equal.sym(Nat,Nat.mul(b,q),Nat.mul(q,b),N.mul_comm(b,q)) : {Nat.add(_,r) == v : Nat}
  divmod(v,b,pos)

def fold_step(+radix: Nat,+carry: Nat,+digit: Nat,+word: Nat,+tail: Nat,
  decomp: {Nat.add(digit,Nat.mul(radix,carry)) == word : Nat}) ->
  {Nat.add(digit,Nat.mul(radix,Nat.add(tail,carry))) == Nat.add(word,Nat.mul(radix,tail)) : Nat}:
  +t = Nat.mul(radix,tail)
  +c = Nat.mul(radix,carry)
  %Equal.sym(Nat,Nat.mul(radix,Nat.add(tail,carry)),Nat.add(t,c),N.mul_add(radix,tail,carry)) : {Nat.add(digit,_) == Nat.add(word,t) : Nat}
  %Equal.sym(Nat,Nat.add(t,c),Nat.add(c,t),N.add_comm(t,c)) : {Nat.add(digit,_) == Nat.add(word,t) : Nat}
  %N.add_assoc(digit,c,t) : {_ == Nat.add(word,t) : Nat}
  Equal.cong(Nat,Nat,x => Nat.add(x,t),Nat.add(digit,c),word,decomp)
