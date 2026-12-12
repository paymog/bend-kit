import Base
import ./f64.bend as F
import ./add-mag-word-proof.bend as Mag
import ./add-limb-sub-proof.bend as Word
import ./add-native-align-proof.bend as A
import ./decimal-nearest-proof.bend as W2
import ./decimal-quotient-word-proof.bend as W4
import ./add-dyadic-proof.bend as D
import ./decimal-printer-fields-proof.bend as Fields
import ./mul-unpack-proof.bend as Parts
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def ShiftOrder(swap: Bool,+a: Nat,+b: Nat) -> Type:
  match swap:
    case False{}: N.le(b,a)
    case True{}: N.le(a,b)

def tied(swap: Bool,+a: Nat,+b: Nat,eq: {a == b : Nat}) -> ShiftOrder(swap,a,b):
  match swap:
    case True{}: %eq : N.le(a,_); N.le_refl(a)
    case False{}: %eq : N.le(_,a); N.le_refl(a)

def ties(yes: Bool,+ea: U32,+eb: U32,ma: F.W2,mb: F.W2,less: {U32.is_lt(ea,eb) == False{} : Bool},same: {U32.is_eq(ea,eb) == yes : Bool}) ->
    ShiftOrder(F.mag.same(yes,ma,mb),U32.to_nat(ea),U32.to_nat(eb)):
  match yes ma mb:
    case True{} F.W2{+a,+b} F.W2{+c,+d}:
      tied(F.mag.hi(U32.is_lt(a,c),U32.is_eq(a,c),b,d),U32.to_nat(ea),U32.to_nat(eb),Mag.eq_at(ea,eb,same))
    case False{} F.W2{a,b} F.W2{c,d}:
      N.le_of_lt(U32.to_nat(eb),U32.to_nat(ea),Mag.word_reverse(ea,eb,less,same))

def exponent(less: Bool,+ea: U32,+eb: U32,+ma: F.W2,+mb: F.W2,flag: {U32.is_lt(ea,eb) == less : Bool}) ->
    ShiftOrder(F.mag.exp(less,U32.is_eq(ea,eb),ma,mb),U32.to_nat(ea),U32.to_nat(eb)):
  match less:
    case True{}: N.le_of_lt(U32.to_nat(ea),U32.to_nat(eb),Word.lt(ea,eb,flag))
    case False{}: ties(U32.is_eq(ea,eb),ea,eb,ma,mb,flag,{==})

def exact(+ea: U32,+eb: U32,+ma: F.W2,+mb: F.W2) -> ShiftOrder(F.mag.lt(ea,ma,eb,mb),U32.to_nat(ea),U32.to_nat(eb)):
  exponent(U32.is_lt(ea,eb),ea,eb,ma,mb,{==})

def model_exponent(+h: U32,split: {U32.to_nat(Parts.exponent(h)) == Nat.add(U32.to_nat(Fields.biased(h)),U32.to_nat(4096)) : Nat}) ->
    {Nat.add(U32.to_nat(Parts.exponent(h)),64n) == Nat.add(U32.to_nat(Fields.biased(h)),4160n) : Nat}:
  +b = U32.to_nat(Fields.biased(h))
  Equal.trans(Nat,Nat.add(U32.to_nat(Parts.exponent(h)),64n),Nat.add(Nat.add(b,U32.to_nat(4096)),64n),Nat.add(b,4160n),
    Equal.cong(Nat,Nat,t => Nat.add(t,64n),U32.to_nat(Parts.exponent(h)),Nat.add(b,U32.to_nat(4096)),split),N.add_assoc(b,U32.to_nat(4096),64n))

def magnitude(+base: Nat,+h: U32,+l: U32,+e: Nat,
    block: {L.pow2(64n) == Nat.mul(base,base) : Nat},sum: {Nat.add(U32.to_nat(Parts.exponent(h)),64n) == e : Nat}) ->
    {Nat.mul(W4.rank(A.extend(Parts.mantissa(h,l)),base),L.pow2(U32.to_nat(Parts.exponent(h)))) == Nat.mul(W2.rank(base,Parts.mantissa(h,l)),L.pow2(e)) : Nat}:
  +m = Parts.mantissa(h,l)
  +a = W4.rank(A.extend(m),base)
  +n = W2.rank(base,m)
  +b = Nat.mul(base,base)
  +x = U32.to_nat(Parts.exponent(h))
  +p = L.pow2(x)
  +exp = Equal.trans(Nat,Nat.add(64n,x),Nat.add(x,64n),e,N.add_comm(64n,x),sum)
  +ab = Equal.trans(Nat,a,Nat.mul(n,b),Nat.mul(n,L.pow2(64n)),A.extended(base,m),
    Equal.cong(Nat,Nat,t => Nat.mul(n,t),b,L.pow2(64n),Equal.sym(Nat,L.pow2(64n),b,block)))
  Equal.trans(Nat,Nat.mul(a,p),Nat.mul(Nat.mul(n,L.pow2(64n)),p),Nat.mul(n,L.pow2(e)),
    Equal.cong(Nat,Nat,t => Nat.mul(t,p),a,Nat.mul(n,L.pow2(64n)),ab),D.exponent_fit(n,e,x,64n,exp))
