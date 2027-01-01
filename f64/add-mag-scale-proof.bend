import Base
import ./f64.bend as F
import ./add-limb-sub-proof.bend as Word
import ./add-mag-word-proof.bend as Mag
import ./decimal-nearest-proof.bend as W
import ./decimal-reader-left-proof.bend as Pow
import ./decimal-retained-proof.bend as Scale
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scaled(+m: Nat,+e: Nat) -> Nat: Nat.mul(m,L.pow2(e))

def twice_scale(+m: Nat,+e: Nat) -> {Nat.mul(Nat.mul(m,2n),L.pow2(e)) == scaled(m,1n+e) : Nat}:
  +p = L.pow2(e)
  +p1 = L.pow2(1n+e)
  Equal.trans(Nat,Nat.mul(Nat.mul(m,2n),p),Nat.mul(m,Nat.mul(2n,p)),scaled(m,1n+e),N.mul_assoc(m,2n,p),
    Equal.cong(Nat,Nat,x => Nat.mul(m,x),Nat.mul(2n,p),p1,Equal.sym(Nat,p1,Nat.mul(2n,p),Field.pow2_add(1n,e))))

def unequal(+p: Nat,+q: Nat,+a: Nat,+b: Nat,+hidden: Nat,
    low: N.lt(a,b),bounded: N.lt(p,Nat.mul(hidden,2n)),normal: N.le(hidden,q)) -> N.lt(scaled(p,a),scaled(q,b)):
  +pa = L.pow2(a)
  +pq = Nat.mul(q,2n)
  +big = Nat.mul(pq,pa)
  +next = scaled(q,1n+a)
  +pfit = N.lt_of_lt_of_le(p,Nat.mul(hidden,2n),pq,bounded,N.mul_le_mul_right(hidden,q,2n,normal))
  +first = Scale.scale_strict(p,pq,pa,Field.pow2_pos(a),pfit)
  +e = N.succ_le_of_lt(a,b,low)
  +more = Pow.power_le(Nat.is_lt(1n+a,b),1n+a,b,{==},e)
  +second : N.le(big,scaled(q,b)) = (%Equal.sym(Nat,big,next,twice_scale(q,a)) : N.le(_,scaled(q,b));
    N.mul_le_mul_left(L.pow2(1n+a),L.pow2(b),q,more))
  N.lt_of_lt_of_le(scaled(p,a),big,scaled(q,b),first,second)

def same_scale(less: Bool,+p: Nat,+q: Nat,+a: Nat,proof: Mag.Ordered(less,p,q)) -> Mag.Ordered(less,scaled(p,a),scaled(q,a)):
  match less:
    case True{}: Scale.scale_strict(p,q,L.pow2(a),Field.pow2_pos(a),proof)
    case False{}: N.mul_le_mul_right(q,p,L.pow2(a),proof)

def equal(less: Bool,+p: Nat,+q: Nat,+a: Nat,+b: Nat,eq: {a == b : Nat},proof: Mag.Ordered(less,p,q)) ->
    Mag.Ordered(less,scaled(p,a),scaled(q,b)):
  %eq : Mag.Ordered(less,scaled(p,a),scaled(q,_))
  same_scale(less,p,q,a,proof)

def same_exponent(eq: Bool,+base: Nat,+ea: U32,+eb: U32,+ma: F.W2,+mb: F.W2,+hidden: Nat,
    word: {L.pow2(32n) == base : Nat},flag: {U32.is_eq(ea,eb) == eq : Bool},ge: {U32.is_lt(ea,eb) == False{} : Bool},
    bound: N.lt(W.rank(base,mb),Nat.mul(hidden,2n)),normal: N.lt(U32.to_nat(eb),U32.to_nat(ea)) -> N.le(hidden,W.rank(base,ma))) ->
    Mag.Ordered(F.mag.same(eq,ma,mb),scaled(W.rank(base,ma),U32.to_nat(ea)),scaled(W.rank(base,mb),U32.to_nat(eb))):
  match eq ma mb:
    case True{} F.W2{+ah,+al} F.W2{+bh,+bl}:
      equal(F.mag.hi(U32.is_lt(ah,bh),U32.is_eq(ah,bh),al,bl),W.rank(base,F.W2{ah,al}),W.rank(base,F.W2{bh,bl}),U32.to_nat(ea),U32.to_nat(eb),
        Mag.eq_at(ea,eb,flag),Mag.high_lt(U32.is_lt(ah,bh),base,ah,al,bh,bl,word,{==}))
    case False{} F.W2{+ah,+al} F.W2{+bh,+bl}:
      +a = U32.to_nat(ea)
      +b = U32.to_nat(eb)
      +x = W.rank(base,F.W2{ah,al})
      +y = W.rank(base,F.W2{bh,bl})
      +lt = Mag.word_reverse(ea,eb,ge,flag)
      N.le_of_lt(scaled(y,b),scaled(x,a),unequal(y,x,b,a,hidden,lt,bound,normal(lt)))

def exponent(less: Bool,+base: Nat,+ea: U32,+eb: U32,+ma: F.W2,+mb: F.W2,+hidden: Nat,
    word: {L.pow2(32n) == base : Nat},flag: {U32.is_lt(ea,eb) == less : Bool},
    ax: N.lt(W.rank(base,ma),Nat.mul(hidden,2n)),bx: N.lt(W.rank(base,mb),Nat.mul(hidden,2n)),
    an: N.lt(U32.to_nat(eb),U32.to_nat(ea)) -> N.le(hidden,W.rank(base,ma)),bn: N.lt(U32.to_nat(ea),U32.to_nat(eb)) -> N.le(hidden,W.rank(base,mb))) ->
    Mag.Ordered(F.mag.exp(less,U32.is_eq(ea,eb),ma,mb),scaled(W.rank(base,ma),U32.to_nat(ea)),scaled(W.rank(base,mb),U32.to_nat(eb))):
  match less:
    case True{}:
      +lt = Word.lt(ea,eb,flag)
      unequal(W.rank(base,ma),W.rank(base,mb),U32.to_nat(ea),U32.to_nat(eb),hidden,lt,ax,bn(lt))
    case False{}:
      same_exponent(U32.is_eq(ea,eb),base,ea,eb,ma,mb,hidden,word,{==},flag,bx,an)

def exact(+base: Nat,+ea: U32,+eb: U32,+ma: F.W2,+mb: F.W2,+hidden: Nat,
    word: {L.pow2(32n) == base : Nat},ax: N.lt(W.rank(base,ma),Nat.mul(hidden,2n)),bx: N.lt(W.rank(base,mb),Nat.mul(hidden,2n)),
    an: N.lt(U32.to_nat(eb),U32.to_nat(ea)) -> N.le(hidden,W.rank(base,ma)),bn: N.lt(U32.to_nat(ea),U32.to_nat(eb)) -> N.le(hidden,W.rank(base,mb))) ->
    Mag.Ordered(F.mag.lt(ea,ma,eb,mb),scaled(W.rank(base,ma),U32.to_nat(ea)),scaled(W.rank(base,mb),U32.to_nat(eb))):
  exponent(U32.is_lt(ea,eb),base,ea,eb,ma,mb,hidden,word,{==},ax,bx,an,bn)
