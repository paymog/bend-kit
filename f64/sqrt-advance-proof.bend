import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./round-increment-proof.bend as Inc
import ./restoring-word-proof.bend as WordProof
import ./sqrt-advance-word-proof.bend as Digits
import ./sqrt-restoring-math-proof.bend as Math
import ./sqrt-restoring-trial-proof.bend as Trial
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def inc_limb(+hi: U32,+t: Word(31n)) ->
    {F.W2.inc(F.W2{hi,U32{WCon{False{},t}}}) == F.W2{hi,U32{WCon{True{},t}}} : F.W2}:
  +lo : U32 = U32{WCon{False{},t}}
  +one : U32 = U32{WCon{True{},t}}
  %Equal.sym(U32,U32.add(lo,1),one,Inc.add_one(lo)) : {F.W2.inc.of(hi,_) == F.W2{hi,one} : F.W2}
  %Equal.sym(Bool,U32.is_zero(one),Nat.is_eq(U32.to_nat(one),0n),L.u32_is_eq_nat(one,0)) :
    {F.W2.inc.carry(_,hi,one) == F.W2{hi,one} : F.W2}
  {==}

def inc_shift(w: F.W2) -> {F.W2.inc(F.W2.shl1(w,0)) == F.W2.shl1(w,1) : F.W2}:
  match w:
    case F.W2{+hi,U32{WCon{+bit,+tail}}}:
      +lo : Word(32n) = WCon{bit,tail}
      +x : U32 = U32{lo}
      +a = U32.or(U32.shln(hi,1n),U32.shrn(x,31n))
      +z : U32 = U32{Word.shl.put(32n,False{},lo)}
      +o : U32 = U32{Word.shl.put(32n,True{},lo)}
      +b = U32.or(U32.shln(x,1n),0)
      +c = U32.or(U32.shln(x,1n),1)
      Equal.trans(F.W2,F.W2.inc(F.W2{a,b}),F.W2.inc(F.W2{a,z}),F.W2{a,c},
        Equal.cong(U32,F.W2,k => F.W2.inc(F.W2{a,k}),b,z,Q.inserted(False{},lo)),
        Equal.trans(F.W2,F.W2.inc(F.W2{a,z}),F.W2{a,o},F.W2{a,c},inc_limb(a,Word.shl.put(31n,bit,tail)),
          Equal.cong(U32,F.W2,k => F.W2{a,k},o,c,Equal.sym(U32,c,o,Q.inserted(True{},lo)))))

def high_fit(+k: Nat,w: Word(Nat.add(k,2n))) -> N.lt(Field.high(Nat.add(k,2n),k,w),L.pow2(2n)):
  match k:
    case 0n: L.word_to_nat_lt(2n,w)
    case 1n+p:
      match w:
        case WCon{b,t}: high_fit(p,t)

def digit_fit(a: U32) -> N.lt(U32.to_nat(U32.shrn(a,30n)),4n):
  match a:
    case U32{+w}:
      %Equal.sym(Nat,U32.to_nat(U32.shrn(U32{w},30n)),Field.high(32n,30n,w),Field.shrn_high(30n,U32{w})) : N.lt(_,4n)
      high_fit(30n,w)

def digit(w: F.W4) -> Nat:
  match w:
    case F.W4{a,b,c,d}: U32.to_nat(U32.shrn(a,30n))

def exact(+base: Nat,+half: Nat,w: F.W4,+rem: F.W2,+root: F.W2,+prefix: Nat,
    +word: {L.pow2(32n) == base : Nat},+halfword: {L.pow2(31n) == half : Nat},
    rf: N.lt(W.rank(base,rem),Nat.mul(half,base)),rr: N.lt(W.rank(base,F.W2.shl1(rem,0)),Nat.mul(half,base)),
    +qf: N.lt(W.rank(base,root),Nat.mul(half,base)),qr: N.lt(W.rank(base,F.W2.shl1(root,0)),Nat.mul(half,base)),
    state: Trial.State(base,prefix,F.SqrtStep{rem,root})) ->
    Trial.State(base,Math.append(prefix,digit(w)),F.sqrt.advance(w,rem,root)):
  match w:
    case F.W4{+a,b,c,d}:
      +r = W.rank(base,rem)
      +q = W.rank(base,root)
      +shift = F.W2.shl1(root,0)
      +trial = F.W2.shl1(shift,1)
      +digit = U32.to_nat(U32.shrn(a,30n))
      +rem2 = F.W2.shl1(F.W2.shl1(rem,0),U32.shrn(a,30n))
      +shift_rank = WordProof.shift(root,False{},base,half,word,halfword,qf)
      +chosen = WordProof.shift(root,True{},base,half,word,halfword,qf)
      +inc = Equal.trans(Nat,W.rank(base,F.W2.inc(shift)),W.rank(base,F.W2.shl1(root,1)),1n+W.rank(base,shift),
        Equal.cong(F.W2,Nat,w => W.rank(base,w),F.W2.inc(shift),F.W2.shl1(root,1),inc_shift(root)),
        Equal.trans(Nat,W.rank(base,F.W2.shl1(root,1)),1n+Nat.double(q),1n+W.rank(base,shift),chosen,
          Equal.cong(Nat,Nat,n => 1n+n,Nat.double(q),W.rank(base,shift),Equal.sym(Nat,W.rank(base,shift),Nat.double(q),shift_rank))))
      Trial.exact(base,prefix,q,r,digit,rem2,shift,trial,word,inc,shift_rank,Digits.pair(base,half,rem,a,word,halfword,rf,rr),
        Digits.twice(base,half,root,True{},word,halfword,qf,qr),state,digit_fit(a))
