import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as W
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-alignment-proof.bend as Align
import ./decimal-nearest-proof.bend as Near
import ./round-remainder-proof.bend as Rem
import ./decimal-order-proof.bend as Canon
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Top<-w: F.W4> is Data:
  Top{b: U32,c: U32,d: U32,form: {w == F.W4{0,b,c,d} : F.W4},lower: N.le(2n,U32.to_nat(b)),upper: N.lt(U32.to_nat(b),8n)}

def prove_zero(z: Bool,+base: Nat,+a: Nat,+b: Nat,+limit: Nat,
    test: {Nat.is_eq(a,0n) == z : Bool},fit: N.le(limit,base),upper: N.lt(W.push(base,a,b),limit)) -> {a == 0n : Nat}:
  match z:
    case True{}: N.eq_of_is_eq(a,0n,test)
    case False{}:
      +min : N.le(base,Nat.mul(a,base)) =
        (%N.one_mul(base) : N.le(_,Nat.mul(a,base)); N.mul_le_mul_right(1n,a,base,N.succ_le_of_lt(0n,a,Canon.nonzero(a,test))))
      +r = W.push(base,a,b)
      +h = N.le_trans(limit,base,Nat.mul(a,base),fit,min)
      Empty.absurd({a == 0n : Nat},N.lt_irrefl(limit)(N.lt_of_le_of_lt(limit,r,limit,
        N.le_trans(limit,Nat.mul(a,base),r,h,N.le_add_right(Nat.mul(a,base),b)),upper)))

def top_of_upper(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,fit: N.le(8n,base),
    lo: N.le(2n,W.push(base,U32.to_nat(a),U32.to_nat(b))),+hi: N.lt(W.push(base,U32.to_nat(a),U32.to_nat(b)),8n)) -> Top<F.W4{a,b,c,d}>:
  +na = U32.to_nat(a)
  +nb = U32.to_nat(b)
  +z = prove_zero(Nat.is_eq(na,0n),base,na,nb,8n,{==},fit,hi)
  +head : {W.push(base,na,nb) == nb : Nat} =
    (%Equal.sym(Nat,na,0n,z) : {W.push(base,_,nb) == nb : Nat}; Whole.leading_zero(base,nb))
  Top{b,c,d,Equal.cong(U32,F.W4,x => F.W4{x,b,c,d},a,0,L.u32_to_nat_inj(a,0,z)),
    (%head : N.le(2n,_); lo),(%head : N.lt(_,8n); hi)}

def upper_window(+w: F.W4,+base: Nat,+head: Nat,+tail: Nat,+factor: Nat,
    +split: {W.rank(w,base) == Nat.add(Nat.mul(head,factor),tail) : Nat},+tail_fit: N.lt(tail,factor),
    low: N.le(Nat.mul(2n,factor),W.rank(w,base)),high: N.lt(W.rank(w,base),Nat.mul(8n,factor))) -> N.le(2n,head) & N.lt(head,8n):
  +r = Nat.add(Nat.mul(head,factor),tail)
  +lo_test : {Nat.is_lt(r,Nat.mul(2n,factor)) == False{} : Bool} =
    (%split : {Nat.is_lt(_,Nat.mul(2n,factor)) == False{} : Bool}; N.not_lt_of_le(Nat.mul(2n,factor),W.rank(w,base),low))
  +hi_test : N.lt(r,Nat.mul(8n,factor)) = (%split : N.lt(_,Nat.mul(8n,factor)); high)
  +lo_head : {Nat.is_lt(head,2n) == False{} : Bool} =
    (%Near.below_cut(Nat.is_lt(head,2n),head,tail,2n,factor,tail_fit,{==}) :
      {_ == False{} : Bool}; lo_test)
  +hi_head : N.lt(head,8n) =
    (%Near.below_cut(Nat.is_lt(head,8n),head,tail,8n,factor,tail_fit,{==}) :
      {_ == True{} : Bool}; hi_test)
  (N.le_of_not_lt(head,2n,lo_head),hi_head)

def from_group(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,e: N.le(8n,base),
    bounds: N.le(2n,W.push(base,U32.to_nat(a),U32.to_nat(b))) & N.lt(W.push(base,U32.to_nat(a),U32.to_nat(b)),8n)) -> Top<F.W4{a,b,c,d}>:
  (lo,hi) = bounds
  top_of_upper(base,a,b,c,d,e,lo,hi)

def window_words(+base: Nat,w: F.W4,+word: {L.pow2(32n) == base : Nat},small: N.le(8n,base),
    lo: N.le(Nat.mul(2n,Nat.mul(base,base)),W.rank(w,base)),hi: N.lt(W.rank(w,base),Nat.mul(8n,Nat.mul(base,base)))) -> Top<w>:
  match w:
    case F.W4{+a,+b,+c,+d}:
      +x = W.push(base,U32.to_nat(a),U32.to_nat(b))
      +y = W.push(base,U32.to_nat(c),U32.to_nat(d))
      +factor = Nat.mul(base,base)
      +fit_c : N.lt(U32.to_nat(c),base) = (%word : N.lt(U32.to_nat(c),_); L.u32_to_nat_lt(c))
      +fit_d : N.lt(U32.to_nat(d),base) = (%word : N.lt(U32.to_nat(d),_); L.u32_to_nat_lt(d))
      from_group(base,a,b,c,d,small,upper_window(F.W4{a,b,c,d},base,x,y,factor,Whole.group_two(base,x,U32.to_nat(c),U32.to_nat(d)),
        Rem.rem_lt(base,U32.to_nat(c),U32.to_nat(d),base,fit_c,fit_d),lo,hi))

def power_product(+k: Nat,+width: Nat,+base: Nat,word: {L.pow2(width) == base : Nat}) ->
    {L.pow2(Nat.add(k,Nat.add(width,width))) == Nat.mul(L.pow2(k),Nat.mul(base,base)) : Nat}:
  %word : {L.pow2(Nat.add(k,Nat.add(width,width))) == Nat.mul(L.pow2(k),Nat.mul(_,_)) : Nat}
  %Field.pow2_add(width,width) : {L.pow2(Nat.add(k,Nat.add(width,width))) == Nat.mul(L.pow2(k),_) : Nat}
  Field.pow2_add(k,Nat.add(width,width))

def from_band(+base: Nat,+word: {L.pow2(32n) == base : Nat},+k: Nat,small: N.le(8n,base),out: F.W4 & Bool,
    low_power: {L.pow2(k) == Nat.mul(2n,Nat.mul(base,base)) : Nat},
    high_power: {L.pow2(2n+k) == Nat.mul(8n,Nat.mul(base,base)) : Nat},
    window: Align.Width(base,k,out)) -> Top<Pair.fst(F.W4,Bool,out)>:
  (+w,sticky) = out
  (lo,hi) = window
  window_words(base,w,word,small,
    (%low_power : N.le(_,W.rank(w,base)); lo),
    (%high_power : N.lt(W.rank(w,base),_); hi))
