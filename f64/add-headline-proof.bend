import Base
import ./f64.bend as F
import ./add-round-model.bend as M
import ./add-proof.bend as Add
import ./add-special-proof.bend as Special
import ./add-finite-proof.bend as Fin
import ./decimal-cache-seed-proof.bend as Seed
import ./round-forward-left-proof.bend as Left
import ./mul-round-radix-proof.bend as Radix
import ./mul-round-plan-proof.bend as Plan
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def setup(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+hidden: Nat,+max: Nat,
    half_word: {L.pow2(31n) == half : Nat},hidden_pow: {L.pow2(52n) == hidden : Nat},max_pow: {L.pow2(53n) == max : Nat},
    layout: Radix.Layout<base,L.pow2(16n),half,lim,cap>) -> Fin.Setup<base,lim,cap,half,hidden,max>:
  Radix.Layout{_,_,_,_,_,_,_,_,_,_,range,_,_,_,ceiling,cut} = layout
  Left.Range{word,bp,square,cube,capacity,_} = range
  Add.setup_at(base,lim,cap,half,hidden,max,word,bp,half_word,square,cube,capacity,ceiling,cut,hidden_pow,max_pow)

def packed(+ah: U32,+al: U32,+bh: U32,+bl: U32) -> M.Correct(L.pow2(32n),U32.to_nat(5235),F.F64{ah,al},F.F64{bh,bl},F.F64.add(F.F64{ah,al},F.F64{bh,bl})):
  +base = L.pow2(32n)
  +lim = L.pow2(21n)
  +cap = L.pow2(117n)
  +half = U32.to_nat(2147483648)
  +layout = Radix.native()
  +cfg = setup(base,lim,cap,half,L.pow2(52n),L.pow2(53n),Equal.sym(Nat,half,L.pow2(31n),Seed.zero_hi()),{==},{==},layout)
  Add.packed(lim,cap,half,L.pow2(52n),L.pow2(53n),ah,al,bh,bl,cfg,Plan.native())

def add(a: F.F64,b: F.F64) -> M.Correct(L.pow2(32n),U32.to_nat(5235),a,b,F.F64.add(a,b)):
  match a b:
    case F.F64{+ah,+al} F.F64{+bh,+bl}: packed(ah,al,bh,bl)

def sub(+a: F.F64,+b: F.F64) -> M.CorrectSub(L.pow2(32n),U32.to_nat(5235),a,b,F.F64.sub(a,b)):
  Special.subtraction(L.pow2(32n),U32.to_nat(5235),a,b,add(a,M.flip_sign(b)))
