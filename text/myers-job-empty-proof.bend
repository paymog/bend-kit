import Base
import ./myers-clip-proof.bend as C
import ./myers-index-probe-proof.bend as W
import ./myers-point-optimum-proof.bend as Pt
import ./myers-segment-word-proof.bend as Word
import ./myers-window-frontier-proof.bend as Win
import ../lemmas/word-arithmetic-proof.bend as WA
import ../lemmas/perfect.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Keep the machine limit symbolic across word arithmetic (bendlang/bend#1071).
def eq_zero(+base: U32,+end: U32,+cap: Nat,pow: {cap == L.pow2(32n) : Nat},fit: N.lt(U32.to_nat(base),cap),empty: {U32.to_nat(U32.sub(end,base)) == 0n : Nat}) -> {U32.is_eq(base,end) == True{} : Bool}:
  +x = U32.sub(end,base)
  +h = L.u32_to_nat_inj(x,0,empty)
  +id = L.u32_to_nat_inj(U32.add(0,base),base,Word.add_bound(0,base,0n,U32.to_nat(base),cap,{==},{==},pow,fit))
  +eq : {base == end : U32} = (%WA.u32_sub_add(end,base) : {base == _ : U32}; %Equal.sym(U32,x,0,h) : {base == U32.add(_,base) : U32}; Equal.sym(U32,U32.add(0,base),base,id))
  %eq : {U32.is_eq(base,_) == True{} : Bool}
  %Equal.sym(Bool,U32.is_eq(base,base),Nat.is_eq(U32.to_nat(base),U32.to_nat(base)),L.u32_is_eq_nat(base,base)) : {_ == True{} : Bool}
  N.is_eq_refl(U32.to_nat(base))

def count_zero(+base: U32,+end: U32,e: {U32.is_eq(base,end) == True{} : Bool}) -> {U32.to_nat(U32.sub(end,base)) == 0n : Nat}:
  +a = U32.to_nat(base)
  +b = U32.to_nat(end)
  +same = L.u32_to_nat_inj(base,end,N.eq_of_is_eq(a,b,(%L.u32_is_eq_nat(base,end) : {_ == True{} : Bool}; e)))
  %same : {U32.to_nat(U32.sub(_,base)) == 0n : Nat}
  Equal.trans(Nat,U32.to_nat(U32.sub(base,base)),Nat.sub(a,a),0n,L.u32_sub_nat(base,base,N.le_refl(a)),N.sub_self(a))

def nonempty_case(eq: Bool,+base: U32,+end: U32,+n: Nat,e: {U32.is_eq(base,end) == eq : Bool},width: {U32.to_nat(U32.sub(end,base)) == 1n+n : Nat}) -> {eq == False{} : Bool}:
  match eq:
    case False{}: {==}
    case True{}:
      +w = U32.to_nat(U32.sub(end,base))
      +bad : {1n+n == 0n : Nat} = Equal.trans(Nat,1n+n,w,0n,Equal.sym(Nat,w,1n+n,width),count_zero(base,end,e))
      Empty.absurd({True{} == False{} : Bool},P.ft(Equal.cong(Nat,Bool,j => Nat.is_eq(j,0n),1n+n,0n,bad)))

def empty(+base: U32,+end: U32,+cap: Nat,+source: C.Chars(),+view: Word.Slice<base,U32.sub(end,base),cap,source,Nil{}>,pow: {cap == L.pow2(32n) : Nat}) -> {U32.is_eq(base,end) == True{} : Bool}:
  +n = U32.to_nat(base)
  +fit : N.lt(n,cap) = (%N.add_zero(n) : N.lt(_,cap); Pt.bounded(base,U32.sub(end,base),cap,source,Nil{},0n,view,N.zero_le(0n)))
  eq_zero(base,end,cap,pow,fit,Win.width(base,U32.sub(end,base),cap,source,Nil{},view))

def nonempty(+base: U32,+end: U32,+cap: Nat,+source: C.Chars(),+x: Char,+xs: C.Chars(),view: Word.Slice<base,U32.sub(end,base),cap,source,x <> xs>) -> {U32.is_eq(base,end) == False{} : Bool}:
  nonempty_case(U32.is_eq(base,end),base,end,W.width(xs),{==},Win.width(base,U32.sub(end,base),cap,source,x <> xs,view))
