import Base
import ./f64.bend as F
import ./decimal-fast-limbs-proof.bend as Limbs
import ./decimal-fast-half-proof.bend as Half
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-fast-div10-proof.bend as D
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Wide
import ./decimal-restoring-proof.bend as Restore
import ./decimal-right-shift-proof.bend as Shift
import ./decimal-fast-symmetric-proof.bend as Sym
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bit_num(b: Bool) -> Nat: Bool.pick(Nat,b,1n,0n)

def bit_rank(r: Nat,+flag: Bool,lt: N.lt(r,2n),bit: {flag == Nat.is_lt(0n,r) : Bool}) -> {r == bit_num(flag) : Nat}:
  match r:
    case 0n:
      %Equal.sym(Bool,flag,False{},bit) : {0n == bit_num(_) : Nat}
      {==}
    case 1n:
      %Equal.sym(Bool,flag,True{},bit) : {1n == bit_num(_) : Nat}
      {==}
    case 2n+p: Empty.absurd({2n+p == bit_num(flag) : Nat},N.lt_zero(p)(lt))

def quotient_fits(+q: Nat,+u: Nat,+cap: Nat,+r: Nat,split: {D.push(2n,q,r) == u : Nat},fit: N.lt(u,cap)) -> N.lt(q,cap):
  +w = Nat.mul(q,2n)
  +le = Cell.le_left_at(q,Nat.mul(q,1n),w,Equal.sym(Nat,Nat.mul(q,1n),q,N.mul_one(q)),Cell.times_right_le(1n,2n,q,{==}))
  +p = D.push(2n,q,r)
  N.lt_of_le_of_lt(q,u,cap,N.le_trans(q,w,u,le,Cell.le_right_at(w,p,u,split,N.le_add_right(w,r))),fit)

def retained(out: F.W4 & Bool) -> F.W4:
  (w,_) = out
  w

def exact_at(+base: Nat,+original: F.W4,out: F.W4 & Bool,fit: N.lt(Wide.rank(original,base),Product.block(base)),
    sticky: {Half.sticky(out) == F.Fast.odd(F.Fast.low(original)) : Bool},proof: Restore.Restored(base,Wide.rank(original,base),2n,out)) ->
    {D.push(2n,W.rank(base,F.Fast.low(retained(out))),bit_num(F.Fast.odd(F.Fast.low(original)))) == Wide.rank(original,base) : Nat}:
  (+q,+lost) = out
  (+r,(+split,r_fit,live)) = proof
  +u = Wide.rank(original,base)
  +qv = Wide.rank(q,base)
  +w = W.rank(base,F.Fast.low(q))
  +z = bit_num(F.Fast.odd(F.Fast.low(original)))
  +eq = bit_rank(r,F.Fast.odd(F.Fast.low(original)),r_fit,Equal.trans(Bool,F.Fast.odd(F.Fast.low(original)),lost,Nat.is_lt(0n,r),Equal.sym(Bool,lost,F.Fast.odd(F.Fast.low(original)),sticky),live))
  +q_eq = Limbs.low_rank(base,q,quotient_fits(qv,u,Product.block(base),r,split,fit))
  Equal.trans(Nat,D.push(2n,w,z),D.push(2n,qv,r),u,
    Equal.trans(Nat,D.push(2n,w,z),D.push(2n,qv,z),D.push(2n,qv,r),Equal.cong(Nat,Nat,j => D.push(2n,j,z),w,qv,q_eq),
      Equal.cong(Nat,Nat,j => D.push(2n,qv,j),z,r,Equal.sym(Nat,r,z,eq))),split)

def exact(+base: Nat,+w: F.W4,word: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base),fit: N.lt(Wide.rank(w,base),Product.block(base))) ->
    {D.push(2n,W.rank(base,F.Fast.low(retained(F.W4.shr(w,1)))),bit_num(F.Fast.odd(F.Fast.low(w)))) == Wide.rank(w,base) : Nat}:
  exact_at(base,w,F.W4.shr(w,1),fit,Half.flag_one(w),Shift.exact(base,1,w,word,pos))
