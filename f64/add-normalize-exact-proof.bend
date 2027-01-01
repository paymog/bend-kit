import Base
import ./f64.bend as F
import ./add-dyadic-proof.bend as Dya
import ./decimal-limb-proof.bend as Big
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-round-cell-proof.bend as Cell
import ./decimal-reader-left-bound-proof.bend as Shift
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-fast-floor-proof.bend as Cast
import ./decimal-cache-product-interval-proof.bend as LE
import ./round-forward-left-proof.bend as Left
import ./round-forward-ledger-proof.bend as Ledger
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def zero(+q: Nat,+d: Nat) -> {Nat.add(Nat.mul(q,d),0n) == Nat.mul(q,d) : Nat}:
  N.add_zero(Nat.mul(q,d))

def ratio(+q: Nat,+d: Nat,+old: Nat,+new: Nat,+k: Nat,+x: Nat,+C: Nat,+D: Nat,+bias: Nat,
    at: {Nat.add(new,k) == old : Nat},rank: {x == Nat.mul(q,L.pow2(k)) : Nat},
    cross: Ledger.Exact(Nat.add(Nat.mul(q,d),0n),d,old,C,D,bias)) -> Ledger.Exact(Nat.add(Nat.mul(x,d),0n),d,new,C,D,bias):
  +p = L.pow2(k)
  +u = Nat.mul(q,d)
  +v = Nat.mul(x,d)
  +r = Nat.mul(u,p)
  +a = Nat.mul(Nat.add(v,0n),L.pow2(new))
  +b = Nat.mul(v,L.pow2(new))
  +c = Nat.mul(r,L.pow2(new))
  +z = Nat.mul(Nat.add(u,0n),L.pow2(old))
  +e = Equal.trans(Nat,Nat.add(k,new),Nat.add(new,k),old,N.add_comm(k,new),at)
  +shift = Equal.trans(Nat,v,Nat.mul(Nat.mul(q,p),d),r,Equal.cong(Nat,Nat,t => Nat.mul(t,d),x,Nat.mul(q,p),rank),Big.product_order(q,p,d))
  +physical = Equal.trans(Nat,a,b,z,Equal.cong(Nat,Nat,t => Nat.mul(t,L.pow2(new)),Nat.add(v,0n),v,zero(x,d)),
    Equal.trans(Nat,b,c,z,Equal.cong(Nat,Nat,t => Nat.mul(t,L.pow2(new)),v,r,shift),
      Equal.trans(Nat,c,Nat.mul(u,L.pow2(old)),z,Dya.exponent_fit(u,old,new,k,e),
        Equal.cong(Nat,Nat,t => Nat.mul(t,L.pow2(old)),u,Nat.add(u,0n),Equal.sym(Nat,Nat.add(u,0n),u,zero(q,d))))))
  %Equal.sym(Nat,a,z,physical) : {Nat.mul(_,D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}
  cross

def normalized(+base: Nat,+lim: Nat,+cap: Nat,+s: U32,+source: F.F64,+e: U32,+w: F.W4,+d: Nat,+C: Nat,+D: Nat,+bias: Nat,
    bound: {Nat.mul(lim,Wide.cube(base)) == cap : Nat},room: N.lt(1n+U32.to_nat(e),base),+dp: N.lt(0n,d),
    cross: Ledger.Exact(Cell.source(base,w,d,0n),d,U32.to_nat(e),C,D,bias),
    move: Left.Placed<base,lim,s,source,e,w,False{}>) -> Ledger.Normalized<base,cap,s,source,C,D,bias>:
  Left.Placed{+out,+k,exp,shift,low,step} = move
  (floor,+at) = exp
  Shift.Shifted{rank,high} = shift
  +q = F.W4.shl(w,k)
  +x = U32.to_nat(out)
  +m = U32.to_nat(k)
  +old = U32.to_nat(e)
  +le = LE.le_right_at(x,Nat.add(x,m),old,at,N.le_add_right(x,m))
  +safe = N.lt_of_le_of_lt(1n+x,1n+old,base,N.succ_le_succ(x,old,le),room)
  Ledger.RoundedInput{out,q,d,0n,False{},floor,safe,ratio(W.rank(w,base),d,old,x,m,W.rank(q,base),C,D,bias,at,rank,cross),
    low,Cast.lt_right_at(W.rank(q,base),Nat.mul(lim,Wide.cube(base)),cap,bound,high),dp,dp,{==},step}
