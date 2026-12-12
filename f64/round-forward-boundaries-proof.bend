import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-ledger-proof.bend as Ledger
import ./round-forward-cutoff-proof.bend as Cut
import ./round-forward-cutoff-cell-proof.bend as CellCut
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-cache-product-interval-proof.bend as Cast
import ./decimal-reader-left-proof.bend as Power
import ./decimal-retained-proof.bend as Order
import ./decimal-reader-grid-transport-proof.bend as Grid
import ./decimal-estimate-room-proof.bend as Pow
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def symbolic_zero(s: Bool,+C: Nat,+D: Nat,+z: Nat,+o: Nat,+radix: Nat,fit: N.le(Nat.mul(C,z),D)) -> M.rne_with(F.u01(s),C,D,z,o,radix,F.F64.zero.sign(F.u01(s))):
  match s:
    case False{}: ({==},fit)
    case True{}: ({==},fit)

def symbolic_overflow(s: Bool,+C: Nat,+D: Nat,+z: Nat,+o: Nat,+radix: Nat,fit: N.le(Nat.mul(o,D),C)) -> M.rne_with(F.u01(s),C,D,z,o,radix,F.F64.inf.sign(F.u01(s))):
  match s:
    case False{}: ({==},({==},fit))
    case True{}: ({==},({==},fit))


def zero_at(+s: Bool,+C: Nat,+D: Nat,+n: Nat,+d: Nat,+p: Nat,+x: Nat,+b: Nat,+q: Nat,+o: Nat,+radix: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,b),
    exp: {Nat.add(Nat.add(p,x),q) == Nat.add(0n,Nat.add(1n,b)) : Nat},
    cell: Cell.Cell(True{},0n,Nat.double(n),Nat.mul(L.pow2(p),d))) -> M.rne_with(F.u01(s),C,D,L.pow2(q),o,radix,F.F64.zero.sign(F.u01(s))):
  symbolic_zero(s,C,D,L.pow2(q),o,radix,CellCut.zero_at(n,d,C,D,p,x,q,b,dp,Dp,ratio,exp,cell))

def flush_rank(+n: Nat,+d: Nat,+p: Nat,scale: N.le(1n,p),fit: N.lt(n,d)) ->
    N.le(Nat.mul(n,2n),Nat.mul(Nat.mul(1n,L.pow2(p)),d)):
  +b = L.pow2(p)
  +u = Nat.mul(n,2n)
  +v = Nat.mul(2n,d)
  +le = N.le_of_lt(n,d,fit)
  +first = Cast.le_right_at(u,Nat.mul(d,2n),v,N.mul_comm(d,2n),N.mul_le_mul_right(n,d,2n,le))
  +last = Cast.le_right_at(v,Nat.mul(b,d),Nat.mul(Nat.mul(1n,b),d),
    Equal.cong(Nat,Nat,t => Nat.mul(t,d),b,Nat.mul(1n,b),Equal.sym(Nat,Nat.mul(1n,b),b,N.one_mul(b))),
    N.mul_le_mul_right(2n,b,d,Power.power_le(Nat.is_lt(1n,p),1n,p,{==},scale)))
  N.le_trans(u,v,Nat.mul(Nat.mul(1n,b),d),first,last)

def flushed(+s: Bool,+C: Nat,+D: Nat,+n: Nat,+d: Nat,+p: Nat,+x: Nat,+b: Nat,+q: Nat,+o: Nat,+radix: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,b),
    exp: {Nat.add(Nat.add(p,x),q) == Nat.add(0n,Nat.add(1n,b)) : Nat},scale: N.le(1n,p),fit: N.lt(n,d)) ->
    M.rne_with(F.u01(s),C,D,L.pow2(q),o,radix,F.F64.zero.sign(F.u01(s))):
  symbolic_zero(s,C,D,L.pow2(q),o,radix,Cast.le_right_at(Nat.mul(C,L.pow2(q)),Nat.mul(Nat.mul(1n,L.pow2(0n)),D),D,N.one_mul(D),
    Cut.zero(n,d,C,D,p,x,q,b,dp,Dp,ratio,exp,flush_rank(n,d,p,scale,fit))))

def overflow_at(+s: Bool,+C: Nat,+D: Nat,+n: Nat,+d: Nat,+m: Nat,+coef: Nat,+p: Nat,+x: Nat,+b: Nat,+q: Nat,+z: Nat,+radix: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,b),
    exp: {Nat.add(Nat.add(p,x),0n) == Nat.add(q,Nat.add(1n,b)) : Nat},
    coef_rank: {1n+coef == Nat.double(m) : Nat},
    cell: Cell.Cell(True{},m,Nat.double(n),Nat.mul(L.pow2(p),d))) -> M.rne_with(F.u01(s),C,D,z,Nat.mul(coef,L.pow2(q)),radix,F.F64.inf.sign(F.u01(s))):
  symbolic_overflow(s,C,D,z,Nat.mul(coef,L.pow2(q)),radix,CellCut.overflow_at(n,d,C,D,m,coef,p,x,q,b,dp,Dp,coef_rank,ratio,exp,cell))

def full_binade(+s: Bool,+C: Nat,+D: Nat,+n: Nat,+d: Nat,+p: Nat,+x: Nat,+u: Nat,+b: Nat,+coef: Nat,+j: Nat,+q: Nat,+z0: Nat,+radix: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,b),
    exp: {Nat.add(Nat.add(p,x),0n) == Nat.add(u,Nat.add(0n,b)) : Nat},
    lo: N.le(Nat.mul(L.pow2(p),d),n),coef_fit: N.le(coef,L.pow2(j)),power_fit: N.le(Nat.add(j,q),u)) ->
    M.rne_with(F.u01(s),C,D,z0,Nat.mul(coef,L.pow2(q)),radix,F.F64.inf.sign(F.u01(s))):
  +a = L.pow2(p)
  +k = L.pow2(u)
  +z = L.pow2(j)
  +g = L.pow2(q)
  +B = Nat.mul(z,g)
  +r = Nat.mul(Nat.mul(1n,a),d)
  +n0 = Nat.mul(n,L.pow2(0n))
  +small = Cast.le_left_at(r,Nat.mul(a,d),n0,Equal.cong(Nat,Nat,t => Nat.mul(t,d),Nat.mul(1n,a),a,N.one_mul(a)),
    Cast.le_right_at(Nat.mul(a,d),n,n0,Equal.sym(Nat,n0,n,N.mul_one(n)),lo))
  +prove = Cut.overflow(n,d,C,D,1n,p,x,u,0n,b,dp,Dp,ratio,exp,small)
  +core = Cast.le_left_at(Nat.mul(k,D),Nat.mul(Nat.mul(1n,k),D),C,Equal.cong(Nat,Nat,t => Nat.mul(t,D),k,Nat.mul(1n,k),Equal.sym(Nat,Nat.mul(1n,k),k,N.one_mul(k))),
    Cast.le_right_at(Nat.mul(Nat.mul(1n,k),D),Nat.mul(C,L.pow2(0n)),C,N.mul_one(C),prove))
  +w = Nat.add(j,q)
  +exp_power = Power.power_le(Nat.is_lt(w,u),w,u,{==},power_fit)
  +bv = Cast.le_left_at(B,L.pow2(w),k,Pow.split_power(j,q,w,{==}),exp_power)
  +coef_le = N.le_trans(Nat.mul(coef,g),B,k,N.mul_le_mul_right(coef,z,g,coef_fit),bv)
  +cross = N.mul_le_mul_right(Nat.mul(coef,g),k,D,coef_le)
  symbolic_overflow(s,C,D,z0,Nat.mul(coef,g),radix,N.le_trans(Nat.mul(Nat.mul(coef,g),D),Nat.mul(k,D),C,cross,core))
