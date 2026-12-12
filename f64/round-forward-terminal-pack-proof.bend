import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-boundaries-proof.bend as Boundary
import ./round-forward-ledger-proof.bend as Ledger
import ./round-forward-pack-consumer-proof.bend as Use
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-cache-product-interval-proof.bend as Cast
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def zero(+s: Bool,+C: Nat,+D: Nat,+n: Nat,+d: Nat,+p: Nat,+x: Nat,+bias: Nat,+q: Nat,+o: Nat,+radix: Nat,+source: F.F64,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,bias),
    exp: {Nat.add(Nat.add(p,x),q) == Nat.add(0n,Nat.add(1n,bias)) : Nat},
    cell: Cell.Cell(True{},0n,Nat.double(n),Nat.mul(L.pow2(p),d)),step: {source == F.F64.zero.sign(F.u01(s)) : F.F64}) ->
    M.rne_with(F.u01(s),C,D,L.pow2(q),o,radix,source):
  Use.move(F.u01(s),C,D,L.pow2(q),o,radix,source,F.F64.zero.sign(F.u01(s)),step,Boundary.zero_at(s,C,D,n,d,p,x,bias,q,o,radix,dp,Dp,ratio,exp,cell))

def flush(+s: Bool,+C: Nat,+D: Nat,+n: Nat,+d: Nat,+p: Nat,+x: Nat,+bias: Nat,+q: Nat,+o: Nat,+radix: Nat,+source: F.F64,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,bias),
    exp: {Nat.add(Nat.add(p,x),q) == Nat.add(0n,Nat.add(1n,bias)) : Nat},scale: N.le(1n,p),fit: N.lt(n,d),
    step: {source == F.F64.zero.sign(F.u01(s)) : F.F64}) -> M.rne_with(F.u01(s),C,D,L.pow2(q),o,radix,source):
  Use.move(F.u01(s),C,D,L.pow2(q),o,radix,source,F.F64.zero.sign(F.u01(s)),step,Boundary.flushed(s,C,D,n,d,p,x,bias,q,o,radix,dp,Dp,ratio,exp,scale,fit))

def at_tie(+s: Bool,+C: Nat,+D: Nat,+n: Nat,+d: Nat,+m: Nat,+coef: Nat,+p: Nat,+x: Nat,+bias: Nat,+q: Nat,+z: Nat,+radix: Nat,+source: F.F64,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,bias),
    exp: {Nat.add(Nat.add(p,x),0n) == Nat.add(q,Nat.add(1n,bias)) : Nat},coef_rank: {1n+coef == Nat.double(m) : Nat},
    cell: Cell.Cell(True{},m,Nat.double(n),Nat.mul(L.pow2(p),d)),step: {source == F.F64.inf.sign(F.u01(s)) : F.F64}) ->
    M.rne_with(F.u01(s),C,D,z,Nat.mul(coef,L.pow2(q)),radix,source):
  Use.move(F.u01(s),C,D,z,Nat.mul(coef,L.pow2(q)),radix,source,F.F64.inf.sign(F.u01(s)),step,
    Boundary.overflow_at(s,C,D,n,d,m,coef,p,x,bias,q,z,radix,dp,Dp,ratio,exp,coef_rank,cell))

def cancel_le(less: Bool,+k: Nat,+a: Nat,+b: Nat,test: {Nat.is_lt(b,a) == less : Bool},le: N.le(Nat.add(k,a),Nat.add(k,b))) -> N.le(a,b):
  match less:
    case False{}: N.le_of_not_lt(b,a,test)
    case True{}:
      +x = Nat.add(k,a)
      +y = Nat.add(k,b)
      Empty.absurd(N.le(a,b),N.lt_irrefl(x)(N.lt_of_le_of_lt(x,y,x,le,N.add_lt_add_left(b,a,k,test))))

def at_binade(+s: Bool,+C: Nat,+D: Nat,+n: Nat,+d: Nat,+p: Nat,+x: Nat,+min: Nat,+bias: Nat,+coef: Nat,+j: Nat,+q: Nat,+z: Nat,+radix: Nat,+source: F.F64,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,bias),
    edge: {Nat.add(p,min) == Nat.add(bias,Nat.add(j,q)) : Nat},be: N.le(min,x),
    lo: N.le(Nat.mul(L.pow2(p),d),n),coef_fit: N.le(coef,L.pow2(j)),step: {source == F.F64.inf.sign(F.u01(s)) : F.F64}) ->
    M.rne_with(F.u01(s),C,D,z,Nat.mul(coef,L.pow2(q)),radix,source):
  +t = Nat.add(j,q)
  +m = Nat.add(p,x)
  +a = Nat.add(bias,t)
  +u = Nat.sub(m,bias)
  +lower = Cast.le_left_at(a,Nat.add(p,min),m,Equal.sym(Nat,Nat.add(p,min),a,edge),N.add_le_add_left(min,x,p,be))
  +in_range = N.le_trans(bias,a,m,N.le_add_right(bias,t),lower)
  +balance = N.add_sub_of_le(bias,m,in_range)
  +allowed = Cast.le_right_at(a,m,Nat.add(bias,u),Equal.sym(Nat,Nat.add(bias,u),m,balance),lower)
  +t_fit = cancel_le(Nat.is_lt(u,t),bias,t,u,{==},allowed)
  +match_exp = Equal.trans(Nat,Nat.add(m,0n),m,Nat.add(u,bias),N.add_zero(m),
    Equal.trans(Nat,m,Nat.add(bias,u),Nat.add(u,bias),Equal.sym(Nat,Nat.add(bias,u),m,balance),N.add_comm(bias,u)))
  Use.move(F.u01(s),C,D,z,Nat.mul(coef,L.pow2(q)),radix,source,F.F64.inf.sign(F.u01(s)),step,
    Boundary.full_binade(s,C,D,n,d,p,x,u,bias,coef,j,q,z,radix,dp,Dp,ratio,match_exp,lo,coef_fit,t_fit))
