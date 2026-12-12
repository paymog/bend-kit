import Base
import ./f64.bend as F
import ./decimal-fast-floor-join-proof.bend as Join
import ./decimal-fast-floor-room-proof.bend as Room
import ./decimal-fast-floor-scale-proof.bend as Scale
import ./decimal-fast-geometry-proof.bend as G
import ./decimal-fast-midpoint-operands-proof.bend as Op
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-fast-shift-word-proof.bend as Shift
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-nearest-proof.bend as W
import ./decimal-large-shift-proof.bend as Large
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Rank<-near: Bool,-l: Nat,-m: Nat,-h: Nat,-f: Nat,-bits: Nat> is Data:
  Rank{mid: {m == Nat.mul(f,4n) : Nat},low: {Nat.add(l,Op.delta(near)) == m : Nat},high: {Nat.add(m,2n) == h : Nat},
    l_pos: N.lt(0n,l),m_pos: N.lt(0n,m),h_pos: N.lt(0n,h),l_fit: N.le(l,L.pow2(Nat.add(bits,2n))),
    m_fit: N.le(m,L.pow2(Nat.add(bits,2n))),h_fit: N.le(h,L.pow2(Nat.add(bits,2n)))}

def ranks(+cap: Nat,+near: Bool,+f: F.W2,+bits: Nat,width: N.lt(W.rank(cap,f),L.pow2(bits)),cert: Op.Operands<cap,f,near>) ->
    Rank<near,W.rank(cap,Join.lower(f,near)),W.rank(cap,Join.center(f)),W.rank(cap,Join.upper(f)),W.rank(cap,f),bits>:
  Op.Operands{+m,+m_eq,+scale,+l_eq,+h_eq,l_pos,m_pos,h_pos} = cert
  +l = W.rank(cap,Join.lower(f,near))
  +h = W.rank(cap,Join.upper(f))
  +c = W.rank(cap,Join.center(f))
  +t = W.rank(cap,f)
  +d = Op.delta(near)
  +w = L.pow2(Nat.add(bits,2n))
  +low = Equal.trans(Nat,Nat.add(l,d),m,c,l_eq,Equal.sym(Nat,c,m,m_eq))
  +high = Equal.trans(Nat,Nat.add(c,2n),Nat.add(m,2n),h,Equal.cong(Nat,Nat,j => Nat.add(j,2n),c,m,m_eq),
    Equal.trans(Nat,Nat.add(m,2n),2n+m,h,N.add_comm(m,2n),Equal.sym(Nat,h,2n+m,h_eq)))
  +peak = Equal.trans(Nat,h,2n+m,2n+Nat.mul(t,4n),h_eq,Equal.cong(Nat,Nat,j => 2n+j,m,Nat.mul(t,4n),scale))
  +h_fit = Cell.le_left_at(h,2n+Nat.mul(t,4n),w,peak,Op.basic_fit(t,bits,width))
  +m_le = Cell.le_right_at(c,Nat.add(c,2n),h,high,N.le_add_right(c,2n))
  +l_le = Cell.le_right_at(l,Nat.add(l,d),c,low,N.le_add_right(l,d))
  +m_fit = N.le_trans(c,h,w,m_le,h_fit)
  Rank{Equal.trans(Nat,c,m,Nat.mul(t,4n),m_eq,scale),low,high,l_pos,m_pos,h_pos,N.le_trans(l,c,w,l_le,m_fit),m_fit,h_fit}

type ThreeBounds<-near: Bool,-l: Nat,-m: Nat,-h: Nat,-C: Nat,-d: Nat,-dc: Nat,-lim: Nat,-wide: Nat> is Data:
  ThreeBounds{d_pos: N.lt(0n,d),doubled: {Nat.mul(2n,dc) == d : Nat},geometry: G.Geometry<near,Nat.mul(l,C),Nat.mul(h,C),Nat.mul(m,C),d>,
    l_fit: N.lt(Nat.mul(l,C),Nat.mul(lim,d)),h_fit: N.lt(Nat.mul(h,C),Nat.mul(lim,d)),m_fit: N.lt(Nat.mul(m,C),Nat.mul(wide,dc))}

def native(+cap: Nat,+lim: Nat,+near: Bool,+s: U32,+e: Nat,+bits: Nat,+l: Nat,+m: Nat,+h: Nat,+f: Nat,+D: Nat,+C: Nat,
    +cap_pos: N.lt(0n,cap),+D_pos: N.lt(0n,D),C_pos: N.lt(0n,C),
    +d_eq: {Join.denom(cap,s,Nat.mul(L.pow2(e),D)) == Nat.mul(L.pow2(Nat.add(Nat.add(U32.to_nat(s),64n),e)),D) : Nat},
    +lim_eq: {L.pow2(63n) == lim : Nat},wide: {Nat.mul(2n,lim) == Product.block(cap) : Nat},
    +s_min: N.le(Nat.add(bits,3n),U32.to_nat(s)),s_max: N.le(U32.to_nat(s),63n),
    cache_l: N.le(Nat.mul(L.pow2(Nat.add(e,127n)),D),C),+cache_h: N.lt(C,Nat.mul(L.pow2(Nat.add(e,128n)),D)),
    ranks: Rank<near,l,m,h,f,bits>) ->
    ThreeBounds<near,l,m,h,C,Join.denom(cap,s,Nat.mul(L.pow2(e),D)),Join.denom(cap,U32.sub(s,1),Nat.mul(L.pow2(e),D)),lim,Product.block(cap)>:
  Rank{_,low,high,l_pos,_,_,l_fit,m_fit,h_fit} = ranks
  +d0 = Nat.mul(L.pow2(e),D)
  +d = Join.denom(cap,s,d0)
  +dc = Join.denom(cap,U32.sub(s,1),d0)
  +v = U32.to_nat(s)
  +b = Product.block(cap)
  +d0_pos = Large.product_positive(L.pow2(e),D,Field.pow2_pos(e),D_pos)
  +block_pos = Large.product_positive(cap,cap,cap_pos,cap_pos)
  +d_pos = Large.product_positive(L.pow2(v),Nat.mul(b,d0),Field.pow2_pos(v),Large.product_positive(b,d0,block_pos,d0_pos))
  +two = Scale.halve(cap,s,d0,N.le_trans(1n,Nat.add(bits,3n),v,N.le_trans(1n,3n,Nat.add(bits,3n),{==},N.le_add_left(3n,bits)),s_min))
  +unit = Room.span(v,e,D,d,C,d_eq,s_max,cache_l)
  +upper = Equal.trans(Nat,h,Nat.add(m,2n),2n+m,Equal.sym(Nat,Nat.add(m,2n),h,high),N.add_comm(m,2n))
  +center = Room.floor_fit(bits,v,e,D,d,m,C,lim,d_eq,lim_eq,s_min,m_fit,cache_h)
  ThreeBounds{d_pos,two,G.native(near,l,h,m,d,C,l_pos,C_pos,unit,low,upper),
    Room.floor_fit(bits,v,e,D,d,l,C,lim,d_eq,lim_eq,s_min,l_fit,cache_h),
    Room.floor_fit(bits,v,e,D,d,h,C,lim,d_eq,lim_eq,s_min,h_fit,cache_h),
    Scale.center_bound(Nat.mul(m,C),d,dc,lim,b,two,wide,center)}
