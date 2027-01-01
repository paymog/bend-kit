import Base
import ./decimal-reader-binade-proof.bend as Binary
import ./decimal-reader-grid-transport-proof.bend as Transport
import ./decimal-reader-midpoint-band-proof.bend as Interval
import ./decimal-reader-midpoint-transport-proof.bend as Move
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-neighbors-proof.bend as Printer
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-limb-proof.bend as Big
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./decimal-reader-boundary-proof.bend as Boundary

def cross_after(+n: Nat,+d: Nat,+x: Nat,+q: Nat,+C: Nat,+D: Nat,+bias: Nat,
    cross: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}) ->
    {Nat.mul(Nat.mul(n,L.pow2(Nat.add(x,q))),D) == Nat.mul(Nat.mul(Nat.mul(C,L.pow2(q)),L.pow2(bias)),d) : Nat}:
  +a = L.pow2(x)
  +b = L.pow2(q)
  +p = L.pow2(bias)
  +mx = Nat.mul(n,a)
  +u = Nat.mul(mx,D)
  +v = Nat.mul(C,Nat.mul(d,p))
  +r = Nat.mul(Nat.mul(C,b),p)
  %Equal.sym(Nat,L.pow2(Nat.add(x,q)),Nat.mul(a,b),Field.pow2_add(x,q)) : {Nat.mul(Nat.mul(n,_),D) == Nat.mul(r,d) : Nat}
  +before : {Nat.mul(Nat.mul(n,Nat.mul(a,b)),D) == Nat.mul(u,b) : Nat} =
    Equal.trans(Nat,Nat.mul(Nat.mul(n,Nat.mul(a,b)),D),Nat.mul(Nat.mul(mx,b),D),Nat.mul(u,b),
      Equal.cong(Nat,Nat,t => Nat.mul(t,D),Nat.mul(n,Nat.mul(a,b)),Nat.mul(mx,b),Equal.sym(Nat,Nat.mul(mx,b),Nat.mul(n,Nat.mul(a,b)),N.mul_assoc(n,a,b))),
      Big.product_order(mx,b,D))
  +after : {Nat.mul(v,b) == Nat.mul(r,d) : Nat} =
    Equal.trans(Nat,Nat.mul(v,b),Nat.mul(Nat.mul(Nat.mul(C,d),p),b),Nat.mul(r,d),
      Equal.cong(Nat,Nat,t => Nat.mul(t,b),v,Nat.mul(Nat.mul(C,d),p),Equal.sym(Nat,Nat.mul(Nat.mul(C,d),p),v,N.mul_assoc(C,d,p))),
      Equal.trans(Nat,Nat.mul(Nat.mul(Nat.mul(C,d),p),b),Nat.mul(Nat.mul(Nat.mul(C,d),b),p),Nat.mul(r,d),Big.product_order(Nat.mul(C,d),p,b),
        Equal.trans(Nat,Nat.mul(Nat.mul(Nat.mul(C,d),b),p),Nat.mul(Nat.mul(Nat.mul(C,b),d),p),Nat.mul(r,d),
          Equal.cong(Nat,Nat,t => Nat.mul(t,p),Nat.mul(Nat.mul(C,d),b),Nat.mul(Nat.mul(C,b),d),Big.product_order(C,d,b)),
          Big.product_order(Nat.mul(C,b),d,p))))
  Equal.trans(Nat,Nat.mul(Nat.mul(n,Nat.mul(a,b)),D),Nat.mul(u,b),Nat.mul(r,d),before,
    Equal.trans(Nat,Nat.mul(u,b),Nat.mul(v,b),Nat.mul(r,d),Equal.cong(Nat,Nat,t => Nat.mul(t,b),u,v,cross),after))

def at_norm(+n: Nat,+d: Nat,+x: Nat,+q: Nat,+C: Nat,+D: Nat,+bias: Nat,+native: Nat,+physical: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),
    cross: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat},
    zero: Binary.Band<n,d,native>,expected: Binary.Band<Nat.mul(C,L.pow2(q)),D,physical>) ->
    {Nat.add(native,Nat.add(x,q)) == Nat.add(physical,bias) : Nat}:
  +src = Nat.mul(C,L.pow2(q))
  Binary.rescale_index(n,d,Nat.mul(src,L.pow2(bias)),D,native,Nat.add(physical,bias),Nat.add(x,q),dp,Dp,
    cross_after(n,d,x,q,C,D,bias,cross),zero,Binary.shifted(src,D,physical,bias,expected))

def point_sigma(+even: Bool,+width: Nat,+half: Nat,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,
    proof: Printer.Contains(even,Nat.mul(Nat.mul(m,width),Binary.edge(D,a)),Nat.mul(2n,L.pow2(q)),Binary.edge(D,a),Nat.mul(half,Binary.edge(D,a)),C)) ->
    Move.Margins(even,Nat.mul(Nat.mul(m,width),Binary.edge(D,a)),Nat.mul(Nat.mul(C,L.pow2(q)),2n),Binary.edge(D,a),Nat.mul(half,Binary.edge(D,a))):
  +p = Binary.edge(D,a)
  +c = Nat.mul(Nat.mul(m,width),p)
  +v = Nat.mul(Nat.mul(C,L.pow2(q)),2n)
  +start : {Nat.mul(C,Nat.mul(2n,L.pow2(q))) == v : Nat} =
    Equal.trans(Nat,Nat.mul(C,Nat.mul(2n,L.pow2(q))),Nat.mul(Nat.mul(C,2n),L.pow2(q)),v,
      Equal.sym(Nat,Nat.mul(Nat.mul(C,2n),L.pow2(q)),Nat.mul(C,Nat.mul(2n,L.pow2(q))),N.mul_assoc(C,2n,L.pow2(q))),
      Big.product_order(C,2n,L.pow2(q)))
  %start : Move.Margins(even,c,_,p,Nat.mul(half,p))
  proof

def interior(+even: Bool,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+h: Nat,Dp: N.lt(0n,D),
    low: N.lt(L.pow2(h),m),upper: N.lt(m,L.pow2(1n+h)),
    proof: Printer.Contains(even,Nat.mul(Nat.mul(m,2n),Binary.edge(D,a)),Nat.mul(2n,L.pow2(q)),Binary.edge(D,a),Nat.mul(1n,Binary.edge(D,a)),C)) ->
    Binary.Band<Nat.mul(C,L.pow2(q)),D,Nat.add(h,a)>:
  +v = Nat.mul(C,L.pow2(q))
  Interval.interior(even,v,D,h,a,m,Dp,low,upper,Transport.regular(even,m,v,Binary.edge(D,a),point_sigma(even,2n,1n,m,C,D,a,q,proof)))

def coarse(+n: Nat,+d: Nat,+a: Nat,+h: Nat,den_pos: N.lt(0n,d),
    side: N.le(Cell.center(L.pow2(h),Binary.edge(d,1n+a)),Nat.double(n)),
    hi: N.le(Nat.double(n),Cell.midpoint(L.pow2(h),Binary.edge(d,1n+a)))) -> Binary.Band<n,d,Nat.add(h,1n+a)>:
  +p = Binary.edge(d,1n+a)
  +m = L.pow2(h)
  +pos = Grid.mul_pos(L.pow2(1n+a),d,Field.pow2_pos(1n+a),den_pos)
  +below = Field.pow2_lt(h,1n+h,N.lt_succ_self(h))
  Interval.decode_band(n,d,h,1n+a,(side,Boundary.interior_hi(L.pow2(1n+h),m,Nat.double(n),p,pos,below,hi)))

def boundary_at(below: Bool,+n: Nat,+d: Nat,+a: Nat,+h: Nat,den_pos: N.lt(0n,d),
    side: {Nat.is_lt(Nat.double(n),Cell.center(L.pow2(h),Binary.edge(d,1n+a))) == below : Bool},
    lo: N.le(Cell.center(L.pow2(h),Binary.edge(d,1n+a)),Nat.add(Nat.double(n),Binary.edge(d,a))),
    hi: N.le(Nat.double(n),Cell.midpoint(L.pow2(h),Binary.edge(d,1n+a)))) ->
    Binary.Band<n,d,Bool.pick(Nat,below,Nat.add(h,a),Nat.add(h,1n+a))>:
  match below:
    case True{}: Interval.fine_rank(n,d,h,a,side,lo)
    case False{}: coarse(n,d,a,h,den_pos,N.le_of_not_lt(Nat.double(n),Cell.center(L.pow2(h),Binary.edge(d,1n+a)),side),hi)

def midpoint_guard(+n: Nat,+d: Nat,+a: Nat,+h: Nat) -> Bool:
  Nat.is_lt(Nat.double(n),Cell.center(L.pow2(h),Binary.edge(d,1n+a)))

def boundary_margin(+n: Nat,+d: Nat,+a: Nat,+h: Nat,den_pos: N.lt(0n,d),
    margin: Move.Margins(True{},Cell.center(L.pow2(h),Binary.edge(d,1n+a)),Nat.double(n),Binary.edge(d,a),Binary.edge(d,1n+a))) ->
    Binary.Band<n,d,Bool.pick(Nat,midpoint_guard(n,d,a,h),Nat.add(h,a),Nat.add(h,1n+a))>:
  (lo,hi) = margin
  boundary_at(midpoint_guard(n,d,a,h),n,d,a,h,den_pos,{==},lo,hi)

def asymmetric(+n: Nat,+d: Nat,+a: Nat,+h: Nat,den_pos: N.lt(0n,d),
    raw: Move.Margins(True{},Nat.mul(Nat.mul(L.pow2(h),4n),Binary.edge(d,a)),Nat.mul(n,2n),Binary.edge(d,a),Nat.mul(2n,Binary.edge(d,a)))) ->
    Binary.Band<n,d,Bool.pick(Nat,midpoint_guard(n,d,a,h),Nat.add(h,a),Nat.add(h,1n+a))>:
  +m = L.pow2(h)
  +p = Binary.edge(d,a)
  +x = Nat.double(n)
  +c = Cell.center(m,Binary.edge(d,1n+a))
  +source = Nat.mul(Nat.mul(m,4n),p)
  +rhs : {source == c : Nat} = Equal.trans(Nat,source,Cell.center(m,Nat.double(p)),c,Transport.fine_center(m,p),
    Equal.cong(Nat,Nat,t => Cell.center(m,t),Nat.double(p),Binary.edge(d,1n+a),Equal.sym(Nat,Binary.edge(d,1n+a),Nat.double(p),Interval.next_stride(d,a))))
  +spread : {Nat.mul(2n,p) == Binary.edge(d,1n+a) : Nat} = Equal.trans(Nat,Nat.mul(2n,p),Nat.double(p),Binary.edge(d,1n+a),
    Transport.left_two(p),Equal.sym(Nat,Binary.edge(d,1n+a),Nat.double(p),Interval.next_stride(d,a)))
  boundary_margin(n,d,a,h,den_pos,
    (%rhs : Move.Margins(True{},_,x,p,Binary.edge(d,1n+a));
     %Transport.two(n) : Move.Margins(True{},source,_,p,Binary.edge(d,1n+a));
     %spread : Move.Margins(True{},source,Nat.mul(n,2n),p,_); raw))
