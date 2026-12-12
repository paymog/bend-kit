import Base
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-rational-round-proof.bend as Rational
import ./decimal-order-proof.bend as Order
import ./decimal-retained-proof.bend as Scale
import ./round-even-proof.bend as Even
import ./round-remainder-proof.bend as Rem
import ../lemmas/perfect.bend as Perfect
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def doubled(+q: Nat,+d: Nat) -> {Cell.center(q,d) == Nat.double(Nat.mul(q,d)) : Nat}:
  +e = Nat.double(d)
  Equal.trans(Nat,Cell.center(q,d),Nat.mul(q,e),Nat.double(Nat.mul(q,d)),
    Equal.cong(Nat,Nat,x => Nat.mul(q,x),Nat.add(d,d),e,Equal.sym(Nat,e,Nat.add(d,d),N.double_eq_add(d))),
    N.mul_double(q,d))

def preserve_tag(c: Cmp) -> {Word.cmp.fin(False{},False{},c) == c : Cmp}:
  match c:
    case LT{}: {==}
    case GT{}: {==}
    case EQ{}: {==}

def compare_double(+x: Nat,+y: Nat) -> {Nat.cmp(Nat.double(x),Nat.double(y)) == Nat.cmp(x,y) : Cmp}:
  Equal.trans(Cmp,Nat.cmp(Nat.double(x),Nat.double(y)),Word.cmp.fin(False{},False{},Nat.cmp(x,y)),Nat.cmp(x,y),
    Perfect.ncff(x,y),preserve_tag(Nat.cmp(x,y)))

def compare_shift(+q: Nat,+half: Nat,+r: Nat) ->
    {Nat.cmp(Nat.double(Nat.add(Nat.mul(q,Nat.double(half)),r)),Cell.midpoint(q,Nat.double(half))) == Nat.cmp(r,half) : Cmp}:
  +span = Nat.double(half)
  +p = Nat.mul(q,span)
  +b = Nat.double(p)
  +pr = Nat.add(p,r)
  +dc = Nat.add(b,Nat.double(r))
  %Equal.sym(Nat,Nat.double(pr),dc,N.double_add(p,r)) : {Nat.cmp(_,Cell.midpoint(q,span)) == Nat.cmp(r,half) : Cmp}
  %Equal.sym(Nat,Cell.center(q,span),b,doubled(q,span)) : {Nat.cmp(dc,Nat.add(_,span)) == Nat.cmp(r,half) : Cmp}
  Equal.trans(Cmp,Nat.cmp(dc,Nat.add(b,span)),Nat.cmp(Nat.double(r),span),Nat.cmp(r,half),
    Equal.sym(Cmp,Nat.cmp(Nat.double(r),span),Nat.cmp(dc,Nat.add(b,span)),Order.same_prefix(b,Nat.double(r),span)),compare_double(r,half))

def mul_pos(+a: Nat,+b: Nat,ap: N.lt(0n,a),bp: N.lt(0n,b)) -> N.lt(0n,Nat.mul(a,b)):
  %N.zero_mul(b) : N.lt(_,Nat.mul(a,b))
  Scale.scale_strict(0n,a,b,bp,ap)

def floor(+q: Nat,+d: Nat,+r: Nat) -> N.le(Cell.center(q,d),Nat.double(Nat.add(Nat.mul(q,d),r))):
  +p = Nat.mul(q,d)
  %Equal.sym(Nat,Cell.center(q,d),Nat.double(p),doubled(q,d)) : N.le(_,Nat.double(Nat.add(p,r)))
  N.double_le_double(p,Nat.add(p,r),N.le_add_right(p,r))

def ceil(+q: Nat,+d: Nat,+r: Nat,fit: N.lt(r,d)) -> N.lt(Nat.double(Nat.add(Nat.mul(q,d),r)),Cell.center(1n+q,d)):
  +p = Nat.mul(q,d)
  +x = Nat.add(p,r)
  %Equal.sym(Nat,Cell.center(1n+q,d),Nat.double(Nat.mul(1n+q,d)),doubled(1n+q,d)) : N.lt(Nat.double(x),_)
  N.double_lt_double(x,Nat.mul(1n+q,d),
    (%Equal.sym(Nat,Nat.mul(1n+q,d),Nat.add(p,d),N.succ_mul(q,d)) : N.lt(x,_); N.add_lt_add_left(r,d,p,fit)))

def exact(+q: Nat,+m: Nat,+lo: Nat,+half: Nat,+d: Nat,+r: Nat,+sticky: Bool,
    +dp: N.lt(0n,d),+hp: N.lt(0n,half),+small: N.lt(lo,Nat.double(half)),+fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    cell: Cell.Cell(Bool.not(Cell.odd(m)),m,
      Nat.double(Nat.add(Nat.mul(q,Nat.double(Nat.mul(half,d))),Nat.add(Nat.mul(lo,d),r))),Nat.double(Nat.mul(half,d)))) ->
    {Nat.add(q,L.scale(Even.nearest(Nat.cmp(lo,half),False{},Cell.odd(q),sticky),1n)) == m : Nat}:
  +h = Nat.mul(half,d)
  +span = Nat.double(h)
  +rest = Nat.add(Nat.mul(lo,d),r)
  +x = Nat.double(Nat.add(Nat.mul(q,span),rest))
  +rp : N.lt(rest,span) = (%Equal.sym(Nat,span,Nat.mul(Nat.double(half),d),N.double_mul(half,d)) : N.lt(rest,_);
    Rem.rem_lt(d,lo,r,Nat.double(half),small,fit))
  +direct = Even.nearest(Nat.cmp(lo,half),False{},Cell.odd(q),sticky)
  +offset = Even.nearest(Nat.cmp(rest,h),False{},Cell.odd(q),False{})
  %Equal.sym(Bool,direct,offset,Rational.exact(lo,half,d,r,Cell.odd(q),sticky,dp,fit,loss)) : {Nat.add(q,L.scale(_,1n)) == m : Nat}
  %compare_shift(q,h,rest) : {Nat.add(q,L.scale(Even.nearest(_,False{},Cell.odd(q),False{}),1n)) == m : Nat}
  Cell.choose(q,m,x,span,N.double_lt_double(0n,h,mul_pos(half,d,hp,dp)),floor(q,span,rest),ceil(q,span,rest,rp),cell)
