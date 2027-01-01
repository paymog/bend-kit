import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-retained-proof.bend as Order
import ./decimal-fast-quotient-room-proof.bend as Room
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./decimal-fast-window-proof.bend as Window
import ./decimal-fast-symmetric-proof.bend as Sym
import ./decimal-fast-clamp-proof.bend as Clamp
import ./decimal-fast-div10-proof.bend as D
import ./decimal-cache-product-interval-proof.bend as Cell
import bend-mathlib@0.8.0.0/nat.bend as N

type ExactWindow<-even: Bool,-a: Nat,-b: Nat,-d: Nat,-lo: Nat,-hi: Nat> is Type:
  ExactWindow{
    lower: @+x: Nat -> N.le(lo,x) -> Window.AsLower(even,a,Nat.mul(x,d)),
    upper: @+x: Nat -> N.le(x,hi) -> Window.AsUpper(even,Nat.mul(x,d),b),
    from_lower: @+x: Nat -> Window.AsLower(even,a,Nat.mul(x,d)) -> N.le(lo,x),
    from_upper: @+x: Nat -> Window.AsUpper(even,Nat.mul(x,d),b) -> N.le(x,hi)}

def to_cell(even: Bool,+a: Nat,+b: Nat,+x: Nat,lo: Window.AsLower(even,a,x),hi: Window.AsUpper(even,x,b)) -> Sym.Symmetric(even,a,b,x):
  match even:
    case True{}: (lo,hi)
    case False{}: (lo,hi)

def from_cell(even: Bool,+a: Nat,+b: Nat,+x: Nat,proof: Sym.Symmetric(even,a,b,x)) -> Window.AsLower(even,a,x) & Window.AsUpper(even,x,b):
  match even:
    case True{}: proof
    case False{}: proof

def scale_lo(even: Bool,+a: Nat,+x: Nat,+y: Nat,eq: {x == y : Nat},h: Window.AsLower(even,a,x)) -> Window.AsLower(even,a,y):
  %eq : Window.AsLower(even,a,_)
  h

def scale_hi(even: Bool,+b: Nat,+x: Nat,+y: Nat,eq: {x == y : Nat},h: Window.AsUpper(even,x,b)) -> Window.AsUpper(even,y,b):
  %eq : Window.AsUpper(even,_,b)
  h

def next(+even: Bool,+a: Nat,+b: Nat,+d: Nat,+lo: Nat,+hi: Nat,+l: Nat,+h: Nat,
    old: ExactWindow<even,a,b,d,lo,hi>,
    l_up: @+x: Nat -> N.le(l,x) -> N.le(lo,Nat.mul(x,10n)),h_up: @+x: Nat -> N.le(x,h) -> N.le(Nat.mul(x,10n),hi),
    l_down: @+x: Nat -> N.le(lo,Nat.mul(x,10n)) -> N.le(l,x),h_down: @+x: Nat -> N.le(Nat.mul(x,10n),hi) -> N.le(x,h)) ->
    ExactWindow<even,a,b,Nat.mul(10n,d),l,h>:
  ExactWindow{lower,upper,from_lower,from_upper} = old
  ExactWindow{
    +x => ok => scale_lo(even,a,Nat.mul(Nat.mul(x,10n),d),Nat.mul(x,Nat.mul(10n,d)),N.mul_assoc(x,10n,d),lower(Nat.mul(x,10n),l_up(x,ok))),
    +x => ok => scale_hi(even,b,Nat.mul(Nat.mul(x,10n),d),Nat.mul(x,Nat.mul(10n,d)),N.mul_assoc(x,10n,d),upper(Nat.mul(x,10n),h_up(x,ok))),
    +x => ok => l_down(x,from_lower(Nat.mul(x,10n),scale_lo(even,a,Nat.mul(x,Nat.mul(10n,d)),Nat.mul(Nat.mul(x,10n),d),
      Equal.sym(Nat,Nat.mul(Nat.mul(x,10n),d),Nat.mul(x,Nat.mul(10n,d)),N.mul_assoc(x,10n,d)),ok))),
    +x => ok => h_down(x,from_upper(Nat.mul(x,10n),scale_hi(even,b,Nat.mul(x,Nat.mul(10n,d)),Nat.mul(Nat.mul(x,10n),d),
      Equal.sym(Nat,Nat.mul(Nat.mul(x,10n),d),Nat.mul(x,Nat.mul(10n,d)),N.mul_assoc(x,10n,d)),ok)))}

def lower_scale(zero: Bool,+lo: Nat,+l: Nat,+r: Nat,+x: Nat,
    rank: {D.push(10n,l,r) == lo : Nat},z: {zero == Nat.is_eq(r,0n) : Bool},fit: N.lt(r,10n),ok: N.le(Clamp.select(Bool.not(zero),l),x)) ->
    N.le(lo,Nat.mul(x,10n)):
  match zero:
    case True{}: Window.lower_step(lo,l,r,x,True{},rank,z,fit,Cell.le_left_at(Nat.add(l,0n),l,x,N.add_zero(l),ok))
    case False{}: Window.lower_step(lo,l,r,x,False{},rank,z,fit,Cell.le_left_at(Nat.add(l,1n),1n+l,x,N.add_comm(l,1n),ok))

def rank_left(+even: Bool,+a: Nat,+b: Nat,+d: Nat,+lo: Nat,+l: Nat,+hi: Nat,rank: {lo == l : Nat},
    proof: ExactWindow<even,a,b,d,l,hi>) -> ExactWindow<even,a,b,d,lo,hi>:
  %Equal.sym(Nat,lo,l,rank) : ExactWindow<even,a,b,d,_,hi>
  proof

def packed(+even: Bool,+a: Nat,+b: Nat,+d: Nat,+cap: Nat,+l: F.W2,+h: F.W2,low: F.W2 & U32,high: F.W2 & U32,
    le: D.Exact(cap,l,low),he: D.Exact(cap,h,high),+word: {L.pow2(32n) == cap : Nat},old: ExactWindow<even,a,b,d,W.rank(cap,l),W.rank(cap,h)>) ->
    ExactWindow<even,a,b,Nat.mul(10n,d),W.rank(cap,Window.Ceiling(low)),W.rank(cap,Window.FastQuot(high))>:
  (+x,+xr) = low
  (+y,+yr) = high
  (+xl,+x_fit) = le
  (+yl,+y_fit) = he
  +l0 = W.rank(cap,l)
  +h0 = W.rank(cap,h)
  +p = W.rank(cap,x)
  +q = W.rank(cap,y)
  +zero = U32.is_zero(xr)
  +inc = Bool.not(zero)
  +p2 = Clamp.select(inc,p)
  +p3 = F.Fast.inc(inc,x)
  room = Room.from_parts(cap,l,x,xr,word,xl)
  +inc_eq = Clamp.rank_increment(cap,inc,x,p3,Clamp.increment(inc,cap,x,Order.local_width(32n,cap,word),room))
  rank_left(even,a,b,Nat.mul(10n,d),W.rank(cap,p3),p2,q,inc_eq,
    next(even,a,b,d,l0,h0,p2,q,old,
      +n => ok => lower_scale(zero,l0,p,U32.to_nat(xr),n,xl,L.u32_is_eq_nat(xr,0),x_fit,ok),
      +n => ok => Window.upper_step(h0,q,U32.to_nat(yr),n,yl,ok),
      +n => ok => Window.lower_back(zero,l0,p,U32.to_nat(xr),n,xl,L.u32_is_eq_nat(xr,0),ok),
      +n => ok => Window.upper_back(q,n,U32.to_nat(yr),h0,yl,y_fit,ok)))

def strict_lower(even: Bool,+a: Nat,+x: Nat,lt: N.lt(a,x)) -> Window.AsLower(even,a,x):
  match even:
    case True{}: N.le_of_lt(a,x,lt)
    case False{}: lt

def strict_upper(even: Bool,+x: Nat,+b: Nat,lt: N.lt(x,b)) -> Window.AsUpper(even,x,b):
  match even:
    case True{}: N.le_of_lt(x,b,lt)
    case False{}: lt

def SymmetricRound(near: Bool,+up: Bool,+a: Nat,+b: Nat,+q: Nat,+d: Nat) -> Type:
  match near:
    case True{}: Unit
    case False{}: Sym.Side(up,Nat.add(a,b),Nat.add(Nat.mul(q,d),Nat.mul(1n+q,d)))

def cell_lift(+even: Bool,+a: Nat,+b: Nat,+d: Nat,+n: Nat,+out: Nat,eq: {out == n : Nat},
    proof: Sym.Symmetric(even,a,b,Nat.mul(n,d))) -> Sym.Symmetric(even,a,b,Nat.mul(out,d)):
  %Equal.sym(Nat,out,n,eq) : Sym.Symmetric(even,a,b,Nat.mul(_,d))
  proof

def cell_finish(up: Bool,+even: Bool,+a: Nat,+b: Nat,+d: Nat,+q: Nat,+out: Nat,rank: {out == Clamp.select(up,q) : Nat},
    inside: Sym.Symmetric(even,a,b,Nat.mul(Sym.Choose(up,q,1n+q),d))) -> Sym.Symmetric(even,a,b,Nat.mul(out,d)):
  match up:
    case False{}: cell_lift(even,a,b,d,q,out,rank,inside)
    case True{}: cell_lift(even,a,b,d,1n+q,out,rank,inside)

def cell(+even: Bool,+a: Nat,+b: Nat,+d: Nat,+lo: Nat,+hi: Nat,+x: Nat,
    lower: @+v: Nat -> N.le(lo,v) -> Window.AsLower(even,a,Nat.mul(v,d)),
    upper: @+v: Nat -> N.le(v,hi) -> Window.AsUpper(even,Nat.mul(v,d),b),
    inside: Clamp.Inside(lo,x,hi)) -> Sym.Symmetric(even,a,b,Nat.mul(x,d)):
  (l,h) = inside
  to_cell(even,a,b,Nat.mul(x,d),lower(x,l),upper(x,h))

def selected_cell(near: Bool,+even: Bool,+up: Bool,+a: Nat,+b: Nat,+d: Nat,+cap: Nat,+l: F.W2,+h: F.W2,+c: F.W2,+word: {L.pow2(32n) == cap : Nat},
    room: Clamp.HighRoom(cap,c),nonempty: N.le(W.rank(cap,l),W.rank(cap,h)),
    below: N.lt(Nat.mul(W.rank(cap,c),d),b),above: N.lt(a,Nat.mul(1n+W.rank(cap,c),d)),
    symmetry: SymmetricRound(near,up,a,b,W.rank(cap,c),d),window: ExactWindow<even,a,b,d,W.rank(cap,l),W.rank(cap,h)>) ->
    Sym.Symmetric(even,a,b,Nat.mul(W.rank(cap,F.Fast.inc(F.Fast.round.in(near,l,h,c,up),c)),d)):
  match near:
    case True{}:
      ExactWindow{lower,upper,low,high} = window
      +q = W.rank(cap,c)
      +l0 = W.rank(cap,l)
      +h0 = W.rank(cap,h)
      +x = W.rank(cap,F.Fast.inc(F.Fast.round.in(True{},l,h,c,up),c))
      cell(even,a,b,d,l0,h0,x,lower,upper,
        Clamp.actual(cap,l,c,h,up,word,room,nonempty,low(1n+q,strict_lower(even,a,Nat.mul(1n+q,d),above)),high(q,strict_upper(even,Nat.mul(q,d),b,below))))
    case False{}:
      ExactWindow{low,high,_,_} = window
      +l0 = W.rank(cap,l)
      +q = W.rank(cap,c)
      +next = F.Fast.inc(up,c)
      +rank = Clamp.rank_increment(cap,up,c,next,Clamp.increment(up,cap,c,Order.local_width(32n,cap,word),room))
      sample = to_cell(even,a,b,Nat.mul(l0,d),low(l0,N.le_refl(l0)),high(l0,nonempty))
      cell_finish(up,even,a,b,d,q,W.rank(cap,next),rank,Sym.nearest(up,even,a,b,q,l0,d,below,above,symmetry,sample))
