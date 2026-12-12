import Base
import ./sqrt-midpoint-proof.bend as Mid
import ./sqrt-binade-proof.bend as Edge
import ./sqrt-round-model.bend as Model
import ./sqrt-packed-cell-proof.bend as Cell
import ./sqrt-packed-result-proof.bend as Result
import ./sqrt-restoring-math-proof.bend as Root
import ./decimal-print-interval-proof.bend as End
import ./decimal-fast-floor-proof.bend as Strict
import ./restoring-prefix-proof.bend as Prefix
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def power(+b: Nat) -> Nat: L.pow2(Nat.double(b))

def SqrtWindow(+edge: Bool,+m: Nat,+b: Nat,+x: Nat,+even: Bool) -> Type:
  Model.lower(edge,m,power(b),x,even) & {End.below(even,x,Nat.mul(Mid.mid(m),power(b))) == True{} : Bool}

def kept(edge: Bool,+m: Nat,+b: Nat,+x: Nat,+n: Nat,+lo: Nat,+chart: {Nat.mul(n,power(b)) == x : Nat},
    zero: ({edge == True{} : Bool} -> {m == lo : Nat}),+pos: N.lt(0n,lo),
    floor: N.le(Root.square(Nat.double(lo)),n),interval: Mid.Uniform<n,m>) -> SqrtWindow(edge,m,b,x,Mid.even(m)):
  Mid.Uniform{left,right} = interval
  +s = power(b)
  +p = Field.pow2_pos(Nat.double(b))
  +even = Mid.even(m)
  (Cell.lower_kept(edge,m,n,x,s,even,chart,p,left,
    hit => Mid.lt_left(Edge.lower(m),Edge.lower(lo),Root.quad(n),Equal.cong(Nat,Nat,z => Edge.lower(z),m,lo,zero(hit)),Result.lower_binade(lo,n,pos,floor))),
   Cell.upper_kept(m,n,x,s,even,chart,p,right))

def even_double(+q: Nat) -> {Mid.even(Nat.double(q)) == True{} : Bool}:
  +d = Nat.double(q)
  +r = Nat.mul(q,2n)
  +a = Equal.trans(Nat,Nat.add(r,0n),r,d,N.add_zero(r),Equal.trans(Nat,r,Nat.mul(2n,q),d,N.mul_comm(q,2n),Prefix.double_span(q)))
  +zero = Equal.sym(Nat,0n,Nat.mod(d,2n),L.mod_unique(q,0n,d,2n,{==},a))
  Equal.cong(Nat,Bool,k => Bool.not(Nat.is_eq(k,1n)),Nat.mod(d,2n),0n,zero)

def carried_left(+m: Nat,+n: Nat,+k: Nat,+same: {k == Nat.double(m) : Nat},
    p: {End.below(Mid.even(k),Mid.lower(k),n) == True{} : Bool}) ->
    {End.below(True{},Mid.lower(Nat.double(m)),n) == True{} : Bool}:
  +eq = Equal.trans(Bool,Mid.even(k),Mid.even(Nat.double(m)),True{},Equal.cong(Nat,Bool,t => Mid.even(t),k,Nat.double(m),same),even_double(m))
  %eq : {End.below(_,Mid.lower(Nat.double(m)),n) == True{} : Bool}
  %same : {End.below(Mid.even(k),Mid.lower(_),n) == True{} : Bool}
  p

def bump(+b: Nat) -> {Root.quad(power(b)) == power(1n+b) : Nat}: {==}

def scale_lower(+m: Nat,+x: Nat,+s: Nat,+t: Nat,eq: {s == t : Nat},p: Model.lower(True{},m,s,x,True{})) -> Model.lower(True{},m,t,x,True{}):
  %eq : Model.lower(True{},m,_,x,True{})
  p

def carried(+m: Nat,+b: Nat,+x: Nat,+n: Nat,+k: Nat,+hi: Nat,+chart: {Nat.mul(n,power(b)) == x : Nat},
    k_eq: {k == Nat.double(m) : Nat},high: {hi == Nat.double(m) : Nat},ceiling: N.lt(n,Root.square(Nat.double(hi))),
    interval: Mid.Uniform<n,k>) -> SqrtWindow(True{},m,1n+b,x,True{}):
  Mid.Uniform{left,_} = interval
  +s = power(b)
  +t = Root.quad(s)
  +v = power(1n+b)
  +positive = Strict.lt_right_at(0n,L.pow2(Nat.double(1n+b)),t,Equal.sym(Nat,t,v,bump(b)),Field.pow2_pos(Nat.double(1n+b)))
  low = Cell.lower_carried(m,n,x,s,True{},chart,positive,carried_left(m,n,k,k_eq,left))
  +upper = Strict.lt_right_at(n,Edge.upper(hi),Edge.upper(Nat.double(m)),Equal.cong(Nat,Nat,z => Edge.upper(z),hi,Nat.double(m),high),Edge.upper_edge(hi,n,ceiling))
  +u = Nat.mul(Mid.mid(m),t)
  +w = Nat.mul(Mid.mid(m),v)
  (scale_lower(m,x,t,v,bump(b),low),Cell.at(True{},x,u,x,w,{==},Equal.cong(Nat,Nat,z => Nat.mul(Mid.mid(m),z),t,v,bump(b)),
    Cell.upper_carried(m,n,x,s,True{},chart,Field.pow2_pos(Nat.double(b)),upper)))
