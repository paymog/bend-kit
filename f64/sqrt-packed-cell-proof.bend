import Base
import ./sqrt-midpoint-proof.bend as Mid
import ./sqrt-binade-proof.bend as Edge
import ./sqrt-restoring-math-proof.bend as Root
import ./sqrt-round-model.bend as Model
import ./decimal-print-interval-proof.bend as End
import ./decimal-retained-proof.bend as Scale
import bend-mathlib@0.8.0.0/nat.bend as N

def scaled(even: Bool,+a: Nat,+b: Nat,+s: Nat,pos: N.lt(0n,s),fit: {End.below(even,a,b) == True{} : Bool}) ->
    {End.below(even,Nat.mul(a,s),Nat.mul(b,s)) == True{} : Bool}:
  match even:
    case False{}: Scale.scale_strict(a,b,s,pos,fit)
    case True{}: N.mul_le_mul_right(a,b,s,fit)

def at(+even: Bool,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+ea: {a == c : Nat},+eb: {b == d : Nat},
    ok: {End.below(even,a,b) == True{} : Bool}) -> {End.below(even,c,d) == True{} : Bool}:
  %ea : {End.below(even,_,d) == True{} : Bool}
  %eb : {End.below(even,a,_) == True{} : Bool}
  ok

def scaled_quad(+n: Nat,+s: Nat) -> {Nat.mul(n,Root.quad(s)) == Root.quad(Nat.mul(n,s)) : Nat}:
  +d = Nat.mul(n,Nat.double(s))
  +z = Nat.double(Nat.mul(n,s))
  Equal.trans(Nat,Nat.mul(n,Root.quad(s)),Nat.double(d),Nat.double(z),Root.right_double(n,Nat.double(s)),
    Equal.cong(Nat,Nat,Nat.double,d,z,Root.right_double(n,s)))

def quad_product(+n: Nat,+s: Nat) -> {Nat.mul(Root.quad(n),s) == Root.quad(Nat.mul(n,s)) : Nat}:
  +d = Nat.mul(Nat.double(n),s)
  +z = Nat.double(Nat.mul(n,s))
  Equal.trans(Nat,Nat.mul(Root.quad(n),s),Nat.double(d),Nat.double(z),N.double_mul_sym(Nat.double(n),s),
    Equal.cong(Nat,Nat,Nat.double,d,z,N.double_mul_sym(n,s)))

def upper_kept(+m: Nat,+n: Nat,+x: Nat,+s: Nat,+even: Bool,conversion: {Nat.mul(n,s) == x : Nat},pos: N.lt(0n,s),
    fit: {End.below(even,n,Mid.mid(m)) == True{} : Bool}) -> {End.below(even,x,Nat.mul(Mid.mid(m),s)) == True{} : Bool}:
  +b = Nat.mul(Mid.mid(m),s)
  at(even,Nat.mul(n,s),b,x,b,conversion,{==},scaled(even,n,Mid.mid(m),s,pos,fit))

def lower_kept(edge: Bool,+m: Nat,+n: Nat,+x: Nat,+s: Nat,+even: Bool,conversion: {Nat.mul(n,s) == x : Nat},pos: N.lt(0n,s),
    regular: {End.below(even,Mid.lower(m),n) == True{} : Bool},sharp: ({edge == True{} : Bool} -> N.lt(Edge.lower(m),Root.quad(n)))) ->
    Model.lower(edge,m,s,x,even):
  match edge:
    case False{}:
      +a = Nat.mul(Mid.lower(m),s)
      at(even,a,Nat.mul(n,s),a,x,{==},conversion,scaled(even,Mid.lower(m),n,s,pos,regular))
    case True{}:
      +a = Nat.mul(Edge.lower(m),s)
      +q = Root.quad(n)
      +b = Nat.mul(q,s)
      +eq = Equal.trans(Nat,b,Root.quad(Nat.mul(n,s)),Root.quad(x),quad_product(n,s),Equal.cong(Nat,Nat,z => Root.quad(z),Nat.mul(n,s),x,conversion))
      at(even,a,b,a,Root.quad(x),{==},eq,scaled(even,Edge.lower(m),q,s,pos,Mid.strict(even,Edge.lower(m),q,sharp({==}))))

def lower_carried(+m: Nat,+n: Nat,+x: Nat,+s: Nat,+even: Bool,+conversion: {Nat.mul(n,s) == x : Nat},pos: N.lt(0n,Root.quad(s)),
    fit: {End.below(even,Mid.lower(Nat.double(m)),n) == True{} : Bool}) -> Model.lower(True{},m,Root.quad(s),x,even):
  +a = Edge.lower(m)
  +b = Nat.mul(n,Root.quad(s))
  +eq = Equal.trans(Nat,b,Root.quad(Nat.mul(n,s)),Root.quad(x),scaled_quad(n,s),Equal.cong(Nat,Nat,z => Root.quad(z),Nat.mul(n,s),x,conversion))
  at(even,Nat.mul(a,Root.quad(s)),b,Nat.mul(a,Root.quad(s)),Root.quad(x),{==},eq,scaled(even,a,n,Root.quad(s),pos,fit))

def upper_carried(+m: Nat,+n: Nat,+x: Nat,+s: Nat,+even: Bool,+conversion: {Nat.mul(n,s) == x : Nat},pos: N.lt(0n,s),
    fit: N.lt(n,Edge.upper(Nat.double(m)))) -> {End.below(even,x,Nat.mul(Mid.mid(m),Root.quad(s))) == True{} : Bool}:
  +u : Nat = 1n+Nat.double(m)
  +a = Edge.upper(Nat.double(m))
  +b = Mid.mid(m)
  +v = Nat.mul(a,s)
  +p = Nat.mul(b,Root.quad(s))
  +eq = Equal.trans(Nat,v,Nat.mul(Root.quad(b),s),p,
    Equal.cong(Nat,Nat,t => Nat.mul(t,s),a,Root.quad(b),Root.square_double(u)),
    Equal.trans(Nat,Nat.mul(Root.quad(b),s),Root.quad(Nat.mul(b,s)),p,quad_product(b,s),
      Equal.sym(Nat,p,Root.quad(Nat.mul(b,s)),scaled_quad(b,s))))
  at(even,Nat.mul(n,s),v,x,p,conversion,eq,scaled(even,n,a,s,pos,Mid.strict(even,n,a,fit)))
