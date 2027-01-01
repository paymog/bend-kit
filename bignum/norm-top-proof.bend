import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def disjoint(b: Bool) -> Data:
  match b:
    case True{}: Unit
    case False{}: Empty

def contradiction(e: {True{} == False{} : Bool}) -> Empty:
  %e : disjoint(_)
  Unit{}

def nonzero.nat(n: Nat,e: {Nat.is_eq(n,0n) == False{} : Bool}) -> N.lt(0n,n):
  match n:
    case 0n: Empty.absurd(N.lt(0n,0n),contradiction(e))
    case 1n+k: {==}

def nonzero(+x: U32,z: {U32.is_zero(x) == False{} : Bool}) -> N.lt(0n,U32.to_nat(x)):
  +n = U32.to_nat(x)
  nonzero.nat(n,Equal.trans(Bool,Nat.is_eq(n,0n),U32.is_zero(x),False{},
    Equal.sym(Bool,U32.is_zero(x),Nat.is_eq(n,0n),L.u32_is_eq_nat(x,0)),z))

def lone(z: Bool,+x: U32,h: {U32.is_zero(x) == z : Bool}) -> M.top.ok(B.Mag.lone(z,x)):
  match z:
    case True{}: Unit{}
    case False{}: nonzero(x,h)

def cons(+x: U32,xs: M.Limbs,h: M.top.ok(xs)) -> M.top.ok(B.Mag.cons(x,xs)):
  match xs:
    case Nil{}: lone(U32.is_zero(x),x,{==})
    case y <> t: h

def norm(xs: M.Limbs) -> M.top.ok(B.Mag.norm(xs)):
  match xs:
    case Nil{}: Unit{}
    case x <> +t: cons(x,B.Mag.norm(t),norm(t))
