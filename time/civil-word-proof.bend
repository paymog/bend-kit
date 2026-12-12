import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def map2(~T: Data,~f: Nat -> Nat -> T,+a: Nat,+b: Nat,+x: Nat,+y: Nat,e: {a == x : Nat},g: {b == y : Nat}) -> {f(a,b) == f(x,y) : T}:
  Equal.trans(T,f(a,b),f(x,b),f(x,y),Equal.cong(Nat,T,v => f(v,b),a,x,e),Equal.cong(Nat,T,v => f(x,v),b,y,g))

def add(+a: U32,+b: U32,+x: Nat,+y: Nat,+cap: Nat,hcap: {cap == L.pow2(32n) : Nat},e: {U32.to_nat(a) == x : Nat},g: {U32.to_nat(b) == y : Nat},
  fit: N.lt(Nat.add(x,y),cap)) -> {U32.to_nat(U32.add(a,b)) == Nat.add(x,y) : Nat}:
  +s = Nat.add(U32.to_nat(a),U32.to_nat(b))
  +t = Nat.add(x,y)
  +eq = map2(Nat,Nat.add,U32.to_nat(a),U32.to_nat(b),x,y,e,g)
  +bound : N.lt(s,L.pow2(32n)) = (%hcap : N.lt(s,_); %Equal.sym(Nat,s,t,eq) : N.lt(_,cap); fit)
  Equal.trans(Nat,U32.to_nat(U32.add(a,b)),s,t,L.u32_add_nat(a,b,bound),eq)

def mul(+a: U32,+b: U32,+x: Nat,+y: Nat,+cap: Nat,hcap: {cap == L.pow2(32n) : Nat},e: {U32.to_nat(a) == x : Nat},g: {U32.to_nat(b) == y : Nat},
  fit: N.lt(Nat.mul(x,y),cap)) -> {U32.to_nat(U32.mul(a,b)) == Nat.mul(x,y) : Nat}:
  +s = Nat.mul(U32.to_nat(a),U32.to_nat(b))
  +t = Nat.mul(x,y)
  +eq = map2(Nat,u => v => Nat.mul(u,v),U32.to_nat(a),U32.to_nat(b),x,y,e,g)
  +bound : N.lt(s,L.pow2(32n)) = (%hcap : N.lt(s,_); %Equal.sym(Nat,s,t,eq) : N.lt(_,cap); fit)
  Equal.trans(Nat,U32.to_nat(U32.mul(a,b)),s,t,L.u32_mul_nat(a,b,bound),eq)

def sub(+a: U32,+b: U32,+x: Nat,+y: Nat,+e: {U32.to_nat(a) == x : Nat},+g: {U32.to_nat(b) == y : Nat},
  fit: N.le(y,x)) -> {U32.to_nat(U32.sub(a,b)) == Nat.sub(x,y) : Nat}:
  +s = Nat.sub(U32.to_nat(a),U32.to_nat(b))
  +t = Nat.sub(x,y)
  +bound : N.le(U32.to_nat(b),U32.to_nat(a)) = (%Equal.sym(Nat,U32.to_nat(a),x,e) : N.le(U32.to_nat(b),_); %Equal.sym(Nat,U32.to_nat(b),y,g) : N.le(_,x); fit)
  Equal.trans(Nat,U32.to_nat(U32.sub(a,b)),s,t,L.u32_sub_nat(a,b,bound),map2(Nat,Nat.sub,U32.to_nat(a),U32.to_nat(b),x,y,e,g))

def div(+a: U32,+b: U32,+x: Nat,+y: Nat,e: {U32.to_nat(a) == x : Nat},+g: {U32.to_nat(b) == y : Nat},pos: N.lt(0n,y)) ->
  {U32.to_nat(U32.div(a,b)) == Nat.div(x,y) : Nat}:
  +s = Nat.div(U32.to_nat(a),U32.to_nat(b))
  +positive : N.lt(0n,U32.to_nat(b)) = (%Equal.sym(Nat,U32.to_nat(b),y,g) : N.lt(0n,_); pos)
  Equal.trans(Nat,U32.to_nat(U32.div(a,b)),s,Nat.div(x,y),L.u32_div_nat(a,b,positive),map2(Nat,Nat.div,U32.to_nat(a),U32.to_nat(b),x,y,e,g))

def mod(+a: U32,+b: U32,+x: Nat,+y: Nat,e: {U32.to_nat(a) == x : Nat},+g: {U32.to_nat(b) == y : Nat},pos: N.lt(0n,y)) ->
  {U32.to_nat(U32.mod(a,b)) == Nat.mod(x,y) : Nat}:
  +s = Nat.mod(U32.to_nat(a),U32.to_nat(b))
  +positive : N.lt(0n,U32.to_nat(b)) = (%Equal.sym(Nat,U32.to_nat(b),y,g) : N.lt(0n,_); pos)
  Equal.trans(Nat,U32.to_nat(U32.mod(a,b)),s,Nat.mod(x,y),L.u32_mod_nat(a,b,positive),map2(Nat,Nat.mod,U32.to_nat(a),U32.to_nat(b),x,y,e,g))

def lt(+a: U32,+b: U32,+x: Nat,+y: Nat,e: {U32.to_nat(a) == x : Nat},g: {U32.to_nat(b) == y : Nat}) -> {U32.is_lt(a,b) == Nat.is_lt(x,y) : Bool}:
  Equal.trans(Bool,U32.is_lt(a,b),Nat.is_lt(U32.to_nat(a),U32.to_nat(b)),Nat.is_lt(x,y),L.u32_is_lt_nat(a,b),map2(Bool,Nat.is_lt,U32.to_nat(a),U32.to_nat(b),x,y,e,g))

def le(+a: U32,+b: U32,+x: Nat,+y: Nat,e: {U32.to_nat(a) == x : Nat},g: {U32.to_nat(b) == y : Nat}) -> {U32.is_le(a,b) == Nat.is_le(x,y) : Bool}:
  Equal.trans(Bool,U32.is_le(a,b),Nat.is_le(U32.to_nat(a),U32.to_nat(b)),Nat.is_le(x,y),L.u32_is_le_nat(a,b),map2(Bool,Nat.is_le,U32.to_nat(a),U32.to_nat(b),x,y,e,g))
