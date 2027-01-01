import Base
import bend-mathlib@0.8.0.0/nat.bend as N

# Each leaf takes one solve and at most three emits. A fork takes one
# solve and two emits, plus its two nonempty child segments.
type Plan is Data:
  Leaf{tail: Nat}
  Fork{left: Plan, right: Plan}

def mass(p: Plan) -> Nat:
  match p:
    case Leaf{n}: 1n+n
    case Fork{a,b}: Nat.add(mass(a),mass(b))

def jobs(p: Plan) -> Nat:
  match p:
    case Leaf{_}: 4n
    case Fork{a,b}: 3n+Nat.add(jobs(a),jobs(b))

def margins(+a: Nat,+b: Nat) -> {Nat.add(3n+a,3n+b) == 6n+Nat.add(a,b) : Nat}:
  %N.add_assoc(a,3n,b) : {Nat.add(3n,_) == 6n+Nat.add(a,b) : Nat}
  %N.add_comm(3n,a) : {Nat.add(3n,Nat.add(_,b)) == 6n+Nat.add(a,b) : Nat}
  {==}

def leaf(+n: Nat) -> N.le(7n,Nat.mul(8n,1n+n)):
  %Equal.sym(Nat,Nat.mul(8n,1n+n),Nat.add(Nat.mul(8n,1n),Nat.mul(8n,n)),N.mul_add(8n,1n,n)) : N.le(7n,_)
  N.le_trans(7n,8n,8n+Nat.mul(8n,n),{==},N.le_add_right(8n,Nat.mul(8n,n)))

def fork(+a: Nat,+b: Nat,+x: Nat,+y: Nat,ha: N.le(3n+x,Nat.mul(8n,a)),hb: N.le(3n+y,Nat.mul(8n,b))) ->
  N.le(6n+Nat.add(x,y),Nat.mul(8n,Nat.add(a,b))):
  %margins(x,y) : N.le(_,Nat.mul(8n,Nat.add(a,b)))
  %Equal.sym(Nat,Nat.mul(8n,Nat.add(a,b)),Nat.add(Nat.mul(8n,a),Nat.mul(8n,b)),N.mul_add(8n,a,b)) : N.le(Nat.add(3n+x,3n+y),_)
  N.add_le_add(3n+x,3n+y,Nat.mul(8n,a),Nat.mul(8n,b),ha,hb)

def budget(+p: Plan) -> N.le(3n+jobs(p),Nat.mul(8n,mass(p))):
  match p:
    case Leaf{n}: leaf(n)
    case Fork{+a,+b}: fork(mass(a),mass(b),jobs(a),jobs(b),budget(a),budget(b))

def enough(+p: Plan,+size: Nat,covered: N.le(mass(p),size)) -> N.le(jobs(p),Nat.add(Nat.mul(8n,size),8n)):
  +j = jobs(p)
  +n = Nat.mul(8n,mass(p))
  +s = Nat.mul(8n,size)
  N.le_trans(j,Nat.add(3n,j),Nat.add(s,8n),N.le_add_left(j,3n),
    N.le_trans(3n+j,n,Nat.add(s,8n),budget(p),
      N.le_trans(n,s,Nat.add(s,8n),N.mul_le_mul_left(mass(p),size,8n,covered),N.le_add_right(s,8n))))
