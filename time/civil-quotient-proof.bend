import Base
import bend-mathlib@0.8.0.0/nat.bend as N

def lower(+b: Nat,+x: Nat,+q: Nat,h: N.le(Nat.mul(q,1n+b),x)) -> N.le(q,Nat.div(x,1n+b)):
  %N.le_div_iff_mul_le_sym(q,x,b) : {_ == True{} : Bool}
  h

def lower.mul(+b: Nat,+x: Nat,+q: Nat,h: N.le(q,Nat.div(x,1n+b))) -> N.le(Nat.mul(q,1n+b),x):
  %N.le_div_iff_mul_le(q,x,b) : {_ == True{} : Bool}
  h

def upper(+b: Nat,+x: Nat,+q: Nat,h: N.lt(x,Nat.mul(q,1n+b))) -> N.lt(Nat.div(x,1n+b),q):
  +no = N.not_le_of_lt(x,Nat.mul(q,1n+b),h)
  N.lt_of_not_le(q,Nat.div(x,1n+b),(%N.le_div_iff_mul_le_sym(q,x,b) : {_ == False{} : Bool}; no))

def upper.mul(+b: Nat,+x: Nat,+q: Nat,h: N.lt(Nat.div(x,1n+b),q)) -> N.lt(x,Nat.mul(q,1n+b)):
  +no = N.not_le_of_lt(Nat.div(x,1n+b),q,h)
  N.lt_of_not_le(Nat.mul(q,1n+b),x,(%N.le_div_iff_mul_le(q,x,b) : {_ == False{} : Bool}; no))

def exact(+b: Nat,+x: Nat,+q: Nat,lo: N.le(Nat.mul(q,1n+b),x),hi: N.lt(x,Nat.mul(1n+q,1n+b))) -> {Nat.div(x,1n+b) == q : Nat}:
  +c = Nat.div(x,1n+b)
  N.le_antisymm(c,q,N.le_of_lt_succ(c,q,upper(b,x,1n+q,hi)),lower(b,x,q,lo))

def scale(+n: Nat,+k: Nat) -> {Nat.mul(1n+n,k) == Nat.add(Nat.mul(n,k),k) : Nat}:
  N.succ_mul(n,k)

def start(+m: Nat) -> Nat:
  Nat.div(Nat.add(Nat.mul(m,153n),2n),5n)

def index(+d: Nat) -> Nat:
  Nat.div(Nat.add(Nat.mul(d,5n),2n),153n)

def month.lower(+a: Nat,+b: Nat,h: N.lt(Nat.add(a,2n),Nat.add(b,5n))) -> N.le(a,Nat.add(b,2n)):
  +lhs = Nat.add(a,2n)
  +rhs = Nat.add(Nat.add(b,2n),2n)
  +larger = Nat.add(b,5n)
  +e = Equal.trans(Nat,1n+rhs,1n+Nat.add(b,4n),larger,
    Equal.cong(Nat,Nat,k => 1n+k,rhs,Nat.add(b,4n),N.add_assoc(b,2n,2n)),N.add_succ_sym(b,4n))
  +lt : N.lt(lhs,1n+rhs) = (%Equal.sym(Nat,1n+rhs,larger,e) : N.lt(lhs,_); h)
  %N.add_le_add_iff_right_sym(a,Nat.add(b,2n),2n) : {_ == True{} : Bool}
  N.le_of_lt_succ(lhs,rhs,lt)

def month.upper(+a: Nat,+b: Nat,h: N.le(Nat.add(b,5n),Nat.add(a,2n))) -> N.lt(Nat.add(b,2n),a):
  +lo = Nat.add(b,2n)
  +x = Nat.add(b,5n)
  +y = Nat.add(a,2n)
  +from = Nat.add(lo,2n)
  +e = Equal.trans(Nat,1n+from,1n+Nat.add(b,4n),x,
    Equal.cong(Nat,Nat,k => 1n+k,from,Nat.add(b,4n),N.add_assoc(b,2n,2n)),N.add_succ_sym(b,4n))
  +le : N.le(1n+from,y) = (%Equal.sym(Nat,1n+from,x,e) : N.le(_,y); h)
  %N.add_lt_add_iff_right_sym(lo,a,2n) : {_ == True{} : Bool}
  N.lt_of_succ_le(from,y,le)

def month(+m: Nat,+d: Nat,lo: N.le(start(m),d),hi: N.lt(d,start(1n+m))) -> {index(d) == m : Nat}:
  +a = Nat.mul(m,153n)
  +b = Nat.mul(d,5n)
  +next = Nat.mul(1n+m,153n)
  +lower = upper.mul(4n,Nat.add(a,2n),1n+d,N.lt_of_le_of_lt(start(m),d,1n+d,lo,N.lt_succ_self(d)))
  +upper = lower.mul(4n,Nat.add(next,2n),1n+d,N.succ_le_of_lt(d,start(1n+m),hi))
  +low : N.lt(Nat.add(a,2n),Nat.add(b,5n)) = (%scale(d,5n) : N.lt(Nat.add(a,2n),_); lower)
  +high : N.le(Nat.add(b,5n),Nat.add(next,2n)) = (%scale(d,5n) : N.le(_,Nat.add(next,2n)); upper)
  exact(152n,Nat.add(b,2n),m,month.lower(a,b,low),month.upper(next,b,high))
