import Base
import ./restoring-word-proof.bend as Word
import ./decimal-fast-floor-proof.bend as Strict
import bend-mathlib@0.8.0.0/nat.bend as N

def square(+n: Nat) -> Nat: Nat.mul(n,n)
def quad(+n: Nat) -> Nat: Nat.double(Nat.double(n))
def trial(+q: Nat) -> Nat: 1n+Nat.double(q)
def append(+n: Nat,+digit: Nat) -> Nat: Nat.add(quad(n),digit)

def State(+q: Nat,+r: Nat,+prefix: Nat) -> Type:
  {Nat.add(square(q),r) == prefix : Nat} & N.lt(r,trial(q))

def double_add(+a: Nat,+b: Nat) -> {Nat.double(Nat.add(a,b)) == Nat.add(Nat.double(a),Nat.double(b)) : Nat}:
  +t = Nat.add(a,b)
  %Equal.sym(Nat,Nat.double(t),Nat.add(t,t),N.double_eq_add(t)) : {_ == Nat.add(Nat.double(a),Nat.double(b)) : Nat}
  %Equal.sym(Nat,Nat.double(a),Nat.add(a,a),N.double_eq_add(a)) : {Nat.add(t,t) == Nat.add(_,Nat.double(b)) : Nat}
  %Equal.sym(Nat,Nat.double(b),Nat.add(b,b),N.double_eq_add(b)) : {Nat.add(t,t) == Nat.add(Nat.add(a,a),_) : Nat}
  Word.sum_pairs(a,b,a,b)

def quad_add(+a: Nat,+b: Nat) -> {quad(Nat.add(a,b)) == Nat.add(quad(a),quad(b)) : Nat}:
  +u = Nat.double(Nat.add(a,b))
  +v = Nat.add(Nat.double(a),Nat.double(b))
  Equal.trans(Nat,Nat.double(u),Nat.double(v),Nat.add(quad(a),quad(b)),
    Equal.cong(Nat,Nat,Nat.double,u,v,double_add(a,b)),double_add(Nat.double(a),Nat.double(b)))

def right_double(+a: Nat,+b: Nat) -> {Nat.mul(a,Nat.double(b)) == Nat.double(Nat.mul(a,b)) : Nat}:
  +u = Nat.mul(a,Nat.double(b))
  +v = Nat.mul(Nat.double(b),a)
  +x = Nat.mul(b,a)
  +y = Nat.mul(a,b)
  Equal.trans(Nat,u,v,Nat.double(y),N.mul_comm(a,Nat.double(b)),
    Equal.trans(Nat,v,Nat.double(x),Nat.double(y),N.double_mul_sym(b,a),Equal.cong(Nat,Nat,Nat.double,x,y,N.mul_comm(b,a))))

def square_double(+q: Nat) -> {square(Nat.double(q)) == quad(square(q)) : Nat}:
  +x = Nat.mul(Nat.double(q),q)
  +y = Nat.double(Nat.mul(q,q))
  Equal.trans(Nat,square(Nat.double(q)),Nat.double(x),Nat.double(y),right_double(Nat.double(q),q),
    Equal.cong(Nat,Nat,Nat.double,x,y,N.double_mul_sym(q,q)))

def add_succ_mul(+q: Nat) -> {Nat.mul(q,1n+q) == Nat.add(square(q),q) : Nat}:
  Equal.trans(Nat,Nat.mul(q,1n+q),Nat.mul(1n+q,q),Nat.add(square(q),q),N.mul_comm(q,1n+q),N.succ_mul(q,q))

def square_succ(+q: Nat) -> {square(1n+q) == Nat.add(square(q),trial(q)) : Nat}:
  +x = Nat.mul(q,1n+q)
  +y = square(q)
  %Equal.sym(Nat,square(1n+q),Nat.add(x,1n+q),N.succ_mul(q,1n+q)) : {_ == Nat.add(y,trial(q)) : Nat}
  %Equal.sym(Nat,x,Nat.add(y,q),add_succ_mul(q)) : {Nat.add(_,1n+q) == Nat.add(y,trial(q)) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(y,q),1n+q),Nat.add(y,Nat.add(q,1n+q)),N.add_assoc(y,q,1n+q)) : {_ == Nat.add(y,trial(q)) : Nat}
  %Equal.sym(Nat,Nat.add(q,1n+q),1n+Nat.add(q,q),N.add_succ(q,q)) : {Nat.add(y,_) == Nat.add(y,trial(q)) : Nat}
  %N.double_eq_add(q) : {Nat.add(y,1n+_) == Nat.add(y,trial(q)) : Nat}
  {==}

def expanded(+q: Nat,+r: Nat,+p: Nat,+digit: Nat,ledger: {Nat.add(square(q),r) == p : Nat}) ->
    {Nat.add(square(Nat.double(q)),append(r,digit)) == append(p,digit) : Nat}:
  +a = quad(square(q))
  +b = quad(r)
  +x = Nat.add(square(q),r)
  +t = Nat.add(a,b)
  +y = quad(x)
  +z = quad(p)
  %Equal.sym(Nat,square(Nat.double(q)),a,square_double(q)) : {Nat.add(_,Nat.add(b,digit)) == Nat.add(z,digit) : Nat}
  Equal.trans(Nat,Nat.add(a,Nat.add(b,digit)),Nat.add(t,digit),Nat.add(z,digit),N.add_assoc_sym(a,b,digit),
    Equal.cong(Nat,Nat,k => Nat.add(k,digit),t,z,Equal.trans(Nat,t,y,z,Equal.sym(Nat,y,t,quad_add(square(q),r)),Equal.cong(Nat,Nat,k => quad(k),x,p,ledger))))

def unchanged(+q: Nat,+r: Nat,+p: Nat,+digit: Nat,ledger: {Nat.add(square(q),r) == p : Nat},small: N.lt(append(r,digit),trial(Nat.double(q)))) ->
    State(Nat.double(q),append(r,digit),append(p,digit)):
  (expanded(q,r,p,digit,ledger),small)

def bumped_ledger(+q: Nat,+r: Nat,+p: Nat,+digit: Nat,+rem: Nat,
    ledger: {Nat.add(square(q),r) == p : Nat},sub: {Nat.add(rem,trial(Nat.double(q))) == append(r,digit) : Nat}) ->
    {Nat.add(square(1n+Nat.double(q)),rem) == append(p,digit) : Nat}:
  +root = Nat.double(q)
  +a = square(root)
  +t = trial(root)
  +w = Nat.add(t,rem)
  +x = append(r,digit)
  +v = append(p,digit)
  %Equal.sym(Nat,square(1n+root),Nat.add(a,t),square_succ(root)) : {Nat.add(_,rem) == v : Nat}
  Equal.trans(Nat,Nat.add(Nat.add(a,t),rem),Nat.add(a,w),v,N.add_assoc(a,t,rem),
    Equal.trans(Nat,Nat.add(a,w),Nat.add(a,x),v,
      Equal.cong(Nat,Nat,k => Nat.add(a,k),w,x,Equal.trans(Nat,w,Nat.add(rem,t),x,N.add_comm(t,rem),sub)),expanded(q,r,p,digit,ledger)))

def quad_le(+a: Nat,+b: Nat,+p: N.le(a,b)) -> N.le(quad(a),quad(b)):
  +x = Nat.double(a)
  +y = Nat.double(b)
  +h : N.le(x,y) =
    (%Equal.sym(Nat,x,Nat.add(a,a),N.double_eq_add(a)) : N.le(_,y);
     %Equal.sym(Nat,y,Nat.add(b,b),N.double_eq_add(b)) : N.le(Nat.add(a,a),_);
     N.add_le_add(a,a,b,b,p,p))
  %Equal.sym(Nat,Nat.double(x),Nat.add(x,x),N.double_eq_add(x)) : N.le(_,Nat.double(y))
  %Equal.sym(Nat,Nat.double(y),Nat.add(y,y),N.double_eq_add(y)) : N.le(Nat.add(x,x),_)
  N.add_le_add(x,x,y,y,h,h)

def next_trial(+q: Nat) -> {Nat.add(quad(q),4n) == Nat.add(trial(1n+q),trial(q)) : Nat}:
  +d = Nat.double(q)
  +x = Nat.add(d,d)
  +lift = Equal.trans(Nat,Nat.add(x,4n),Nat.add(4n,x),4n+x,N.add_comm(x,4n),{==})
  +tail = Equal.trans(Nat,Nat.add(3n+d,1n+d),3n+Nat.add(d,1n+d),4n+x,{==},
    Equal.cong(Nat,Nat,k => 3n+k,Nat.add(d,1n+d),1n+x,N.add_succ(d,d)))
  Equal.trans(Nat,Nat.add(quad(q),4n),4n+x,Nat.add(trial(1n+q),trial(q)),
    Equal.trans(Nat,Nat.add(quad(q),4n),Nat.add(x,4n),4n+x,
      Equal.cong(Nat,Nat,k => Nat.add(k,4n),quad(q),x,N.double_eq_add(d)),lift),
    Equal.sym(Nat,Nat.add(trial(1n+q),trial(q)),4n+x,tail))

def append_bound(+q: Nat,+r: Nat,+digit: Nat,r_fit: N.lt(r,trial(q)),digit_fit: N.lt(digit,4n)) ->
    N.lt(append(r,digit),Nat.add(trial(1n+Nat.double(q)),trial(Nat.double(q)))):
  +t = Nat.double(q)
  +a = quad(r)
  +b = quad(t)
  +src = append(r,digit)
  +mid = Nat.add(b,digit)
  +hi = Nat.add(b,4n)
  +cap = Nat.add(trial(1n+t),trial(t))
  +le = N.add_le_add_right(a,b,digit,quad_le(r,t,N.le_of_lt_succ(r,t,r_fit)))
  Strict.lt_right_at(src,hi,cap,next_trial(t),N.lt_of_le_of_lt(src,mid,hi,le,N.add_lt_add_left(digit,4n,b,digit_fit)))

def bumped(+q: Nat,+r: Nat,+p: Nat,+digit: Nat,+rem: Nat,
    ledger: {Nat.add(square(q),r) == p : Nat},r_fit: N.lt(r,trial(q)),digit_fit: N.lt(digit,4n),
    +sub: {Nat.add(rem,trial(Nat.double(q))) == append(r,digit) : Nat}) ->
    State(1n+Nat.double(q),rem,append(p,digit)):
  +t = trial(Nat.double(q))
  +k = trial(1n+Nat.double(q))
  +hi : N.lt(Nat.add(rem,t),Nat.add(k,t)) =
    (%Equal.sym(Nat,Nat.add(rem,t),append(r,digit),sub) : N.lt(_,Nat.add(k,t)); append_bound(q,r,digit,r_fit,digit_fit))
  (bumped_ledger(q,r,p,digit,rem,ledger,sub),N.lt_of_add_lt_add_right(rem,k,t,hi))
