import Base
import ./decimal-render-cursor-proof.bend as Cursor
import ./decimal-render-layout-proof.bend as Layout
import ./decimal-render-value-proof.bend as Value
import ./trunc-proof.bend as Trunc
import bend-mathlib@0.8.0.0/nat.bend as N

def len(+ds: List<&2,U32>) -> Nat: List.length(&2,U32,ds)

def zeros(n: Nat) -> {len(Layout.zeros(n)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p: Equal.cong(Nat,Nat,z => 1n+z,len(Layout.zeros(p)),p,zeros(p))

def append(a: List<&2,U32>,+b: List<&2,U32>) -> {len(Layout.append(a,b)) == Nat.add(len(a),len(b)) : Nat}:
  match a:
    case Nil{}: {==}
    case Con{d,+t}: Equal.cong(Nat,Nat,z => 1n+z,len(Layout.append(t,b)),Nat.add(len(t),len(b)),append(t,b))

def take(n: Nat,ds: List<&2,U32>,fit: N.le(n,len(ds))) -> {len(Layout.take(n,ds)) == n : Nat}:
  match n ds:
    case 0n _: {==}
    case 1n+ +p Nil{}: Empty.absurd({0n == 1n+p : Nat},Trunc.false_true(fit))
    case 1n+ +p Con{d,+t}: Equal.cong(Nat,Nat,z => 1n+z,len(Layout.take(p,t)),p,take(p,t,fit))

def drop_after(+n: Nat,+ds: List<&2,U32>,fit: N.le(n,len(ds))) -> {Nat.add(n,len(Layout.drop(n,ds))) == len(ds) : Nat}:
  +a = Layout.take(n,ds)
  +b = Layout.drop(n,ds)
  +p = Nat.add(len(a),len(b))
  +q = Nat.add(n,len(b))
  +s = Layout.append(a,b)
  Equal.trans(Nat,q,p,len(ds),
    Equal.cong(Nat,Nat,z => Nat.add(z,len(b)),n,len(a),Equal.sym(Nat,len(a),n,take(n,ds,fit))),
    Equal.trans(Nat,p,len(s),len(ds),Equal.sym(Nat,len(s),p,append(a,b)),
      Equal.cong(List<&2,U32>,Nat,j => len(j),s,ds,Value.same_digits(n,ds))))

# The scanner's exponent uses a signed pair a-b. The emitted coefficient can
# acquire z trailing zeros; the original coefficient has len significant places.
def Ledger(+z: Nat,+a: Nat,+b: Nat,+l: Nat,+k: Nat) -> Type:
  {Nat.add(Nat.add(Nat.add(z,a),l),400n) == Nat.add(b,k) : Nat}

def small(+l: Nat,+pad: Nat,+k: Nat,eq: {Nat.add(pad,k) == 400n : Nat}) -> Ledger(0n,0n,Nat.add(pad,l),l,k):
  Equal.trans(Nat,Nat.add(l,400n),Nat.add(l,Nat.add(pad,k)),Nat.add(Nat.add(pad,l),k),
    Equal.cong(Nat,Nat,z => Nat.add(l,z),400n,Nat.add(pad,k),Equal.sym(Nat,Nat.add(pad,k),400n,eq)),
    Equal.trans(Nat,Nat.add(l,Nat.add(pad,k)),Nat.add(pad,Nat.add(l,k)),Nat.add(Nat.add(pad,l),k),Cursor.add_swap(l,pad,k),
      Equal.sym(Nat,Nat.add(Nat.add(pad,l),k),Nat.add(pad,Nat.add(l,k)),N.add_assoc(pad,l,k))))

def split(+l: Nat,+whole: Nat,+frac: Nat,+k: Nat,count: {Nat.add(whole,frac) == l : Nat},
    cursor: {Nat.add(whole,400n) == k : Nat}) -> Ledger(0n,0n,frac,l,k):
  +x = Nat.add(whole,frac)
  +y = Nat.add(whole,400n)
  Equal.trans(Nat,Nat.add(l,400n),Nat.add(x,400n),Nat.add(frac,k),
    Equal.cong(Nat,Nat,z => Nat.add(z,400n),l,x,Equal.sym(Nat,x,l,count)),
    Equal.trans(Nat,Nat.add(x,400n),Nat.add(whole,Nat.add(frac,400n)),Nat.add(frac,k),N.add_assoc(whole,frac,400n),
      Equal.trans(Nat,Nat.add(whole,Nat.add(frac,400n)),Nat.add(frac,y),Nat.add(frac,k),Cursor.add_swap(whole,frac,400n),
        Equal.cong(Nat,Nat,z => Nat.add(frac,z),y,k,cursor))))

def padded(+l: Nat,+pad: Nat,+whole: Nat,+k: Nat,count: {Nat.add(pad,l) == whole : Nat},
    cursor: {Nat.add(whole,400n) == k : Nat}) -> Ledger(1n+pad,0n,1n,l,k):
  %Equal.sym(Nat,Nat.add(pad,0n),pad,N.add_zero(pad)) : {1n+Nat.add(Nat.add(_,l),400n) == 1n+k : Nat}
  Equal.cong(Nat,Nat,z => 1n+z,Nat.add(Nat.add(pad,l),400n),k,
    Equal.trans(Nat,Nat.add(Nat.add(pad,l),400n),Nat.add(whole,400n),k,
      Equal.cong(Nat,Nat,z => Nat.add(z,400n),Nat.add(pad,l),whole,count),cursor))

def one_bias(+frac: Nat) -> {Nat.add(1n+frac,400n) == Nat.add(frac,401n) : Nat}:
  Cursor.add_start(frac,400n)

def sci_pos(+n: Nat,+frac: Nat,+k: Nat,place: {Nat.add(n,401n) == k : Nat}) -> Ledger(0n,n,frac,1n+frac,k):
  +l = Nat.add(n,1n+frac)
  +p = Nat.add(1n+frac,400n)
  +q = Nat.add(n,401n)
  +first = Equal.trans(Nat,Nat.add(l,400n),Nat.add(n,p),Nat.add(n,Nat.add(frac,401n)),
    N.add_assoc(n,1n+frac,400n),Equal.cong(Nat,Nat,z => Nat.add(n,z),p,Nat.add(frac,401n),one_bias(frac)))
  Equal.trans(Nat,Nat.add(l,400n),Nat.add(n,Nat.add(frac,401n)),Nat.add(frac,k),first,
    Equal.trans(Nat,Nat.add(n,Nat.add(frac,401n)),Nat.add(frac,q),Nat.add(frac,k),Cursor.add_swap(n,frac,401n),
      Equal.cong(Nat,Nat,z => Nat.add(frac,z),q,k,place)))

def sci_neg(+n: Nat,+frac: Nat,+k: Nat,place: {Nat.add(n,k) == 401n : Nat}) -> Ledger(0n,0n,Nat.add(frac,n),1n+frac,k):
  +a = Nat.add(frac,401n)
  +b = Nat.add(frac,Nat.add(n,k))
  Equal.trans(Nat,Nat.add(1n+frac,400n),a,Nat.add(Nat.add(frac,n),k),one_bias(frac),
    Equal.trans(Nat,a,b,Nat.add(Nat.add(frac,n),k),
      Equal.cong(Nat,Nat,z => Nat.add(frac,z),401n,Nat.add(n,k),Equal.sym(Nat,Nat.add(n,k),401n,place)),
      Equal.sym(Nat,Nat.add(Nat.add(frac,n),k),b,N.add_assoc(frac,n,k))))
