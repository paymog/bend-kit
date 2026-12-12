import Base
import ./decimal-generator-proof.bend as Gen
import ./decimal-render-layout-proof.bend as Layout
import bend-mathlib@0.8.0.0/nat.bend as N

def grid_append(xs: List<&2,U32>,+ys: List<&2,U32>) ->
    {Gen.grid(Layout.append(xs,ys)) == Nat.mul(Gen.grid(xs),Gen.grid(ys)) : Nat}:
  match xs:
    case Nil{}: Equal.sym(Nat,Nat.mul(1n,Gen.grid(ys)),Gen.grid(ys),N.one_mul(Gen.grid(ys)))
    case Con{d,+t}:
      +a = Gen.grid(t)
      +b = Gen.grid(ys)
      +p = Gen.grid(Layout.append(t,ys))
      Equal.trans(Nat,Nat.mul(10n,p),Nat.mul(10n,Nat.mul(a,b)),Nat.mul(Nat.mul(10n,a),b),
        Equal.cong(Nat,Nat,x => Nat.mul(10n,x),p,Nat.mul(a,b),grid_append(t,ys)),
        Equal.sym(Nat,Nat.mul(Nat.mul(10n,a),b),Nat.mul(10n,Nat.mul(a,b)),N.mul_assoc(10n,a,b)))

def digits_step(+x: Nat,+a: Nat,+b: Nat,+z: Nat,+q: Nat) ->
    {Nat.add(Nat.mul(x,Nat.mul(a,b)),Nat.add(Nat.mul(z,b),q)) == Nat.add(Nat.mul(Nat.add(Nat.mul(x,a),z),b),q) : Nat}:
  +p = Nat.mul(x,a)
  +l = Nat.mul(p,b)
  +r = Nat.mul(z,b)
  +h = Nat.add(l,r)
  +k = Nat.mul(Nat.add(p,z),b)
  %N.mul_assoc(x,a,b) : {Nat.add(_,Nat.add(r,q)) == Nat.add(k,q) : Nat}
  Equal.trans(Nat,Nat.add(l,Nat.add(r,q)),Nat.add(h,q),Nat.add(k,q),
    Equal.sym(Nat,Nat.add(h,q),Nat.add(l,Nat.add(r,q)),N.add_assoc(l,r,q)),
    Equal.cong(Nat,Nat,j => Nat.add(j,q),h,k,Equal.sym(Nat,k,h,N.add_mul(p,z,b))))

def append_step(+d: U32,+xs: List<&2,U32>,+ys: List<&2,U32>,
    grid: {Gen.grid(Layout.append(xs,ys)) == Nat.mul(Gen.grid(xs),Gen.grid(ys)) : Nat},
    digits: {Gen.digits(Layout.append(xs,ys)) == Nat.add(Nat.mul(Gen.digits(xs),Gen.grid(ys)),Gen.digits(ys)) : Nat}) ->
    {Gen.digits(Layout.append(d <> xs,ys)) == Nat.add(Nat.mul(Gen.digits(d <> xs),Gen.grid(ys)),Gen.digits(ys)) : Nat}:
  +x = U32.to_nat(d)
  +a = Gen.grid(xs)
  +b = Gen.grid(ys)
  +z = Gen.digits(xs)
  +q = Gen.digits(ys)
  +r = Gen.grid(Layout.append(xs,ys))
  +s = Gen.digits(Layout.append(xs,ys))
  +t = Nat.add(Nat.mul(Nat.add(Nat.mul(x,a),z),b),q)
  %Equal.sym(Nat,r,Nat.mul(a,b),grid) : {Nat.add(Nat.mul(x,_),s) == t : Nat}
  %Equal.sym(Nat,s,Nat.add(Nat.mul(z,b),q),digits) : {Nat.add(Nat.mul(x,Nat.mul(a,b)),_) == t : Nat}
  digits_step(x,a,b,z,q)

def digits_append(xs: List<&2,U32>,+ys: List<&2,U32>) ->
    {Gen.digits(Layout.append(xs,ys)) == Nat.add(Nat.mul(Gen.digits(xs),Gen.grid(ys)),Gen.digits(ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+d,+t}: append_step(d,t,ys,grid_append(t,ys),digits_append(t,ys))

def zeros(n: Nat) -> {Gen.digits(Layout.zeros(n)) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p: zeros(p)

def same_digits(n: Nat,ds: List<&2,U32>) -> {Layout.append(Layout.take(n,ds),Layout.drop(n,ds)) == ds : List<&2,U32>}:
  match n ds:
    case 0n _: {==}
    case 1n+p Nil{}: {==}
    case 1n+p Con{+d,+t}:
      Equal.cong(List<&2,U32>,List<&2,U32>,s => d <> s,Layout.append(Layout.take(p,t),Layout.drop(p,t)),t,same_digits(p,t))

def grid_length(ds: List<&2,U32>) -> {Gen.grid(ds) == Nat.pow(10n,List.length(&2,U32,ds)) : Nat}:
  match ds:
    case Nil{}: {==}
    case Con{d,+t}:
      Equal.cong(Nat,Nat,p => Nat.mul(10n,p),Gen.grid(t),Nat.pow(10n,List.length(&2,U32,t)),grid_length(t))

def zeros_grid(n: Nat) -> {Gen.grid(Layout.zeros(n)) == Nat.pow(10n,n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat,Nat,j => Nat.mul(10n,j),Gen.grid(Layout.zeros(p)),Nat.pow(10n,p),zeros_grid(p))

def zeros_before(+n: Nat,+ds: List<&2,U32>) -> {Gen.digits(Layout.append(Layout.zeros(n),ds)) == Gen.digits(ds) : Nat}:
  +v = Gen.digits(Layout.append(Layout.zeros(n),ds))
  %zeros(n) : {v == Nat.add(Nat.mul(_,Gen.grid(ds)),Gen.digits(ds)) : Nat}
  digits_append(Layout.zeros(n),ds)

def zeros_after_at(+ds: List<&2,U32>,+n: Nat,+p: Nat,
    grid: {Gen.grid(Layout.zeros(n)) == p : Nat}) -> {Gen.digits(Layout.append(ds,Layout.zeros(n))) == Nat.mul(Gen.digits(ds),p) : Nat}:
  +v = Gen.digits(Layout.append(ds,Layout.zeros(n)))
  +a = Gen.digits(ds)
  +b = Gen.grid(Layout.zeros(n))
  +d = Gen.digits(Layout.zeros(n))
  +m = Nat.mul(a,b)
  Equal.trans(Nat,v,Nat.add(m,d),Nat.mul(a,p),digits_append(ds,Layout.zeros(n)),
    Equal.trans(Nat,Nat.add(m,d),m,Nat.mul(a,p),
      (%Equal.sym(Nat,d,0n,zeros(n)) : {Nat.add(m,_) == m : Nat}; N.add_zero(m)),
      Equal.cong(Nat,Nat,j => Nat.mul(a,j),b,p,grid)))

def zeros_after(+ds: List<&2,U32>,+n: Nat) ->
    {Gen.digits(Layout.append(ds,Layout.zeros(n))) == Nat.mul(Gen.digits(ds),Nat.pow(10n,n)) : Nat}:
  zeros_after_at(ds,n,Nat.pow(10n,n),zeros_grid(n))
