import Base
import ./decimal-fast-div10-proof.bend as D
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-cache-product-interval-proof.bend as Cell
import bend-mathlib@0.8.0.0/nat.bend as N

def cancel(+a: Nat,+b: Nat,+c: Nat,test: Bool,flag: {Nat.is_le(a,b) == test : Bool},h: N.le(Nat.add(a,c),Nat.add(b,c))) -> N.le(a,b):
  match test:
    case True{}: flag
    case False{}:
      +x = Nat.add(a,c)
      +y = Nat.add(b,c)
      +strict = N.add_lt_add_right(b,a,c,N.lt_of_not_le(a,b,flag))
      Empty.absurd(N.le(a,b),N.lt_irrefl(x)(N.lt_of_le_of_lt(x,y,x,h,strict)))

def reflect_le(+a: Nat,+b: Nat,+x: Nat,+y: Nat,inside: N.le(y,b),mid: N.le(Nat.add(a,b),Nat.add(x,y))) -> N.le(a,x):
  +p = Nat.add(a,y)
  +q = Nat.add(a,b)
  +r = Nat.add(x,y)
  cancel(a,x,y,Nat.is_le(a,x),{==},N.le_trans(p,q,r,N.add_le_add_left(y,b,a,inside),mid))

def reflect_lt(+a: Nat,+b: Nat,+x: Nat,+y: Nat,inside: N.lt(y,b),mid: N.le(Nat.add(a,b),Nat.add(x,y))) -> N.lt(a,x):
  +p = Nat.add(a,y)
  +q = Nat.add(a,b)
  +r = Nat.add(x,y)
  N.lt_of_add_lt_add_right(a,x,y,N.lt_of_lt_of_le(p,q,r,N.add_lt_add_left(y,b,a,inside),mid))

def reflect_upper_le(+a: Nat,+b: Nat,+x: Nat,+y: Nat,inside: N.le(a,y),mid: N.le(Nat.add(y,x),Nat.add(a,b))) -> N.le(x,b):
  +p = Nat.add(y,x)
  +q = Nat.add(a,b)
  +r = Nat.add(y,b)
  +h = N.le_trans(p,q,r,mid,N.add_le_add_right(a,y,b,inside))
  +h1 = Cell.le_left_at(Nat.add(x,y),p,r,N.add_comm(x,y),h)
  cancel(x,b,y,Nat.is_le(x,b),{==},Cell.le_right_at(Nat.add(x,y),r,Nat.add(b,y),N.add_comm(y,b),h1))

def reflect_upper_lt(+a: Nat,+b: Nat,+x: Nat,+y: Nat,inside: N.lt(a,y),mid: N.le(Nat.add(y,x),Nat.add(a,b))) -> N.lt(x,b):
  +p = Nat.add(y,x)
  +q = Nat.add(a,b)
  +r = Nat.add(y,b)
  +h = N.lt_of_le_of_lt(p,q,r,mid,N.add_lt_add_right(a,y,b,inside))
  +h1 = D.lt_at(Nat.add(x,y),p,r,N.add_comm(x,y),h)
  N.lt_of_add_lt_add_right(x,b,y,Floor.lt_right_at(Nat.add(x,y),r,Nat.add(b,y),N.add_comm(y,b),h1))

def Symmetric(even: Bool,+a: Nat,+b: Nat,+x: Nat) -> Type:
  match even:
    case True{}: N.le(a,x) & N.le(x,b)
    case False{}: N.lt(a,x) & N.lt(x,b)

def down(even: Bool,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+z: Nat,far: N.le(y,z),below: N.lt(x,b),
    mid: N.le(Nat.add(a,b),Nat.add(x,y)),sample: Symmetric(even,a,b,z)) -> Symmetric(even,a,b,x):
  match even:
    case True{}:
      (l,h) = sample
      (reflect_le(a,b,x,y,N.le_trans(y,z,b,far,h),mid),N.le_of_lt(x,b,below))
    case False{}:
      (l,h) = sample
      (reflect_lt(a,b,x,y,N.lt_of_le_of_lt(y,z,b,far,h),mid),below)

def up(even: Bool,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+z: Nat,far: N.le(z,x),above: N.lt(a,y),
    mid: N.le(Nat.add(x,y),Nat.add(a,b)),sample: Symmetric(even,a,b,z)) -> Symmetric(even,a,b,y):
  match even:
    case True{}:
      (l,h) = sample
      (N.le_of_lt(a,y,above),reflect_upper_le(a,b,y,x,N.le_trans(a,z,x,l,far),mid))
    case False{}:
      (l,h) = sample
      (above,reflect_upper_lt(a,b,y,x,N.lt_of_lt_of_le(a,z,x,l,far),mid))

def up_near(even: Bool,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+z: Nat,far: N.le(y,z),above: N.lt(a,y),
    sample: Symmetric(even,a,b,z)) -> Symmetric(even,a,b,y):
  match even:
    case True{}:
      (l,h) = sample
      (N.le_of_lt(a,y,above),N.le_trans(y,z,b,far,h))
    case False{}:
      (l,h) = sample
      (above,N.lt_of_le_of_lt(y,z,b,far,h))

def down_near(even: Bool,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+z: Nat,far: N.le(z,x),below: N.lt(x,b),
    sample: Symmetric(even,a,b,z)) -> Symmetric(even,a,b,x):
  match even:
    case True{}:
      (l,h) = sample
      (N.le_trans(a,z,x,l,far),N.le_of_lt(x,b,below))
    case False{}:
      (l,h) = sample
      (N.lt_of_lt_of_le(a,z,x,l,far),below)

def Choose(up: Bool,+x: Nat,+y: Nat) -> Nat:
  match up:
    case False{}: x
    case True{}: y

def Side(up: Bool,+cell: Nat,+between: Nat) -> Type:
  match up:
    case False{}: N.le(cell,between)
    case True{}: N.le(between,cell)

def select(upward: Bool,near: Bool,+even: Bool,+a: Nat,+b: Nat,+q: Nat,+z: Nat,+d: Nat,
    lt: {Nat.is_le(z,q) == near : Bool},below: N.lt(Nat.mul(q,d),b),above: N.lt(a,Nat.mul(1n+q,d)),
    side: Side(upward,Nat.add(a,b),Nat.add(Nat.mul(q,d),Nat.mul(1n+q,d))),sample: Symmetric(even,a,b,Nat.mul(z,d))) ->
    Symmetric(even,a,b,Choose(upward,Nat.mul(q,d),Nat.mul(1n+q,d))):
  match upward near:
    case False{} True{}: down_near(even,a,b,Nat.mul(q,d),Nat.mul(1n+q,d),Nat.mul(z,d),N.mul_le_mul_right(z,q,d,lt),below,sample)
    case True{} True{}: up(even,a,b,Nat.mul(q,d),Nat.mul(1n+q,d),Nat.mul(z,d),N.mul_le_mul_right(z,q,d,lt),above,side,sample)
    case False{} False{}:
      +far = N.succ_le_of_lt(q,z,N.lt_of_not_le(z,q,lt))
      down(even,a,b,Nat.mul(q,d),Nat.mul(1n+q,d),Nat.mul(z,d),N.mul_le_mul_right(1n+q,z,d,far),below,side,sample)
    case True{} False{}:
      +far = N.succ_le_of_lt(q,z,N.lt_of_not_le(z,q,lt))
      up_near(even,a,b,Nat.mul(q,d),Nat.mul(1n+q,d),Nat.mul(z,d),N.mul_le_mul_right(1n+q,z,d,far),above,sample)

def nearest(upward: Bool,+even: Bool,+a: Nat,+b: Nat,+q: Nat,+z: Nat,+d: Nat,
    below: N.lt(Nat.mul(q,d),b),above: N.lt(a,Nat.mul(1n+q,d)),
    side: Side(upward,Nat.add(a,b),Nat.add(Nat.mul(q,d),Nat.mul(1n+q,d))),sample: Symmetric(even,a,b,Nat.mul(z,d))) ->
    Symmetric(even,a,b,Nat.mul(Choose(upward,q,1n+q),d)):
  match upward:
    case False{}: select(False{},Nat.is_le(z,q),even,a,b,q,z,d,{==},below,above,side,sample)
    case True{}: select(True{},Nat.is_le(z,q),even,a,b,q,z,d,{==},below,above,side,sample)
