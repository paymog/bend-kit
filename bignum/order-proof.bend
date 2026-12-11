import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./add-limbs-proof.bend as A
import bend-mathlib@0.8.0.0/u32.bend as U

def Order(c: Cmp,+x: Nat,+y: Nat) -> Data:
  match c:
    case LT{}: N.lt(x,y)
    case EQ{}: {x == y : Nat}
    case GT{}: N.lt(y,x)

def word(c: Cmp,+x: U32,+y: U32,e: {U32.cmp(x,y) == c : Cmp}) -> Order(c,U32.to_nat(x),U32.to_nat(y)):
  match c:
    case LT{}:
      %L.u32_is_lt_nat(x,y) : {_ == True{} : Bool}
      %Equal.sym(Cmp,U32.cmp(x,y),LT{},e) : {Cmp.is_lt(_) == True{} : Bool}
      {==}
    case EQ{}:
      N.eq_of_is_eq(U32.to_nat(x),U32.to_nat(y),
        (%L.u32_is_eq_nat(x,y) : {_ == True{} : Bool}; %Equal.sym(Cmp,U32.cmp(x,y),EQ{},e) : {Cmp.is_eq(_) == True{} : Bool}; {==}))
    case GT{}:
      %N.is_gt_eq_is_lt(U32.to_nat(x),U32.to_nat(y)) : {_ == True{} : Bool}
      %U.u32_is_gt_to_nat(x,y) : {_ == True{} : Bool}
      %Equal.sym(Cmp,U32.cmp(x,y),GT{},e) : {Cmp.is_gt(_) == True{} : Bool}
      {==}

def radix.succ(+r: Nat,+n: Nat) -> {Nat.mul(r,1n+n) == Nat.add(r,Nat.mul(r,n)) : Nat}:
  Equal.trans(Nat,Nat.mul(r,1n+n),Nat.mul(1n+n,r),Nat.add(r,Nat.mul(r,n)),N.mul_comm(r,1n+n),
    Equal.cong(Nat,Nat,v => Nat.add(r,v),Nat.mul(n,r),Nat.mul(r,n),N.mul_comm(n,r)))

def lift_lt(+radix: Nat,+x: Nat,+y: Nat,+a: Nat,+b: Nat,dx: N.lt(x,radix),hi: N.lt(a,b)) ->
  N.lt(Nat.add(x,Nat.mul(radix,a)),Nat.add(y,Nat.mul(radix,b))):
  +ra = Nat.mul(radix,a)
  +rb = Nat.mul(radix,b)
  +lim = Nat.add(radix,ra)
  +top = Nat.add(y,rb)
  N.lt_of_lt_of_le(Nat.add(x,ra),lim,top,N.add_lt_add_right(x,radix,ra,dx),
    N.le_trans(lim,rb,top,A.le.rewrite(Nat.mul(radix,1n+a),lim,rb,radix.succ(radix,a),
      N.mul_le_mul_left(1n+a,b,radix,N.succ_le_of_lt(a,b,hi))),N.le_add_left(rb,y)))

def fold_same(c: Cmp,+k: Nat,+x: Nat,+y: Nat,d: Order(c,x,y)) ->
  Order(c,Nat.add(x,k),Nat.add(y,k)):
  match c:
    case LT{}: N.add_lt_add_right(x,y,k,d)
    case EQ{}: Equal.cong(Nat,Nat,v => Nat.add(v,k),x,y,d)
    case GT{}: N.add_lt_add_right(y,x,k,d)

def fold_eq(+c: Cmp,+radix: Nat,+x: Nat,+y: Nat,+a: Nat,+b: Nat,e: {a == b : Nat},d: Order(c,x,y)) ->
  Order(c,Nat.add(x,Nat.mul(radix,a)),Nat.add(y,Nat.mul(radix,b))):
  %Equal.sym(Nat,a,b,e) : Order(c,Nat.add(x,Nat.mul(radix,_)),Nat.add(y,Nat.mul(radix,b)))
  fold_same(c,Nat.mul(radix,b),x,y,d)

def fold(hi: Cmp,lo: Cmp,+radix: Nat,+x: Nat,+y: Nat,+a: Nat,+b: Nat,
  hx: N.lt(x,radix),hy: N.lt(y,radix),tails: Order(hi,a,b),heads: Order(lo,x,y)) ->
  Order(B.Mag.then(hi,lo),Nat.add(x,Nat.mul(radix,a)),Nat.add(y,Nat.mul(radix,b))):
  match hi:
    case LT{}: lift_lt(radix,x,y,a,b,hx,tails)
    case EQ{}: fold_eq(lo,radix,x,y,a,b,tails,heads)
    case GT{}: lift_lt(radix,y,x,b,a,hy,tails)

def top.tail(x: U32,+xs: M.Limbs,h: M.top.ok(x <> xs)) -> M.top.ok(xs):
  match xs:
    case Nil{}: Unit{}
    case y <> ys: h

def digit(+base: U32,+r: Nat,+x: U32,e: {U32.to_nat(base) == r : Nat},h: N.lt(U32.to_nat(x),U32.to_nat(base))) -> N.lt(U32.to_nat(x),r):
  %e : N.lt(U32.to_nat(x),_)
  h

def compare(+base: U32,+radix: Nat,+e: {U32.to_nat(base) == radix : Nat},+pos: N.lt(0n,radix),
  +xs: M.Limbs,+ys: M.Limbs,dx: M.digits(base,xs),dy: M.digits(base,ys),tx: M.top.ok(xs),ty: M.top.ok(ys)) ->
  Order(B.Mag.cmp(xs,ys),M.value(radix,xs),M.value(radix,ys)):
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} y <> b: M.positive(radix,b,y,pos,ty)
    case x <> a Nil{}: M.positive(radix,a,x,pos,tx)
    case +x <> +a +y <> +b:
      (xd,xt) = dx
      (yd,yt) = dy
      fold(B.Mag.cmp(a,b),U32.cmp(x,y),radix,U32.to_nat(x),U32.to_nat(y),M.value(radix,a),M.value(radix,b),
        digit(base,radix,x,e,xd),digit(base,radix,y,e,yd),compare(base,radix,e,pos,a,b,xt,yt,top.tail(x,a,tx),top.tail(y,b,ty)),word(U32.cmp(x,y),x,y,{==}))
