import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./round-remainder-proof.bend as Order
import ./trunc-proof.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def canonical(xs: List<&2,U32>,+base: Nat) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{x,t}: N.lt(U32.to_nat(x),base) & N.lt(0n,Big.value(base,Con{x,t})) & canonical(t,base)

def nonzero(n: Nat,h: {Nat.is_eq(n,0n) == False{} : Bool}) -> N.lt(0n,n):
  match n:
    case 0n: Empty.absurd(N.lt(0n,0n),T.false_true(Equal.sym(Bool,True{},False{},h)))
    case 1n+p: {==}

def lone_canonical(z: Bool,+base: Nat,+x: U32,e: {U32.is_zero(x) == z : Bool},digit: N.lt(U32.to_nat(x),base)) ->
    canonical(F.Big.lone(z,x),base):
  match z:
    case True{}: Unit{}
    case False{}:
      +v = U32.to_nat(x)
      neq : {Nat.is_eq(v,0n) == False{} : Bool} =
        (%L.u32_is_eq_nat(x,0) : {_ == False{} : Bool}; e)
      (digit,(%Equal.sym(Nat,Big.value(base,Con{x,Nil{}}),v,Big.limb(base,x)) : N.lt(0n,_); nonzero(v,neq)),Unit{})

def cons_canonical(t: List<&2,U32>,+base: Nat,+x: U32,xd: N.lt(U32.to_nat(x),base),bp: N.lt(0n,base),tail: canonical(t,base)) ->
    canonical(F.Big.cons(x,t),base):
  match t:
    case Nil{}: lone_canonical(U32.is_zero(x),base,x,{==},xd)
    case Con{+y,+ys}:
      (+yd,+positive,rest) = tail
      +v = Big.value(base,Con{y,ys})
      +p = Nat.mul(v,base)
      +d = U32.to_nat(x)
      hi : N.lt(0n,Nat.add(p,d)) = (%N.zero_mul(base) : N.lt(_,Nat.add(p,d)); Order.rem_gt(base,v,d,0n,bp,positive))
      (xd,hi,(yd,positive,rest))

def norm(+xs: List<&2,U32>,+base: Nat,+bp: N.lt(0n,base),valid: Big.limbs(xs,base)) -> canonical(F.Big.norm(xs),base):
  match xs:
    case Nil{}: Unit{}
    case Con{+x,+t}:
      (xd,td) = valid
      cons_canonical(F.Big.norm(t),base,x,xd,bp,norm(t,base,bp,td))

def same_prefix(c: Nat,+a: Nat,+b: Nat) -> {Nat.cmp(a,b) == Nat.cmp(Nat.add(c,a),Nat.add(c,b)) : Cmp}:
  match c:
    case 0n: {==}
    case 1n+p: same_prefix(p,a,b)

def lo_before(+a: Nat,+b: Nat,+x: Nat,+y: Nat,+base: Nat,h: N.lt(a,b),digit: N.lt(x,base)) ->
    N.lt(Nat.add(Nat.mul(a,base),x),Nat.add(Nat.mul(b,base),y)):
  +p = Nat.mul(b,base)
  N.lt_of_lt_of_le(Nat.add(Nat.mul(a,base),x),p,Nat.add(p,y),Order.rem_lt(base,a,x,b,h,digit),N.le_add_right(p,y))

def cmp_pair(hi: Cmp,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+base: Nat,e: {Nat.cmp(a,b) == hi : Cmp},
    xd: N.lt(x,base),yd: N.lt(y,base)) ->
    {F.Big.then(hi,Nat.cmp(x,y)) == Nat.cmp(Nat.add(Nat.mul(a,base),x),Nat.add(Nat.mul(b,base),y)) : Cmp}:
  match hi:
    case EQ{}:
      +same = Order.eq_cmp(a,b,e)
      %Equal.sym(Nat,a,b,same) : {Nat.cmp(x,y) == Nat.cmp(Nat.add(Nat.mul(_,base),x),Nat.add(Nat.mul(b,base),y)) : Cmp}
      same_prefix(Nat.mul(b,base),x,y)
    case LT{}:
      +lt : N.lt(a,b) = (%Equal.sym(Cmp,Nat.cmp(a,b),LT{},e) : {Cmp.is_lt(_) == True{} : Bool}; {==})
      +less = lo_before(a,b,x,y,base,lt,xd)
      Equal.sym(Cmp,Nat.cmp(Nat.add(Nat.mul(a,base),x),Nat.add(Nat.mul(b,base),y)),LT{},Order.lt_tag(Nat.cmp(Nat.add(Nat.mul(a,base),x),Nat.add(Nat.mul(b,base),y)),less))
    case GT{}:
      +gt : {Nat.is_gt(a,b) == True{} : Bool} = (%Equal.sym(Cmp,Nat.cmp(a,b),GT{},e) : {Cmp.is_gt(_) == True{} : Bool}; {==})
      +lt : N.lt(b,a) = (%N.is_gt_eq_is_lt(a,b) : {_ == True{} : Bool}; gt)
      +u = Nat.add(Nat.mul(a,base),x)
      +v = Nat.add(Nat.mul(b,base),y)
      Equal.sym(Cmp,Nat.cmp(u,v),GT{},Order.gt_rev(v,u,lo_before(b,a,y,x,base,lt,yd)))

def cmp_cons(+x: U32,+a: List<&2,U32>,+y: U32,+b: List<&2,U32>,+base: Nat,
    hi: {F.Big.cmp(a,b) == Nat.cmp(Big.value(base,a),Big.value(base,b)) : Cmp},
    xd: N.lt(U32.to_nat(x),base),yd: N.lt(U32.to_nat(y),base)) ->
    {F.Big.cmp(Con{x,a},Con{y,b}) == Nat.cmp(Big.value(base,Con{x,a}),Big.value(base,Con{y,b})) : Cmp}:
  +av = Big.value(base,a)
  +bv = Big.value(base,b)
  +target = Nat.cmp(Big.value(base,Con{x,a}),Big.value(base,Con{y,b}))
  %Equal.sym(Cmp,F.Big.cmp(a,b),Nat.cmp(av,bv),hi) : {F.Big.then(_,U32.cmp(x,y)) == target : Cmp}
  %Equal.sym(Cmp,U32.cmp(x,y),Nat.cmp(U32.to_nat(x),U32.to_nat(y)),L.u32_cmp_nat(x,y)) :
    {F.Big.then(Nat.cmp(av,bv),_) == target : Cmp}
  cmp_pair(Nat.cmp(av,bv),av,bv,U32.to_nat(x),U32.to_nat(y),base,{==},xd,yd)

def cmp(+a: List<&2,U32>,+b: List<&2,U32>,+base: Nat,ac: canonical(a,base),bc: canonical(b,base)) ->
    {F.Big.cmp(a,b) == Nat.cmp(Big.value(base,a),Big.value(base,b)) : Cmp}:
  match a b:
    case Nil{} Nil{}: {==}
    case Nil{} Con{+y,+ys}:
      (digit,pos,rest) = bc
      +v = Big.value(base,Con{y,ys})
      Equal.sym(Cmp,Nat.cmp(0n,v),LT{},Order.lt_tag(Nat.cmp(0n,v),pos))
    case Con{+x,+xs} Nil{}:
      (digit,pos,rest) = ac
      +v = Big.value(base,Con{x,xs})
      Equal.sym(Cmp,Nat.cmp(v,0n),GT{},Order.gt_rev(0n,v,pos))
    case Con{+x,+xs} Con{+y,+ys}:
      (xd,xp,xt) = ac
      (yd,yp,yt) = bc
      cmp_cons(x,xs,y,ys,base,cmp(xs,ys,base,xt,yt),xd,yd)

def cmp_norm(+a: List<&2,U32>,+b: List<&2,U32>,+base: Nat,+bp: N.lt(0n,base),
    a_fit: Big.limbs(a,base),b_fit: Big.limbs(b,base)) ->
    {F.Big.cmp(F.Big.norm(a),F.Big.norm(b)) == Nat.cmp(Big.value(base,a),Big.value(base,b)) : Cmp}:
  +x = Big.value(base,a)
  +y = Big.value(base,b)
  +u = F.Big.norm(a)
  +v = F.Big.norm(b)
  %Big.norm(a,base) : {F.Big.cmp(u,v) == Nat.cmp(_,y) : Cmp}
  %Big.norm(b,base) : {F.Big.cmp(u,v) == Nat.cmp(Big.value(base,u),_) : Cmp}
  cmp(u,v,base,norm(a,base,bp,a_fit),norm(b,base,bp,b_fit))
