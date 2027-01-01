import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./add-limbs-proof.bend as A
import ./mul-word-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def join(+x: U32,+y: U32,+w: U32,+a: Nat,+b: Nat,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},ex: {U32.to_nat(x) == a : Nat},
  +ey: {Nat.mul(U32.to_nat(w),U32.to_nat(y)) == b : Nat},+room: N.lt(Nat.add(a,b),cap)) ->
  {U32.to_nat(U32.add(x,U32.mul(w,y))) == Nat.add(a,b) : Nat}:
  +z = U32.mul(w,y)
  +p = Nat.mul(U32.to_nat(w),U32.to_nat(y))
  +s = Nat.add(a,b)
  +ph : N.lt(p,cap) = (%Equal.sym(Nat,p,b,ey) : N.lt(_,cap); N.lt_of_le_of_lt(b,s,cap,N.le_add_left(b,a),room))
  +ep = Equal.trans(Nat,U32.to_nat(z),p,b,Word.product.exact(w,y,cap,ec,ph),ey)
  +old = Nat.add(U32.to_nat(x),U32.to_nat(z))
  +e = Equal.trans(Nat,old,Nat.add(a,U32.to_nat(z)),s,
    Equal.cong(Nat,Nat,t => Nat.add(t,U32.to_nat(z)),U32.to_nat(x),a,ex),Equal.cong(Nat,Nat,t => Nat.add(a,t),U32.to_nat(z),b,ep))
  +add_room : N.lt(old,cap) = (%Equal.sym(Nat,old,s,e) : N.lt(_,cap); room)
  Equal.trans(Nat,U32.to_nat(U32.add(x,z)),old,s,A.plus.exact(x,z,cap,ec,add_room),e)

def weighted(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> Nat:
  Nat.add(Nat.add(Nat.add(a,Nat.mul(10n,b)),Nat.mul(100n,c)),Nat.mul(1000n,d))

def four(+a: U32,+b: U32,+c: U32,+d: U32,+v: U32,+tail: M.Limbs,+cap: Nat,
  +ec: {cap == L.pow2(32n) : Nat},+total: {weighted(U32.to_nat(a),U32.to_nat(b),U32.to_nat(c),U32.to_nat(d)) == U32.to_nat(v) : Nat},
  limit: N.lt(U32.to_nat(v),cap)) ->
  {B.Mag.group(a <> b <> c <> d <> tail) == v <> B.Mag.group(tail) : M.Limbs}:
  +a0 = U32.to_nat(a)
  +b0 = Nat.mul(10n,U32.to_nat(b))
  +c0 = Nat.mul(100n,U32.to_nat(c))
  +d0 = Nat.mul(1000n,U32.to_nat(d))
  +x = Nat.add(a0,b0)
  +y = Nat.add(x,c0)
  +n = Nat.add(y,d0)
  +p = U32.add(a,U32.mul(10,b))
  +q = U32.add(p,U32.mul(100,c))
  +s = U32.add(q,U32.mul(1000,d))
  +all : N.lt(n,cap) = (%Equal.sym(Nat,n,U32.to_nat(v),total) : N.lt(_,cap); limit)
  +ly = N.lt_of_le_of_lt(y,n,cap,N.le_add_right(y,d0),all)
  +lx = N.lt_of_le_of_lt(x,y,cap,N.le_add_right(x,c0),ly)
  +ep = join(a,b,10,a0,b0,cap,ec,{==},{==},lx)
  +eq = join(p,c,100,x,c0,cap,ec,ep,{==},ly)
  +es = join(q,d,1000,y,d0,cap,ec,eq,{==},all)
  Equal.cong(U32,M.Limbs,t => t <> B.Mag.group(tail),s,v,L.u32_to_nat_inj(s,v,Equal.trans(Nat,U32.to_nat(s),n,U32.to_nat(v),es,total)))
