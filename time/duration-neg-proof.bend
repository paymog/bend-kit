import Base
import ./pure.bend as T
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./duration-proof.bend as D

def lt.test(+x: U32,+y: U32,c: Bool,e: {U32.is_lt(x,y) == c : Bool}) ->
  {Nat.is_lt(U32.to_nat(x),U32.to_nat(y)) == c : Bool}:
  Equal.trans(Bool,Nat.is_lt(U32.to_nat(x),U32.to_nat(y)),U32.is_lt(x,y),c,
    Equal.sym(Bool,U32.is_lt(x,y),Nat.is_lt(U32.to_nat(x),U32.to_nat(y)),L.u32_is_lt_nat(x,y)),e)

def residue(+x: Nat,+p: Nat,h: N.lt(x,p)) -> {Nat.mod(Nat.add(x,p),p) == x : Nat}:
  +more = Nat.add(x,Nat.mul(p,1n))
  Equal.trans(Nat,Nat.mod(Nat.add(x,p),p),Nat.mod(more,p),x,
    Equal.cong(Nat,Nat,n => Nat.mod(Nat.add(x,n),p),p,Nat.mul(p,1n),Equal.sym(Nat,Nat.mul(p,1n),p,N.mul_one(p))),
    Equal.trans(Nat,Nat.mod(more,p),Nat.mod(x,p),x,N.add_mul_mod_self_left(x,p,1n),N.mod_eq_of_lt(x,p,h)))

def cancel.wrap(+x: Nat,+y: Nat,+r: Nat,+p: Nat,e: {Nat.add(x,y) == p : Nat},h: N.le(x,r)) ->
  {Nat.add(y,r) == Nat.add(Nat.sub(r,x),p) : Nat}:
  +t = Nat.sub(r,x)
  +left = Nat.add(y,r)
  +right = Nat.add(t,p)
  +lr = Equal.trans(Nat,Nat.add(x,left),Nat.add(Nat.add(x,y),r),Nat.add(p,r),
    Equal.sym(Nat,Nat.add(Nat.add(x,y),r),Nat.add(x,left),N.add_assoc(x,y,r)),
    Equal.cong(Nat,Nat,n => Nat.add(n,r),Nat.add(x,y),p,e))
  +rr = Equal.trans(Nat,Nat.add(x,right),Nat.add(Nat.add(x,t),p),Nat.add(r,p),
    Equal.sym(Nat,Nat.add(Nat.add(x,t),p),Nat.add(x,right),N.add_assoc(x,t,p)),
    Equal.cong(Nat,Nat,n => Nat.add(n,p),Nat.add(x,t),r,N.add_sub_of_le(x,r,h)))
  N.add_left_cancel(x,left,right,Equal.trans(Nat,Nat.add(x,left),Nat.add(p,r),Nat.add(x,right),lr,
    Equal.trans(Nat,Nat.add(p,r),Nat.add(r,p),Nat.add(x,right),N.add_comm(p,r),Equal.sym(Nat,Nat.add(x,right),Nat.add(r,p),rr))))

def borrow_bound(+x: Nat,+r: Nat,h: N.lt(0n,x),le: N.le(x,r)) -> N.lt(Nat.sub(r,x),r):
  +t = Nat.sub(r,x)
  +step = N.add_lt_add_left(0n,x,t,h)
  +base = D.lt.lower(Nat.add(t,0n),t,Nat.add(t,x),N.add_zero(t),step)
  D.lt.upper(t,Nat.add(t,x),r,N.sub_add_cancel(r,x,le),base)

def neg.word(+k: Nat,+b: Word(k),+n: Word(k),+r: Nat,+e: {Word.to_nat(k,b) == r : Nat},
  +h: N.lt(0n,Word.to_nat(k,n)),+hn: N.lt(Word.to_nat(k,n),r)) ->
  N.lt(Word.to_nat(k,Word.add(k,Word.sub(k,Word.zero(k),n),b)),r):
  +x = Word.to_nat(k,n)
  +z = Word.zero(k)
  +zv = Word.to_nat(k,z)
  +u = Word.sub(k,z,n)
  +y = Word.to_nat(k,u)
  +p = L.pow2(k)
  +b0 = Word.to_nat(k,b)
  +target = Word.to_nat(k,Word.add(k,u,b))
  +diff = Nat.sub(r,x)
  +le = N.le_of_lt(x,r,hn)
  +hd = borrow_bound(x,r,h,le)
  +zw = L.word_zero_nat(k)
  +zl = D.lt.lower(0n,zv,x,Equal.sym(Nat,zv,0n,zw),h)
  +xp = L.word_to_nat_lt(k,n)
  +bcap = D.lt.lower(b0,r,p,e,L.word_to_nat_lt(k,b))
  +pivot = Nat.add(zv,p)
  +pivot_eq = Equal.trans(Nat,pivot,Nat.add(0n,p),p,
    Equal.cong(Nat,Nat,v => Nat.add(v,p),zv,0n,zw),N.zero_add(p))
  +raw = L.word_sub_wrap(k,z,n,zl)
  +ue = Equal.trans(Nat,y,Nat.sub(pivot,x),Nat.sub(p,x),raw,
    Equal.cong(Nat,Nat,w => Nat.sub(w,x),pivot,p,pivot_eq))
  +wrap = Equal.trans(Nat,Nat.add(x,y),Nat.add(x,Nat.sub(p,x)),p,
    Equal.cong(Nat,Nat,w => Nat.add(x,w),y,Nat.sub(p,x),ue),N.add_sub_of_le(x,p,N.le_of_lt(x,p,xp)))
  +step = Equal.trans(Nat,Nat.add(y,b0),Nat.add(y,r),Nat.add(diff,p),
    Equal.cong(Nat,Nat,t => Nat.add(y,t),b0,r,e),cancel.wrap(x,y,r,p,wrap,le))
  +adj = Equal.cong(Nat,Nat,w => Nat.mod(w,p),Nat.add(y,b0),Nat.add(diff,p),step)
  +rem = residue(diff,p,N.lt_trans(diff,r,p,hd,bcap))
  +eq = Equal.trans(Nat,target,Nat.mod(Nat.add(y,b0),p),diff,L.word_add_mod(k,u,b),
    Equal.trans(Nat,Nat.mod(Nat.add(y,b0),p),Nat.mod(Nat.add(diff,p),p),diff,adj,rem))
  D.lt.lower(diff,target,r,Equal.sym(Nat,target,diff,eq),hd)

def neg.u32(+b: U32,+n: U32,+r: Nat,e: {U32.to_nat(b) == r : Nat},h: N.lt(0n,U32.to_nat(n)),hn: N.lt(U32.to_nat(n),r)) ->
  N.lt(U32.to_nat(U32.add(U32.sub(0,n),b)),r):
  match b n:
    case U32{+u} U32{+v}:
      +bv = Word.to_nat(32n,u)
      +nv = Word.to_nat(32n,v)
      +wv = Word.sub(32n,Word.zero(32n),v)
      +hv = L.u32_to_nat_word(v)
      +br = Equal.trans(Nat,bv,U32.to_nat(U32{u}),r,L.u32_to_nat_word(u),e)
      +hp = D.lt.upper(0n,U32.to_nat(U32{v}),nv,Equal.sym(Nat,nv,U32.to_nat(U32{v}),hv),h)
      +hc = D.lt.lower(U32.to_nat(U32{v}),nv,r,Equal.sym(Nat,nv,U32.to_nat(U32{v}),hv),hn)
      D.lt.lower(Word.to_nat(32n,Word.add(32n,wv,u)),U32.to_nat(U32.add(U32.sub(0,U32{v}),U32{u})),r,
        L.u32_add_word(wv,u),neg.word(32n,u,v,r,br,hp,hc))

def neg.case(c: Bool,s: I.I64,+n: U32,+r: Nat,e: {U32.to_nat(1000000000) == r : Nat},
  h: N.lt(U32.to_nat(n),r),test: {U32.is_lt(0,n) == c : Bool}) ->
  D.below(r,T.Duration.borrow(c,I.I64.sub(T.i64(0),s),U32.sub(0,n))):
  match c:
    case True{}: neg.u32(1000000000,n,r,e,lt.test(0,n,True{},test),h)
    case False{}:
      +x = U32.to_nat(n)
      +no = lt.test(0,n,False{},test)
      +le = N.le_of_not_lt(0n,x,no)
      +out = U32.to_nat(U32.sub(0,n))
      +zero = Equal.trans(Nat,out,Nat.sub(0n,x),0n,L.u32_sub_nat(0,n,le),N.sub_eq_zero_of_le(0n,x,N.zero_le(x)))
      +zx = N.le_zero_eq(x,le)
      D.lt.lower(x,out,r,Equal.trans(Nat,x,0n,out,zx,Equal.sym(Nat,out,0n,zero)),h)

def neg(+r: Nat,e: {U32.to_nat(1000000000) == r : Nat},+d: T.Duration,h: D.below(r,d)) -> D.below(r,T.Duration.neg(d)):
  match d:
    case T.Duration{s,+n}: neg.case(U32.is_lt(0,n),s,n,r,e,h,{==})
