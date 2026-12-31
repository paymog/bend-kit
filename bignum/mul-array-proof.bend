import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./limb-array-proof.bend as A
import ./mul-array-model.bend as R
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def read(+d: Nat,+p: M.Limbs,s: M.Limbs) -> Array<U32> & U32:
  Array.get(U32,A.buf(d,p,s),A.ix(p))

def mac(+d: Nat,+xs: M.Limbs,+ys: M.Limbs,+p: M.Limbs,+q: M.Limbs,+m: U32,+c: U32,
  +hd: A.depth(d),+hp: A.Room(d,p,B.Mag.len(xs)),+hq: A.Room(d,q,B.Mag.len(xs)),e: {B.Mag.len(ys) == B.Mag.len(xs) : Nat}) ->
  {B.Mag.mac(B.Mag.len(xs),read(d,p,xs),read(d,q,ys),m,A.ix(p),A.ix(q),c) ==
    (A.buf(d,p,xs),A.buf(d,q,R.row(xs,ys,m,c))) : Array<U32> & Array<U32>}:
  match xs ys:
    case Nil{} Nil{}:
      +i = A.ix(p)
      +j = A.ix(q)
      -a = A.buf(d,p,Nil{})
      -r = A.buf(d,q,Nil{})
      %Equal.sym(Array<U32> & U32,read(d,p,Nil{}),(a,0),A.get(d,p,Nil{},hd,hp)) :
        {B.Mag.mac(0n,_,read(d,q,Nil{}),m,i,j,c) == (a,A.buf(d,q,[c])) : Array<U32> & Array<U32>}
      %Equal.sym(Array<U32> & U32,read(d,q,Nil{}),(r,0),A.get(d,q,Nil{},hd,hq)) :
        {B.Mag.mac(0n,(a,0),_,m,i,j,c) == (a,A.buf(d,q,[c])) : Array<U32> & Array<U32>}
      %A.move(d,q,c,Nil{}) : {(a,Array.set(U32,r,j,c)) == (a,_) : Array<U32> & Array<U32>}
      %A.set(d,q,Nil{},c,hd,hq) : {(a,Array.set(U32,r,j,c)) == (a,_) : Array<U32> & Array<U32>}
      {==}
    case Nil{} +y <> +u:
      Empty.absurd({B.Mag.mac(0n,read(d,p,Nil{}),read(d,q,y <> u),m,A.ix(p),A.ix(q),c) ==
        (A.buf(d,p,Nil{}),A.buf(d,q,[c])) : Array<U32> & Array<U32>},R.mismatch(B.Mag.len(u),Equal.sym(Nat,1n+B.Mag.len(u),0n,e)))
    case +x <> +t Nil{}:
      Empty.absurd({B.Mag.mac(1n+B.Mag.len(t),read(d,p,x <> t),read(d,q,Nil{}),m,A.ix(p),A.ix(q),c) ==
        (A.buf(d,p,x <> t),A.buf(d,q,R.row(x <> t,Nil{},m,c))) : Array<U32> & Array<U32>},R.mismatch(B.Mag.len(t),e))
    case +x <> +t +y <> +u:
      +i = A.ix(p)
      +j = A.ix(q)
      +n = B.Mag.len(t)
      +w = (x * m + y + c : U32)
      +l = (w % 10000 : U32)
      +k = (w / 10000 : U32)
      +rest = R.row(t,u,m,k)
      +hi = A.now(d,p,1n+n,hp)
      +hj = A.now(d,q,1n+n,hq)
      -a = A.buf(d,p,x <> t)
      -r = A.buf(d,q,y <> u)
      -out = A.buf(d,q,l <> rest)
      %Equal.sym(Array<U32> & U32,read(d,p,x <> t),(a,x),A.get(d,p,x <> t,hd,hi)) :
        {B.Mag.mac(1n+n,_,read(d,q,y <> u),m,i,j,c) == (a,out) : Array<U32> & Array<U32>}
      %Equal.sym(Array<U32> & U32,read(d,q,y <> u),(r,y),A.get(d,q,y <> u,hd,hj)) :
        {B.Mag.mac(1n+n,(a,x),_,m,i,j,c) == (a,out) : Array<U32> & Array<U32>}
      +ii = A.ix(x <> p)
      +jj = A.ix(l <> q)
      %Equal.sym(Array<U32>,Array.set(U32,r,j,l),A.buf(d,l <> q,u),A.set(d,q,y <> u,l,hd,hj)) :
        {B.Mag.mac(n,Array.get(U32,a,ii),Array.get(U32,_,jj),m,ii,jj,k) == (a,out) : Array<U32> & Array<U32>}
      %A.move(d,p,x,t) : {B.Mag.mac(n,Array.get(U32,_,ii),read(d,l <> q,u),m,ii,jj,k) == (_,out) : Array<U32> & Array<U32>}
      %A.move(d,q,l,rest) : {B.Mag.mac(n,read(d,x <> p,t),read(d,l <> q,u),m,ii,jj,k) == (A.buf(d,x <> p,t),_) : Array<U32> & Array<U32>}
      mac(d,t,u,x <> p,l <> q,m,k,hd,A.next(d,p,n,x,hp),A.next(d,q,n,l,hq),N.succ_inj(B.Mag.len(u),n,e))

def prefix(+d: Nat,+p: M.Limbs,+a: Nat,+b: Nat,h: A.Room(d,p,Nat.add(a,b))) -> A.Room(d,p,b):
  +i = B.Mag.len(p)
  +n = Nat.add(a,b)
  N.lt_of_le_of_lt(Nat.add(b,i),Nat.add(n,i),L.pow2(d),N.add_le_add_right(b,n,i,N.le_add_left(b,a)),h)

def rows(+d: Nat,+xs: M.Limbs,+b: M.Limbs,+ys: M.Limbs,+p: M.Limbs,+q: M.Limbs,+hd: A.depth(d),
  +hp: A.Room(d,p,B.Mag.len(xs)),+hb: A.Room(d,Nil{},B.Mag.len(b)),+hq: A.Room(d,q,Nat.add(B.Mag.len(xs),B.Mag.len(b))),
  +eq: {A.ix(p) == A.ix(q) : U32},e: {B.Mag.len(ys) == B.Mag.len(b) : Nat}) ->
  {B.Mag.rows(B.Mag.len(xs),B.Mag.len(b),read(d,p,xs),(A.buf(d,Nil{},b),A.buf(d,q,ys)),A.ix(p)) ==
    A.buf(d,q,R.rows(xs,b,ys)) : Array<U32>}:
  match xs:
    case Nil{}: {==}
    case +x <> +t:
      +i = A.ix(p)
      +j = A.ix(x <> p)
      +n = B.Mag.len(t)
      +k = B.Mag.len(b)
      +z = R.row(b,ys,x,0)
      +l = A.head(z)
      +u = A.tail(z)
      +rest = R.rows(t,b,u)
      -a = A.buf(d,p,x <> t)
      -r = A.buf(d,q,ys)
      -bb = A.buf(d,Nil{},b)
      -out = A.buf(d,q,l <> rest)
      +hi = A.now(d,p,1n+n,hp)
      %Equal.sym(Array<U32> & U32,read(d,p,x <> t),(a,x),A.get(d,p,x <> t,hd,hi)) :
        {B.Mag.rows(1n+n,k,_,(bb,r),i) == out : Array<U32>}
      %Equal.sym(U32,i,A.ix(q),eq) : {B.Mag.rows(n,k,Array.get(U32,a,j),B.Mag.mac(k,read(d,Nil{},b),Array.get(U32,r,_),x,0,_,0),j) == out : Array<U32>}
      %Equal.sym(Array<U32> & Array<U32>,B.Mag.mac(k,read(d,Nil{},b),read(d,q,ys),x,0,A.ix(q),0),(bb,A.buf(d,q,z)),
        mac(d,b,ys,Nil{},q,x,0,hd,hb,prefix(d,q,1n+n,k,hq),e)) :
        {B.Mag.rows(n,k,Array.get(U32,a,j),_,j) == out : Array<U32>}
      %R.row.split(b,ys,x,0) : {B.Mag.rows(n,k,Array.get(U32,a,j),(bb,A.buf(d,q,_)),j) == out : Array<U32>}
      %A.move(d,q,l,u) : {B.Mag.rows(n,k,Array.get(U32,a,j),(bb,_),j) == out : Array<U32>}
      %A.move(d,p,x,t) : {B.Mag.rows(n,k,Array.get(U32,_,j),(bb,A.buf(d,l <> q,u)),j) == out : Array<U32>}
      %A.move(d,q,l,rest) : {B.Mag.rows(n,k,read(d,x <> p,t),(bb,A.buf(d,l <> q,u)),j) == _ : Array<U32>}
      rows(d,t,b,u,x <> p,l <> q,hd,A.next(d,p,n,x,hp),hb,A.next(d,q,Nat.add(n,k),l,hq),Equal.cong(U32,U32,U32.inc,i,A.ix(q),eq),R.tail.len(b,ys,x,0))

def span(+d: Nat,+n: Nat,h: N.lt(n,L.pow2(d))) -> A.Room(d,Nil{},n):
  %Equal.sym(Nat,Nat.add(n,0n),n,N.add_zero(n)) : N.lt(_,L.pow2(d))
  h

def load(+d: Nat,+xs: M.Limbs,+hd: A.depth(d),h: A.Room(d,Nil{},B.Mag.len(xs))) ->
  {B.Mag.load(xs,Array.new(U32,d,0),0) == A.buf(d,Nil{},xs) : Array<U32>}:
  %Equal.sym(Array<U32>,Array.new(U32,d,0),A.buf(d,Nil{},Nil{}),A.empty(d,0n)) :
    {B.Mag.load(xs,_,0) == A.buf(d,Nil{},xs) : Array<U32>}
  A.load(d,xs,Nil{},hd,h)

def run(+d: Nat,+a: M.Limbs,+b: M.Limbs,+hd: A.depth(d),+h: N.lt(Nat.add(B.Mag.len(a),B.Mag.len(b)),L.pow2(d))) ->
  {B.Mag.rows(B.Mag.len(a),B.Mag.len(b),Array.get(U32,B.Mag.load(a,Array.new(U32,d,0),0),0),
    (B.Mag.load(b,Array.new(U32,d,0),0),Array.new(U32,d,0)),0) == A.buf(d,Nil{},R.product(a,b)) : Array<U32>}:
  +n = B.Mag.len(a)
  +k = B.Mag.len(b)
  +l = Nat.add(n,k)
  +ha = span(d,n,N.lt_of_le_of_lt(n,l,L.pow2(d),N.le_add_right(n,k),h))
  +hb = span(d,k,N.lt_of_le_of_lt(k,l,L.pow2(d),N.le_add_left(k,n),h))
  -z = Array.new(U32,d,0)
  -out = A.buf(d,Nil{},R.product(a,b))
  %Equal.sym(Array<U32>,B.Mag.load(a,z,0),A.buf(d,Nil{},a),load(d,a,hd,ha)) :
    {B.Mag.rows(n,k,Array.get(U32,_,0),(B.Mag.load(b,z,0),z),0) == out : Array<U32>}
  %Equal.sym(Array<U32>,B.Mag.load(b,z,0),A.buf(d,Nil{},b),load(d,b,hd,hb)) :
    {B.Mag.rows(n,k,read(d,Nil{},a),(_,z),0) == out : Array<U32>}
  %Equal.sym(Array<U32>,z,A.buf(d,Nil{},B.Mag.zeros(k,Nil{})),A.empty(d,k)) :
    {B.Mag.rows(n,k,read(d,Nil{},a),(A.buf(d,Nil{},b),_),0) == out : Array<U32>}
  rows(d,a,b,B.Mag.zeros(k,Nil{}),Nil{},Nil{},hd,ha,hb,span(d,l,h),{==},R.zeros.len(k))

def product(+d: Nat,+a: M.Limbs,+b: M.Limbs,+hd: A.depth(d),+h: N.lt(Nat.add(B.Mag.len(a),B.Mag.len(b)),L.pow2(d))) ->
  {B.Mag.product(d,B.Mag.len(a),B.Mag.len(b),a,b) == B.Mag.norm(R.product(a,b)) : M.Limbs}:
  +n = B.Mag.len(a)
  +k = B.Mag.len(b)
  +l = Nat.add(n,k)
  +xs = R.product(a,b)
  +len = R.rows.len(a,b,B.Mag.zeros(k,Nil{}),R.zeros.len(k))
  -z = Array.new(U32,d,0)
  -out = B.Mag.rows(n,k,Array.get(U32,B.Mag.load(a,z,0),0),(B.Mag.load(b,z,0),z),0)
  %Equal.sym(Array<U32>,out,A.buf(d,Nil{},xs),run(d,a,b,hd,h)) :
    {B.Mag.emit(l,0,Array.get(U32,_,0)) == B.Mag.norm(xs) : M.Limbs}
  %len : {B.Mag.emit(_,0,read(d,Nil{},xs)) == B.Mag.norm(xs) : M.Limbs}
  A.emit(d,xs,Nil{},hd,(%Equal.sym(Nat,B.Mag.len(xs),l,len) : A.Room(d,Nil{},_); span(d,l,h)))
