import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ../collections/vec-array-proof.bend as A
import ../collections/vec-list-model.bend as V
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cat(p: M.Limbs,s: M.Limbs) -> M.Limbs: List.append(&2,U32,p,s)

def rev(p: M.Limbs) -> M.Limbs:
  match p:
    case Nil{}: Nil{}
    case x <> t: cat(rev(t),[x])

def buf(d: Nat,p: M.Limbs,s: M.Limbs) -> Array<U32>:
  V.build(U32,d,0,cat(rev(p),s))

def ix(p: M.Limbs) -> U32: U32.from_nat(B.Mag.len(p))

def Room(d: Nat,p: M.Limbs,n: Nat) -> Data:
  N.lt(Nat.add(n,B.Mag.len(p)),L.pow2(d))

def depth(+d: Nat) -> Data:
  +Sigma<N.lt(d,32n),_ => N.le(L.pow2(d),L.pow2(32n))>

def now(+d: Nat,+p: M.Limbs,+n: Nat,h: Room(d,p,n)) -> Room(d,p,0n):
  N.lt_of_le_of_lt(B.Mag.len(p),Nat.add(n,B.Mag.len(p)),L.pow2(d),N.le_add_left(B.Mag.len(p),n),h)

def next(+d: Nat,+p: M.Limbs,+n: Nat,x: U32,h: Room(d,p,1n+n)) -> Room(d,x <> p,n):
  %Equal.sym(Nat,Nat.add(n,1n+B.Mag.len(p)),1n+Nat.add(n,B.Mag.len(p)),N.add_succ(n,B.Mag.len(p))) : N.lt(_,L.pow2(d))
  h

def end.len(+p: M.Limbs,+x: U32) -> {B.Mag.len(cat(p,[x])) == 1n+B.Mag.len(p) : Nat}:
  match p:
    case Nil{}: {==}
    case y <> +t: Equal.cong(Nat,Nat,v => 1n+v,B.Mag.len(cat(t,[x])),1n+B.Mag.len(t),end.len(t,x))

def rev.len(+p: M.Limbs) -> {B.Mag.len(rev(p)) == B.Mag.len(p) : Nat}:
  match p:
    case Nil{}: {==}
    case +x <> +t:
      %rev.len(t) : {B.Mag.len(cat(rev(t),[x])) == 1n+_ : Nat}
      end.len(rev(t),x)

def shift(+p: M.Limbs,+x: U32,+s: M.Limbs) -> {cat(cat(p,[x]),s) == cat(p,x <> s) : M.Limbs}:
  match p:
    case Nil{}: {==}
    case +y <> +t: Equal.cong(M.Limbs,M.Limbs,v => y <> v,cat(cat(t,[x]),s),cat(t,x <> s),shift(t,x,s))

def move(+d: Nat,+p: M.Limbs,+x: U32,+s: M.Limbs) -> {buf(d,x <> p,s) == buf(d,p,x <> s) : Array<U32>}:
  %Equal.sym(M.Limbs,cat(cat(rev(p),[x]),s),cat(rev(p),x <> s),shift(rev(p),x,s)) :
    {V.build(U32,d,0,_) == buf(d,p,x <> s) : Array<U32>}
  {==}

def index(+d: Nat,+p: M.Limbs,hd: depth(d),h: Room(d,p,0n)) -> {U32.to_nat(ix(p)) == B.Mag.len(p) : Nat}:
  (_,lim) = hd
  L.u32_to_from_nat(B.Mag.len(p),N.lt_of_lt_of_le(B.Mag.len(p),L.pow2(d),L.pow2(32n),h,lim))

def head(s: M.Limbs) -> U32:
  match s:
    case Nil{}: 0
    case x <> t: x

def tail(s: M.Limbs) -> M.Limbs:
  match s:
    case Nil{}: Nil{}
    case x <> t: t

def read.cat(+p: M.Limbs,+s: M.Limbs) -> {V.at(U32,0,cat(p,s),B.Mag.len(p)) == head(s) : U32}:
  match p s:
    case Nil{} Nil{}: {==}
    case Nil{} x <> t: {==}
    case x <> t a: read.cat(t,a)

def write.cat(+p: M.Limbs,+s: M.Limbs,+v: U32) ->
  {V.write(U32,0,B.Mag.len(p),cat(p,s),v) == cat(p,v <> tail(s)) : M.Limbs}:
  match p s:
    case Nil{} Nil{}: {==}
    case Nil{} x <> t: {==}
    case +x <> +t +a: Equal.cong(M.Limbs,M.Limbs,r => x <> r,V.write(U32,0,B.Mag.len(t),cat(t,a),v),cat(t,v <> tail(a)),write.cat(t,a,v))

def small(+d: Nat,hd: depth(d)) -> N.lt(d,32n):
  (s,_) = hd
  s

def get(+d: Nat,+p: M.Limbs,+s: M.Limbs,+hd: depth(d),+h: Room(d,p,0n)) ->
  {Array.get(U32,buf(d,p,s),ix(p)) == (buf(d,p,s),head(s)) : Array<U32> & U32}:
  +i = ix(p)
  +xs = cat(rev(p),s)
  +e = index(d,p,hd,h)
  +hi : N.lt(U32.to_nat(i),L.pow2(d)) = (%Equal.sym(Nat,U32.to_nat(i),B.Mag.len(p),e) : N.lt(_,L.pow2(d)); h)
  +at = V.at(U32,0,xs,U32.to_nat(i))
  +same : {at == head(s) : U32} =
    (%Equal.sym(Nat,U32.to_nat(i),B.Mag.len(p),e) : {V.at(U32,0,xs,_) == head(s) : U32};
     %rev.len(p) : {V.at(U32,0,xs,_) == head(s) : U32}; read.cat(rev(p),s))
  %same : {Array.get(U32,buf(d,p,s),i) == (buf(d,p,s),_) : Array<U32> & U32}
  A.get(U32,d,0,xs,i,small(d,hd),hi)

def set(+d: Nat,+p: M.Limbs,+s: M.Limbs,+v: U32,+hd: depth(d),+h: Room(d,p,0n)) ->
  {Array.set(U32,buf(d,p,s),ix(p),v) == buf(d,v <> p,tail(s)) : Array<U32>}:
  +i = ix(p)
  +xs = cat(rev(p),s)
  +e = index(d,p,hd,h)
  +hi : N.lt(U32.to_nat(i),L.pow2(d)) = (%Equal.sym(Nat,U32.to_nat(i),B.Mag.len(p),e) : N.lt(_,L.pow2(d)); h)
  +out = V.write(U32,0,U32.to_nat(i),xs,v)
  +same : {out == cat(rev(p),v <> tail(s)) : M.Limbs} =
    (%Equal.sym(Nat,U32.to_nat(i),B.Mag.len(p),e) : {V.write(U32,0,_,xs,v) == cat(rev(p),v <> tail(s)) : M.Limbs};
     %rev.len(p) : {V.write(U32,0,_,xs,v) == cat(rev(p),v <> tail(s)) : M.Limbs}; write.cat(rev(p),s,v))
  %Equal.sym(Array<U32>,buf(d,v <> p,tail(s)),buf(d,p,v <> tail(s)),move(d,p,v,tail(s))) : {Array.set(U32,buf(d,p,s),i,v) == _ : Array<U32>}
  %same : {Array.set(U32,buf(d,p,s),i,v) == V.build(U32,d,0,_) : Array<U32>}
  A.set(U32,d,0,xs,i,v,small(d,hd),hi)

def drop.zeros(k: Nat,+n: Nat) -> {V.drop(U32,k,B.Mag.zeros(n,Nil{})) == B.Mag.zeros(Nat.sub(n,k),Nil{}) : M.Limbs}:
  match k n:
    case 0n +m:
      %Equal.sym(Nat,Nat.sub(m,0n),m,N.sub_zero(m)) : {B.Mag.zeros(m,Nil{}) == B.Mag.zeros(_,Nil{}) : M.Limbs}
      {==}
    case 1n+j 0n: {==}
    case 1n+j 1n+m: drop.zeros(j,m)

def zero.head(n: Nat) -> {V.at(U32,0,B.Mag.zeros(n,Nil{}),0n) == 0 : U32}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

def empty(d: Nat,+n: Nat) -> {Array.new(U32,d,0) == buf(d,Nil{},B.Mag.zeros(n,Nil{})) : Array<U32>}:
  match d:
    case 0n:
      %Equal.sym(U32,V.at(U32,0,B.Mag.zeros(n,Nil{}),0n),0,zero.head(n)) : {ALeaf{0} == ALeaf{_} : Array<U32>}
      {==}
    case 1n+ +p:
      +k = L.pow2(p)
      +xs = B.Mag.zeros(n,Nil{})
      +ys = B.Mag.zeros(Nat.sub(n,k),Nil{})
      %Equal.sym(M.Limbs,V.drop(U32,k,xs),ys,drop.zeros(k,n)) :
        {Array.new(U32,1n+p,0) == ANode{buf(p,Nil{},xs),V.build(U32,p,0,_)} : Array<U32>}
      %empty(p,n) : {Array.new(U32,1n+p,0) == ANode{_,buf(p,Nil{},ys)} : Array<U32>}
      %empty(p,Nat.sub(n,k)) : {Array.new(U32,1n+p,0) == ANode{Array.new(U32,p,0),_} : Array<U32>}
      {==}

def load(+d: Nat,+xs: M.Limbs,+p: M.Limbs,+hd: depth(d),+h: Room(d,p,B.Mag.len(xs))) ->
  {B.Mag.load(xs,buf(d,p,Nil{}),ix(p)) == buf(d,p,xs) : Array<U32>}:
  match xs:
    case Nil{}: {==}
    case +x <> +t:
      %Equal.sym(Array<U32>,Array.set(U32,buf(d,p,Nil{}),ix(p),x),buf(d,x <> p,Nil{}),set(d,p,Nil{},x,hd,now(d,p,1n+B.Mag.len(t),h))) :
        {B.Mag.load(t,_,ix(x <> p)) == buf(d,p,x <> t) : Array<U32>}
      %move(d,p,x,t) : {B.Mag.load(t,buf(d,x <> p,Nil{}),ix(x <> p)) == _ : Array<U32>}
      load(d,t,x <> p,hd,next(d,p,B.Mag.len(t),x,h))

def emit(+d: Nat,+xs: M.Limbs,+p: M.Limbs,+hd: depth(d),+h: Room(d,p,B.Mag.len(xs))) ->
  {B.Mag.emit(B.Mag.len(xs),ix(p),Array.get(U32,buf(d,p,xs),ix(p))) == B.Mag.norm(xs) : M.Limbs}:
  match xs:
    case Nil{}: {==}
    case +x <> +t:
      +i = ix(p)
      +j = ix(x <> p)
      +n = B.Mag.len(t)
      %Equal.sym(Array<U32> & U32,Array.get(U32,buf(d,p,x <> t),i),(buf(d,p,x <> t),x),get(d,p,x <> t,hd,now(d,p,1n+n,h))) :
        {B.Mag.emit(1n+n,i,_) == B.Mag.norm(x <> t) : M.Limbs}
      %move(d,p,x,t) : {B.Mag.cons(x,B.Mag.emit(n,j,Array.get(U32,_,j))) == B.Mag.norm(x <> t) : M.Limbs}
      Equal.cong(M.Limbs,M.Limbs,r => B.Mag.cons(x,r),B.Mag.emit(n,j,Array.get(U32,buf(d,x <> p,t),j)),B.Mag.norm(t),
        emit(d,t,x <> p,hd,next(d,p,n,x,h)))
