import Base
import ./text.bend as T
import ./myers-coordinate-proof.bend as K
import ./myers-opposite-count-proof.bend as O
import ./myers-row-diagonal-proof.bend as Diag
import ../lemmas/word-arithmetic-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def swap(+x: U32,+y: U32,+z: U32) -> {U32.add(U32.add(x,y),z) == U32.add(U32.add(x,z),y) : U32}:
  %Equal.sym(U32,U32.add(U32.add(x,y),z),U32.add(x,U32.add(y,z)),W.u32_assoc(x,y,z)) : {_ == U32.add(U32.add(x,z),y) : U32}
  %U32.add_comm(z,y) : {U32.add(x,_) == U32.add(U32.add(x,z),y) : U32}
  Equal.sym(U32,U32.add(U32.add(x,z),y),U32.add(x,U32.add(z,y)),W.u32_assoc(x,z,y))

def zip(+a: U32,+b: U32,+c: U32,+d: U32) -> {U32.add(U32.add(a,b),U32.add(c,d)) == U32.add(U32.add(a,c),U32.add(b,d)) : U32}:
  %Equal.sym(U32,U32.add(U32.add(a,b),U32.add(c,d)),U32.add(U32.add(U32.add(a,b),c),d),Equal.sym(U32,U32.add(U32.add(U32.add(a,b),c),d),U32.add(U32.add(a,b),U32.add(c,d)),W.u32_assoc(U32.add(a,b),c,d))) :
    {_ == U32.add(U32.add(a,c),U32.add(b,d)) : U32}
  %Equal.sym(U32,U32.add(U32.add(a,b),c),U32.add(U32.add(a,c),b),swap(a,b,c)) : {U32.add(_,d) == U32.add(U32.add(a,c),U32.add(b,d)) : U32}
  W.u32_assoc(U32.add(a,c),b,d)

def combine(+g: T.Geo,+d: U32,+i: U32,+e: U32,+j: U32,
  eq: {O.opposite(g,U32.sub(d,i)) == U32.sub(e,j) : U32}) ->
  {U32.add(U32.add(d,e),T.geo.m(g)) == U32.add(U32.add(i,j),T.geo.n(g)) : U32}:
  +k = U32.sub(d,i)
  +q = U32.sub(e,j)
  +m = T.geo.m(g)
  +n = T.geo.n(g)
  +s = U32.add(k,q)
  +w : {U32.add(k,q) == O.delta(g) : U32} = (
    %U32.add_comm(q,k) : {_ == O.delta(g) : U32}; %eq : {U32.add(_,k) == O.delta(g) : U32}; W.u32_sub_add(O.delta(g),k))
  %W.u32_sub_add(d,i) : {U32.add(U32.add(_,e),m) == U32.add(U32.add(i,j),n) : U32}
  %W.u32_sub_add(e,j) : {U32.add(U32.add(U32.add(k,i),_),m) == U32.add(U32.add(i,j),n) : U32}
  %Equal.sym(U32,U32.add(U32.add(k,i),U32.add(q,j)),U32.add(s,U32.add(i,j)),zip(k,i,q,j)) :
    {U32.add(_,m) == U32.add(U32.add(i,j),n) : U32}
  %Equal.sym(U32,U32.add(U32.add(s,U32.add(i,j)),m),U32.add(U32.add(s,m),U32.add(i,j)),swap(s,U32.add(i,j),m)) :
    {_ == U32.add(U32.add(i,j),n) : U32}
  %Equal.sym(U32,s,O.delta(g),w) : {U32.add(U32.add(_,m),U32.add(i,j)) == U32.add(U32.add(i,j),n) : U32}
  %Equal.sym(U32,U32.add(O.delta(g),m),n,W.u32_sub_add(n,m)) : {U32.add(_,U32.add(i,j)) == U32.add(U32.add(i,j),n) : U32}
  U32.add_comm(n,U32.add(i,j))

def value(+a: U32,+b: U32,+x: Nat,+y: Nat,+cap: Nat,+ex: {U32.to_nat(a) == x : Nat},+ey: {U32.to_nat(b) == y : Nat},
  pow: {cap == L.pow2(32n) : Nat},fit: N.lt(Nat.add(x,y),cap)) -> {U32.to_nat(U32.add(a,b)) == Nat.add(x,y) : Nat}:
  %ex : {U32.to_nat(U32.add(a,b)) == Nat.add(_,y) : Nat}
  %ey : {U32.to_nat(U32.add(a,b)) == Nat.add(U32.to_nat(a),_) : Nat}
  L.u32_add_nat(a,b,(%Equal.sym(Nat,U32.to_nat(a),x,ex) : N.lt(Nat.add(_,U32.to_nat(b)),L.pow2(32n));
    %Equal.sym(Nat,U32.to_nat(b),y,ey) : N.lt(Nat.add(x,_),L.pow2(32n)); %pow : N.lt(Nat.add(x,y),_); fit))

def two(+x: Nat,+y: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(Nat.add(x,y),cap)) ->
  {U32.to_nat(U32.add(U32.from_nat(x),U32.from_nat(y))) == Nat.add(x,y) : Nat}:
  +sum = Nat.add(x,y)
  value(U32.from_nat(x),U32.from_nat(y),x,y,cap,
    Diag.width(x,cap,pow,N.lt_of_le_of_lt(x,sum,cap,N.le_add_right(x,y),fit)),
    Diag.width(y,cap,pow,N.lt_of_le_of_lt(y,sum,cap,N.le_add_left(y,x),fit)),pow,fit)

def three(+x: Nat,+y: Nat,+z: U32,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(Nat.add(Nat.add(x,y),U32.to_nat(z)),cap)) ->
  {U32.to_nat(U32.add(U32.add(U32.from_nat(x),U32.from_nat(y)),z)) == Nat.add(Nat.add(x,y),U32.to_nat(z)) : Nat}:
  +s = Nat.add(x,y)
  value(U32.add(U32.from_nat(x),U32.from_nat(y)),z,s,U32.to_nat(z),cap,
    two(x,y,cap,pow,N.lt_of_le_of_lt(s,Nat.add(s,U32.to_nat(z)),cap,N.le_add_right(s,U32.to_nat(z)),fit)),{==},pow,fit)

def natural(+g: T.Geo,+d: Nat,+i: Nat,+e: Nat,+j: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  eq: {O.opposite(g,U32.sub(U32.from_nat(d),U32.from_nat(i))) == U32.sub(U32.from_nat(e),U32.from_nat(j)) : U32},
  left: N.lt(Nat.add(Nat.add(d,e),U32.to_nat(T.geo.m(g))),cap),right: N.lt(Nat.add(Nat.add(i,j),U32.to_nat(T.geo.n(g))),cap)) ->
  {Nat.add(Nat.add(d,e),U32.to_nat(T.geo.m(g))) == Nat.add(Nat.add(i,j),U32.to_nat(T.geo.n(g))) : Nat}:
  +x = U32.add(U32.add(U32.from_nat(d),U32.from_nat(e)),T.geo.m(g))
  +y = U32.add(U32.add(U32.from_nat(i),U32.from_nat(j)),T.geo.n(g))
  %three(d,e,T.geo.m(g),cap,pow,left) : {_ == Nat.add(Nat.add(i,j),U32.to_nat(T.geo.n(g))) : Nat}
  %three(i,j,T.geo.n(g),cap,pow,right) : {U32.to_nat(x) == _ : Nat}
  Equal.cong(U32,Nat,U32.to_nat,x,y,combine(g,U32.from_nat(d),U32.from_nat(i),U32.from_nat(e),U32.from_nat(j),eq))

def cover(+g: T.Geo,+x: U32,+y: U32,+u: Nat,+v: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  ex: {U32.to_nat(x) == u : Nat},ey: {U32.to_nat(y) == v : Nat},fit: N.lt(Nat.add(u,v),cap)) ->
  {U32.is_le(T.geo.n(g),U32.add(x,y)) == Nat.is_le(U32.to_nat(T.geo.n(g)),Nat.add(u,v)) : Bool}:
  +n = T.geo.n(g)
  +s = U32.add(x,y)
  Equal.trans(Bool,U32.is_le(n,s),Nat.is_le(U32.to_nat(n),U32.to_nat(s)),Nat.is_le(U32.to_nat(n),Nat.add(u,v)),L.u32_is_le_nat(n,s),
    Equal.cong(Nat,Bool,p => Nat.is_le(U32.to_nat(n),p),U32.to_nat(s),Nat.add(u,v),value(x,y,u,v,cap,ex,ey,pow,fit)))

def opposite(+g: T.Geo,+d: U32,+i: U32,+e: U32,+j: U32,
  eq: {U32.add(U32.add(d,e),T.geo.m(g)) == U32.add(U32.add(i,j),T.geo.n(g)) : U32}) ->
  {O.opposite(g,U32.sub(d,i)) == U32.sub(e,j) : U32}:
  +k = U32.sub(d,i)
  +q = U32.sub(e,j)
  +m = T.geo.m(g)
  +n = T.geo.n(g)
  +s = U32.add(k,q)
  +u = U32.add(i,j)
  +w : {U32.add(U32.add(s,m),u) == U32.add(n,u) : U32} = (
    %Equal.sym(U32,U32.add(U32.add(s,m),u),U32.add(U32.add(s,u),m),swap(s,m,u)) : {_ == U32.add(n,u) : U32};
    %Equal.sym(U32,U32.add(s,u),U32.add(U32.add(k,i),U32.add(q,j)),Equal.sym(U32,U32.add(U32.add(k,i),U32.add(q,j)),U32.add(s,u),zip(k,i,q,j))) : {U32.add(_,m) == U32.add(n,u) : U32};
    %Equal.sym(U32,U32.add(k,i),d,W.u32_sub_add(d,i)) : {U32.add(U32.add(_,U32.add(q,j)),m) == U32.add(n,u) : U32};
    %Equal.sym(U32,U32.add(q,j),e,W.u32_sub_add(e,j)) : {U32.add(U32.add(d,_),m) == U32.add(n,u) : U32};
    Equal.trans(U32,U32.add(U32.add(d,e),m),U32.add(u,n),U32.add(n,u),eq,U32.add_comm(u,n)))
  +left = U32.add(s,m)
  +balance : {s == O.delta(g) : U32} = (
    %W.u32_add_sub(s,m) : {_ == O.delta(g) : U32};
    %W.u32_add_sub(left,u) : {U32.sub(_,m) == O.delta(g) : U32};
    %Equal.sym(U32,U32.sub(U32.add(left,u),u),U32.sub(U32.add(n,u),u),Equal.cong(U32,U32,p => U32.sub(p,u),U32.add(left,u),U32.add(n,u),w)) : {U32.sub(_,m) == O.delta(g) : U32};
    %Equal.sym(U32,U32.sub(U32.add(n,u),u),n,W.u32_add_sub(n,u)) : {U32.sub(_,m) == O.delta(g) : U32};
    {==})
  %balance : {U32.sub(_,k) == q : U32}
  %U32.add_comm(q,k) : {U32.sub(_,k) == q : U32}
  K.restore(q,U32.add(q,k),k,{==})

def packed(+g: T.Geo,+d: Nat,+i: Nat,+e: Nat,+j: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  eq: {Nat.add(Nat.add(d,e),U32.to_nat(T.geo.m(g))) == Nat.add(Nat.add(i,j),U32.to_nat(T.geo.n(g))) : Nat},
  left: N.lt(Nat.add(Nat.add(d,e),U32.to_nat(T.geo.m(g))),cap),right: N.lt(Nat.add(Nat.add(i,j),U32.to_nat(T.geo.n(g))),cap)) ->
  {O.opposite(g,U32.sub(U32.from_nat(d),U32.from_nat(i))) == U32.sub(U32.from_nat(e),U32.from_nat(j)) : U32}:
  +x = Nat.add(Nat.add(d,e),U32.to_nat(T.geo.m(g)))
  +y = Nat.add(Nat.add(i,j),U32.to_nat(T.geo.n(g)))
  +p = U32.add(U32.add(U32.from_nat(d),U32.from_nat(e)),T.geo.m(g))
  +q = U32.add(U32.add(U32.from_nat(i),U32.from_nat(j)),T.geo.n(g))
  +ex = three(d,e,T.geo.m(g),cap,pow,left)
  +ey = three(i,j,T.geo.n(g),cap,pow,right)
  opposite(g,U32.from_nat(d),U32.from_nat(i),U32.from_nat(e),U32.from_nat(j),L.u32_to_nat_inj(p,q,
    Equal.trans(Nat,U32.to_nat(p),x,U32.to_nat(q),ex,Equal.trans(Nat,x,y,U32.to_nat(q),eq,Equal.sym(Nat,U32.to_nat(q),y,ey)))))
