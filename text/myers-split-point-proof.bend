import Base
import ./text.bend as T
import ./myers-coordinate-proof.bend as K
import ./myers-overlap-word-proof.bend as O
import ./myers-scan-meet-proof.bend as Scan
import ../lemmas/perfect.bend as P
import ../lemmas/word-arithmetic-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def extract(p: Maybe<&2,T.Pt>) -> T.Pt:
  match p:
    case Some{x}: x
    case None{}: T.Pt{0,0}

def bind(+g: T.Geo,+k: U32,+rev: Bool,+x: U32,+seed: U32,+p: T.Pt,
  actual: {T.at.point(rev,g,k,x,seed) == Some{p} : Maybe<&2,T.Pt>}) -> {p == Scan.expects(rev,g,k,x,seed) : T.Pt}:
  +q = Scan.expects(rev,g,k,x,seed)
  +e = Equal.trans(Maybe<&2,T.Pt>,Some{p},T.at.point(rev,g,k,x,seed),Some{q},
    Equal.sym(Maybe<&2,T.Pt>,T.at.point(rev,g,k,x,seed),Some{p},actual),Scan.accepted(rev,g,k,x,seed))
  Equal.cong(Maybe<&2,T.Pt>,T.Pt,extract,Some{p},Some{q},e)

def skip(+base: U32,+x: U32,+k: U32) -> {U32.add(U32.sub(base,x),k) == U32.sub(base,U32.sub(x,k)) : U32}:
  +y = U32.sub(x,k)
  +r = U32.sub(base,x)
  +e = K.restore(U32.add(r,k),base,y,
    (%Equal.sym(U32,U32.add(U32.add(r,k),y),U32.add(r,U32.add(k,y)),W.u32_assoc(r,k,y)) : {_ == base : U32};
      %U32.add_comm(y,k) : {U32.add(r,_) == base : U32}; %Equal.sym(U32,U32.add(y,k),x,W.u32_sub_add(x,k)) : {U32.add(r,_) == base : U32}; W.u32_sub_add(base,x)))
  Equal.sym(U32,U32.sub(base,y),U32.add(r,k),e)

def add_at(+base: U32,+x: U32,+n: Nat,+cap: Nat,pow: {cap == L.pow2(32n) : Nat},
  width: {U32.to_nat(x) == n : Nat},fit: N.lt(Nat.add(U32.to_nat(base),n),cap)) ->
  {U32.to_nat(U32.add(base,x)) == Nat.add(U32.to_nat(base),n) : Nat}:
  O.value(base,x,U32.to_nat(base),n,cap,{==},width,pow,fit)

def swap_nat(+b: Nat,+n: Nat,+x: Nat) -> {Nat.add(b,Nat.add(n,x)) == Nat.add(n,Nat.add(b,x)) : Nat}:
  %N.add_assoc(b,n,x) : {_ == Nat.add(n,Nat.add(b,x)) : Nat}
  %N.add_comm(n,b) : {Nat.add(_,x) == Nat.add(n,Nat.add(b,x)) : Nat}
  N.add_assoc(n,b,x)

def back_sum(+b: Nat,+s: Nat,+n: Nat,fit: N.le(n,s)) -> {Nat.sub(Nat.add(b,s),n) == Nat.add(b,Nat.sub(s,n)) : Nat}:
  +x = Nat.sub(s,n)
  %P.add_sub(n,s,fit) : {Nat.sub(Nat.add(b,_),n) == Nat.add(b,x) : Nat}
  %Equal.sym(Nat,Nat.add(b,Nat.add(n,x)),Nat.add(n,Nat.add(b,x)),swap_nat(b,n,x)) : {Nat.sub(_,n) == Nat.add(b,x) : Nat}
  N.add_sub_cancel_left(n,Nat.add(b,x))

def back_at(+base: U32,+size: U32,+x: U32,+n: Nat,+cap: Nat,pow: {cap == L.pow2(32n) : Nat},
  +width: {U32.to_nat(x) == n : Nat},fit: N.lt(Nat.add(U32.to_nat(base),U32.to_nat(size)),cap),+n_ok: N.le(n,U32.to_nat(size))) ->
  {U32.to_nat(U32.sub(U32.add(base,size),x)) == Nat.add(U32.to_nat(base),Nat.sub(U32.to_nat(size),n)) : Nat}:
  +u = U32.add(base,size)
  +b = U32.to_nat(base)
  +s = U32.to_nat(size)
  +sum = O.value(base,size,b,s,cap,{==},{==},pow,fit)
  +ex : N.le(U32.to_nat(x),U32.to_nat(u)) = (%Equal.sym(Nat,U32.to_nat(x),n,width) : N.le(_,U32.to_nat(u));
    %Equal.sym(Nat,U32.to_nat(u),Nat.add(b,s),sum) : N.le(n,_); N.le_trans(n,s,Nat.add(b,s),n_ok,N.le_add_left(s,b)))
  %Equal.sym(Nat,U32.to_nat(U32.sub(u,x)),Nat.sub(U32.to_nat(u),U32.to_nat(x)),L.u32_sub_nat(u,x,ex)) : {_ == Nat.add(b,Nat.sub(s,n)) : Nat}
  %Equal.sym(Nat,U32.to_nat(u),Nat.add(b,s),sum) : {Nat.sub(_,U32.to_nat(x)) == Nat.add(b,Nat.sub(s,n)) : Nat}
  %Equal.sym(Nat,U32.to_nat(x),n,width) : {Nat.sub(Nat.add(b,s),_) == Nat.add(b,Nat.sub(s,n)) : Nat}
  back_sum(b,s,n,n_ok)


def old(p: T.Pt) -> U32:
  T.Pt{x,_} = p
  x

def new(p: T.Pt) -> U32:
  T.Pt{_,y} = p
  y

type At<-p: T.Pt,-g: T.Geo,-x: Nat,-y: Nat> is Data:
  At{old: {U32.to_nat(old(p)) == Nat.add(U32.to_nat(T.geo.os(g)),x) : Nat},
    new: {U32.to_nat(new(p)) == Nat.add(U32.to_nat(T.geo.ns(g)),y) : Nat}}

def forward(+g: T.Geo,+k: U32,+end: U32,+seed: U32,+p: T.Pt,+x: Nat,+y: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  px: {U32.to_nat(seed) == x : Nat},py: {U32.to_nat(U32.sub(seed,k)) == y : Nat},
  ox: N.lt(Nat.add(U32.to_nat(T.geo.os(g)),x),cap),ny: N.lt(Nat.add(U32.to_nat(T.geo.ns(g)),y),cap),
  hit: {T.at.point(False{},g,k,end,seed) == Some{p} : Maybe<&2,T.Pt>}) -> At<p,g,x,y>:
  +q = Scan.expects(False{},g,k,end,seed)
  +base = T.geo.ns(g)
  %Equal.sym(T.Pt,p,q,bind(g,k,False{},end,seed,p,hit)) : At<_,g,x,y>
  At{add_at(T.geo.os(g),seed,x,cap,pow,px,ox),
    (%K.bias(base,seed,k) : {U32.to_nat(_) == Nat.add(U32.to_nat(base),y) : Nat};
      add_at(base,U32.sub(seed,k),y,cap,pow,py,ny))}

def reverse(+g: T.Geo,+k: U32,+end: U32,+seed: U32,+p: T.Pt,+x: Nat,+y: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  px: {U32.to_nat(end) == x : Nat},py: {U32.to_nat(U32.sub(end,k)) == y : Nat},
  ox: N.lt(Nat.add(U32.to_nat(T.geo.os(g)),U32.to_nat(T.geo.n(g))),cap),ny: N.lt(Nat.add(U32.to_nat(T.geo.ns(g)),U32.to_nat(T.geo.m(g))),cap),
  fit_x: N.le(x,U32.to_nat(T.geo.n(g))),fit_y: N.le(y,U32.to_nat(T.geo.m(g))),
  hit: {T.at.point(True{},g,k,end,seed) == Some{p} : Maybe<&2,T.Pt>}) ->
  At<p,g,Nat.sub(U32.to_nat(T.geo.n(g)),x),Nat.sub(U32.to_nat(T.geo.m(g)),y)>:
  +q = Scan.expects(True{},g,k,end,seed)
  +base = T.geo.ns(g)
  +m = T.geo.m(g)
  %Equal.sym(T.Pt,p,q,bind(g,k,True{},end,seed,p,hit)) : At<_,g,Nat.sub(U32.to_nat(T.geo.n(g)),x),Nat.sub(U32.to_nat(m),y)>
  At{back_at(T.geo.os(g),T.geo.n(g),end,x,cap,pow,px,ox,fit_x),
    (%Equal.sym(U32,U32.add(U32.sub(U32.add(base,m),end),k),U32.sub(U32.add(base,m),U32.sub(end,k)),skip(U32.add(base,m),end,k)) :
      {U32.to_nat(_) == Nat.add(U32.to_nat(base),Nat.sub(U32.to_nat(m),y)) : Nat};
      back_at(base,m,U32.sub(end,k),y,cap,pow,py,ny,fit_y))}
