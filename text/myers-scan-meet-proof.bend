import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-frontier-sweep-proof.bend as Scan
import ./myers-overlap-read-proof.bend as Read
import ./myers-overlap-word-proof.bend as Word
import ./myers-wave-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def expects(+rev: Bool,+g: T.Geo,+k: U32,+x: U32,+seed: U32) -> T.Pt:
  match rev:
    case False{}: T.Pt{(T.geo.os(g) + seed : U32),(T.geo.ns(g) + seed - k : U32)}
    case True{}: T.Pt{(T.geo.os(g) + T.geo.n(g) - x : U32),(T.geo.ns(g) + T.geo.m(g) - x + k : U32)}

def accepted(+rev: Bool,+g: T.Geo,+k: U32,+x: U32,+seed: U32) ->
  {T.at.point(rev,g,k,x,seed) == Some{expects(rev,g,k,x,seed)} : Maybe<&2,T.Pt>}:
  match rev:
    case False{}: {==}
    case True{}: {==}

def hits(+ys: C.Words(),+g: T.Geo,+r: U32,+k: U32,+rev: Bool,+x: U32,+seed: U32,+u: Nat,+v: Nat,+cap: Nat,
  pow: {cap == L.pow2(32n) : Nat},gate: {C.on(rev,g,r,k) == True{} : Bool},ex: {U32.to_nat(x) == u : Nat},ey: {U32.to_nat(C.read(ys,C.opposite(g,k))) == v : Nat},
  fit: N.lt(Nat.add(u,v),cap),cover: N.le(U32.to_nat(T.geo.n(g)),Nat.add(u,v))) ->
  {W.hit(ys,g,r,k,rev,x,seed) == Some{expects(rev,g,k,x,seed)} : Maybe<&2,T.Pt>}:
  +y = C.read(ys,C.opposite(g,k))
  +ends = U32.is_le(T.geo.n(g),U32.add(x,y))
  +hit : {ends == True{} : Bool} = Equal.trans(Bool,ends,Nat.is_le(U32.to_nat(T.geo.n(g)),Nat.add(u,v)),True{},Word.cover(g,x,y,u,v,cap,pow,ex,ey,fit),cover)
  %Equal.sym(Bool,C.on(rev,g,r,k),True{},gate) :
    {Bool.pick(Maybe<&2,T.Pt>,_,T.at.overlap(ends,rev,g,k,x,seed),None{}) == Some{expects(rev,g,k,x,seed)} : Maybe<&2,T.Pt>}
  %Equal.sym(Bool,ends,True{},hit) : {T.at.overlap(_,rev,g,k,x,seed) == Some{expects(rev,g,k,x,seed)} : Maybe<&2,T.Pt>}
  accepted(rev,g,k,x,seed)

def no_miss(-at: Nat -> Nat -> Maybe<&2,T.Pt>,+n: Nat,+d: Nat,+i: Nat,+p: T.Pt,+e: {n == Nat.add(d,i) : Nat},
  miss: Scan.Misses(at,0n,n),hit: {at(d,i) == Some{p} : Maybe<&2,T.Pt>}) -> Empty:
  +ability : N.le(d,n) = (%Equal.sym(Nat,n,Nat.add(d,i),e) : N.le(d,_); N.le_add_right(d,i))
  +cut : {Nat.sub(n,d) == i : Nat} = (%Equal.sym(Nat,n,Nat.add(d,i),e) : {Nat.sub(_,d) == i : Nat}; N.add_sub_cancel_left(d,i))
  +no : {at(d,i) == None{} : Maybe<&2,T.Pt>} = (%cut : {at(d,_) == None{} : Maybe<&2,T.Pt>}; Scan.missed(at,n,0n,d,ability,miss))
  Read.impossible(p,Equal.trans(Maybe<&2,T.Pt>,None{},at(d,i),Some{p},Equal.sym(Maybe<&2,T.Pt>,at(d,i),None{},no),hit))
