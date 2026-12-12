import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ./myers-diagonal-proof.bend as D
import ./myers-frontier-cell-proof.bend as Cell
import ./myers-opposite-count-proof.bend as Opp
import ./myers-row-diagonal-proof.bend as Diag
import ./myers-row-seed-proof.bend as Seed
import ./myers-row-slots-proof.bend as Slots
import ./myers-sweep-room-proof.bend as Room
import ./myers-sweep-row-proof.bend as Row
import ./myers-wave-proof.bend as W
import ../lemmas/perfect.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def slot(+g: T.Geo,+k: U32) -> {C.opposite(g,k) == C.at(g,Opp.opposite(g,k)) : U32}:
  +off = T.geo.off(g)
  +n = T.geo.n(g)
  +m = T.geo.m(g)
  %K.bias(off,n,m) : {U32.sub(_,k) == C.at(g,Opp.opposite(g,k)) : U32}
  Equal.sym(U32,C.at(g,Opp.opposite(g,k)),U32.sub(U32.add(off,Opp.delta(g)),k),K.bias(off,Opp.delta(g),k))

def value(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+r: Nat,+base: Nat,+d: Nat,+i: Nat,+k: U32,+ys: C.Words(),+cap: Nat,
  +diag: {Opp.opposite(g,k) == Room.diag(d,i) : U32},+sum: {r == Nat.add(d,i) : Nat},+pow: {cap == L.pow2(32n) : Nat},
  center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,r) : Nat},edge: N.lt(Nat.add(Nat.add(base,r),r),cap),
  rows: Row.Entries(ys,base,1n+r,j => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),r,j))) ->
  {C.read(ys,C.opposite(g,k)) == Cell.end(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,i) : U32}:
  +n = Nat.add(d,i)
  +off = T.geo.off(g)
  +x = Cell.end(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,d,i)
  +nr = Equal.sym(Nat,r,n,sum)
  +good = N.lt_of_le_of_lt(d,r,1n+r,(%nr : N.le(d,_); N.le_add_right(d,i)),N.lt_succ_self(r))
  +p = Diag.position(g,base,d,i,cap,pow,(%sum : {U32.to_nat(off) == Nat.add(base,_) : Nat}; center),(%sum : N.lt(Nat.add(Nat.add(base,_),_),cap); edge))
  +at : {U32.to_nat(C.opposite(g,k)) == Slots.slot(base,d) : Nat} = (
    %Equal.sym(U32,C.opposite(g,k),C.at(g,Opp.opposite(g,k)),slot(g,k)) : {U32.to_nat(_) == Slots.slot(base,d) : Nat};
    %Equal.sym(U32,Opp.opposite(g,k),Room.diag(d,i),diag) : {U32.to_nat(C.at(g,_)) == Slots.slot(base,d) : Nat}; p)
  %Equal.sym(Nat,U32.to_nat(C.opposite(g,k)),Slots.slot(base,d),at) : {Row.value(ys,_) == x : U32}
  +w = Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),r,d)
  %Equal.sym(U32,x,w,Cell.entry(~E,~A,~eq,~ax,~bx,lookup_state,rev,g,r,d,i,sum)) : {Row.value(ys,Slots.slot(base,d)) == _ : U32}
  Row.get(ys,base,1n+r,j => Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),r,j),d,good,rows)

def present(x: Maybe<&2,T.Pt>) -> Bool:
  match x:
    case None{}: False{}
    case Some{_}: True{}

def impossible(+p: T.Pt,e: {None{} == Some{p} : Maybe<&2,T.Pt>}) -> Empty:
  P.ft(Equal.cong(Maybe<&2,T.Pt>,Bool,present,None{},Some{p},e))

type Hit<-ys: C.Words(),-g: T.Geo,-r: U32,-k: U32,-rev: Bool,-x: U32,-seed: U32,-p: T.Pt> is Data:
  Hit{gate: {C.on(rev,g,r,k) == True{} : Bool},cover: {U32.is_le(T.geo.n(g),U32.add(x,C.read(ys,C.opposite(g,k)))) == True{} : Bool},
    point: {T.at.point(rev,g,k,x,seed) == Some{p} : Maybe<&2,T.Pt>}}

def typed(+ys: C.Words(),+g: T.Geo,+r: U32,+k: U32,+rev: Bool,+x: U32,+seed: U32,+p: T.Pt,gate: Bool,cover: Bool,
  +eg: {C.on(rev,g,r,k) == gate : Bool},+ec: {U32.is_le(T.geo.n(g),U32.add(x,C.read(ys,C.opposite(g,k)))) == cover : Bool},
  hit: {Bool.pick(Maybe<&2,T.Pt>,gate,T.at.overlap(cover,rev,g,k,x,seed),None{}) == Some{p} : Maybe<&2,T.Pt>}) -> Hit<ys,g,r,k,rev,x,seed,p>:
  match gate cover:
    case False{} _: Empty.absurd(Hit<ys,g,r,k,rev,x,seed,p>,impossible(p,hit))
    case True{} False{}: Empty.absurd(Hit<ys,g,r,k,rev,x,seed,p>,impossible(p,hit))
    case True{} True{}: Hit{eg,ec,hit}

def found(+ys: C.Words(),+g: T.Geo,+r: U32,+k: U32,+rev: Bool,+x: U32,+seed: U32,+p: T.Pt,
  hit: {W.hit(ys,g,r,k,rev,x,seed) == Some{p} : Maybe<&2,T.Pt>}) -> Hit<ys,g,r,k,rev,x,seed,p>:
  typed(ys,g,r,k,rev,x,seed,p,C.on(rev,g,r,k),U32.is_le(T.geo.n(g),U32.add(x,C.read(ys,C.opposite(g,k)))),{==},{==},hit)
