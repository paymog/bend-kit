import Base
import ./stats.bend as S
import ./histogram-count-proof.bend as C
import ./histogram-search-proof.bend as H
import ./histogram-mass-proof.bend as M
import ./histogram-edges-proof.bend as E
import ./histogram-read-proof.bend as R
import ../lemmas/array.bend as A
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import ../f32array/allocation-proof.bend as Alloc
import bend-kit-f64@0.1.4.0/f64.bend as F
import bend-mathlib@0.8.0.0/nat.bend as N

def zero_prefix(+k: Nat,+n: Nat) -> {M.prefix(k,Alloc.replicate(U32,0,n)) == 0n : Nat}:
  match k n:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: zero_prefix(p,q)

def finish_count(+k: U32,+d: Nat,+initial: List<&2,U32>,+n: Nat,-out: Array<U32>,
  hd: P.lt(d,32n), hk: N.lt(C.n(k),C.cap(d)), proof: C.Counted(k,d,initial,n,out)) ->
  {M.mass(S.Stats.histogram.finish(k,out)) == Nat.add(M.prefix(C.n(k),initial),n) : Nat}:
  match proof:
    case Tuple{+end,Tuple{eq,mass}}:
      %Equal.sym(Array<U32>,out,C.build(d,end),eq) :
        {M.mass(S.Stats.histogram.finish(k,_)) == Nat.add(M.prefix(C.n(k),initial),n) : Nat}
      Equal.trans(Nat,M.mass(S.Stats.histogram.finish(k,C.build(d,end))),M.prefix(C.n(k),end),
        Nat.add(M.prefix(C.n(k),initial),n),R.finish(k,d,end,hd,hk),mass)

def zero_count(+xs: List<&2,F.F64>,+lo: F.F64,+hi: F.F64,+k: U32,+d: Nat,+bound: Nat,+t: A.Tree<F.F64>,
  +limit: Nat,+word: {limit == L.pow2(32n) : Nat},+he: {bound == C.cap(d) : Nat},+hd: P.lt(d,32n),+hk: N.lt(C.n(k),C.cap(d)),hp: H.le(1,k),
  h: N.lt(List.length(&2,F.F64,xs),limit)) ->
  {M.mass(S.Stats.histogram.bounds(k,xs,d,lo,(A.reify(F.F64,t),hi))) == C.arrivals(xs,lo,hi) : Nat}:
  +initial = Alloc.replicate(U32,0,bound)
  +plen = M.prefix(C.n(k),initial)
  +n = C.arrivals(xs,lo,hi)
  +z = zero_prefix(C.n(k),bound)
  +hl : N.le(C.cap(d),M.len(initial)) =
    (%Equal.sym(Nat,M.len(initial),bound,Alloc.replicate_len(U32,0,bound)) : N.le(C.cap(d),_)
      %he : N.le(_,bound)
      N.le_refl(bound))
  +hr : C.room(k,initial,xs,limit) = (%Equal.sym(Nat,plen,0n,z) : N.lt(Nat.add(_,List.length(&2,F.F64,xs)),limit); h)
  %Equal.sym(Array<U32>,Array.new(U32,d,0),C.build(d,initial),Alloc.new_build(U32,0,d,bound)) :
    {M.mass(S.Stats.histogram.finish(k,S.Stats.histogram.count(xs,k,lo,hi,(A.reify(F.F64,t),_)))) == n : Nat}
  %z : {M.mass(S.Stats.histogram.finish(k,S.Stats.histogram.count(xs,k,lo,hi,(A.reify(F.F64,t),C.build(d,initial))))) == Nat.add(_,n) : Nat}
  finish_count(k,d,initial,n,S.Stats.histogram.count(xs,k,lo,hi,(A.reify(F.F64,t),C.build(d,initial))),hd,hk,
    C.count(xs,lo,hi,k,d,t,initial,limit,word,hd,hk,hp,hl,hr))

def from_snapshot(+xs: List<&2,F.F64>,+lo: F.F64,+hi: F.F64,+k: U32,+d: Nat,+bound: Nat,-arr: Array<F.F64>,
  +limit: Nat,word: {limit == L.pow2(32n) : Nat},he: {bound == C.cap(d) : Nat},hd: P.lt(d,32n),hk: N.lt(C.n(k),C.cap(d)),hp: H.le(1,k),
  h: N.lt(List.length(&2,F.F64,xs),limit),s: A.Snapshot(F.F64,arr)) ->
  {M.mass(S.Stats.histogram.bounds(k,xs,d,lo,(arr,hi))) == C.arrivals(xs,lo,hi) : Nat}:
  match s:
    case Tuple{+t,Tuple{e,_}}:
      %e : {M.mass(S.Stats.histogram.bounds(k,xs,d,lo,(_,hi))) == C.arrivals(xs,lo,hi) : Nat}
      zero_count(xs,lo,hi,k,d,bound,t,limit,word,he,hd,hk,hp,h)

def endpoint(+edges: List<&2,F.F64>,+initial: List<&2,F.F64>,+d: Nat,+j: U32,
  hd: P.lt(d,32n),+h: N.lt(C.n(j),E.len(edges)),+hk: P.lt(C.n(j),C.cap(d)),hl: N.le(E.len(edges),E.len(initial))) ->
  {(E.build(d,E.fill(edges,initial,0n)),E.at(edges,C.n(j))) == Array.get(F.F64,E.build(d,E.fill(edges,initial,0n)),j) : Array<F.F64> & F.F64}:
  +full = E.fill(edges,initial,0n)
  %E.wrote_at(edges,initial,0n,C.n(j),h,hl) :
    {(E.build(d,full),_) == Array.get(F.F64,E.build(d,full),j) : Array<F.F64> & F.F64}
  P.get_r(F.F64,E.zero(),d,full,j,hd,hk)

def representable(+edges: List<&2,F.F64>,+xs: List<&2,F.F64>,+k: U32,+d: Nat,+bound: Nat,
  +limit: Nat,word: {limit == L.pow2(32n) : Nat},
  +he: {bound == C.cap(d) : Nat},+hd: P.lt(d,32n),+hb: N.lt(bound,L.pow2(32n)),+hk: N.lt(C.n(k),bound),
  +hp: H.le(1,k),+len: {E.len(edges) == 1n+C.n(k) : Nat},h: N.lt(List.length(&2,F.F64,xs),limit)) ->
  {M.mass(S.Stats.histogram.first(k,xs,d,Array.get(F.F64,S.Stats.histogram.edges(edges,Array.new(F.F64,d,E.zero()),0),0))) ==
    C.arrivals(xs,E.at(edges,0n),E.at(edges,C.n(k))) : Nat}:
  +initial = Alloc.replicate(F.F64,E.zero(),bound)
  +full = E.fill(edges,initial,0n)
  +lo = E.at(edges,0n)
  +hi = E.at(edges,C.n(k))
  +next = C.n(k)
  +capacity : N.lt(next,C.cap(d)) = (%he : N.lt(next,_); hk)
  +size : N.le(E.len(edges),bound) = (%Equal.sym(Nat,E.len(edges),1n+next,len) : N.le(_,bound); N.succ_le_of_lt(next,bound,hk))
  +heights : N.le(bound,E.len(initial)) =
    (%Equal.sym(Nat,E.len(initial),bound,Alloc.replicate_len(F.F64,E.zero(),bound)) : N.le(bound,_); N.le_refl(bound))
  +its : N.le(E.len(edges),E.len(initial)) = N.le_trans(E.len(edges),bound,E.len(initial),size,heights)
  +at_hi : N.lt(next,E.len(edges)) = (%Equal.sym(Nat,E.len(edges),1n+next,len) : N.lt(next,_); N.lt_succ_self(next))
  +at_lo : N.lt(0n,E.len(edges)) = N.lt_of_le_of_lt(0n,next,E.len(edges),N.zero_le(next),at_hi)
  +zero_in : N.lt(0n,C.cap(d)) = N.lt_of_le_of_lt(0n,next,C.cap(d),N.zero_le(next),capacity)
  %Equal.sym(Array<F.F64>,Array.new(F.F64,d,E.zero()),E.build(d,initial),Alloc.new_build(F.F64,E.zero(),d,bound)) :
    {M.mass(S.Stats.histogram.first(k,xs,d,Array.get(F.F64,S.Stats.histogram.edges(edges,_,0),0))) == C.arrivals(xs,lo,hi) : Nat}
  %Equal.sym(Array<F.F64>,S.Stats.histogram.edges(edges,E.build(d,initial),0),E.build(d,full),
    E.write_edges(edges,initial,d,bound,0n,0,hd,he,hb,heights,size,{==})) :
    {M.mass(S.Stats.histogram.first(k,xs,d,Array.get(F.F64,_,0))) == C.arrivals(xs,lo,hi) : Nat}
  %endpoint(edges,initial,d,0,hd,at_lo,zero_in,its) :
    {M.mass(S.Stats.histogram.first(k,xs,d,_)) == C.arrivals(xs,lo,hi) : Nat}
  %endpoint(edges,initial,d,k,hd,at_hi,capacity,its) :
    {M.mass(S.Stats.histogram.bounds(k,xs,d,lo,_)) == C.arrivals(xs,lo,hi) : Nat}
  from_snapshot(xs,lo,hi,k,d,bound,E.build(d,full),limit,word,he,hd,capacity,hp,h,A.snapshot(F.F64,E.build(d,full)))

def expected(edges: List<&2,F.F64>,+xs: List<&2,F.F64>) -> Nat:
  match edges:
    case Con{+lo,Con{+next,+tail}}:
      C.arrivals(xs,lo,E.at(lo <> next <> tail,1n+E.len(tail)))
    case _: 0n
