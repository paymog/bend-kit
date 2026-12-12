import Base
import ./f64.bend as F
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-fast-limbs-proof.bend as Limbs
import ./decimal-fast-entry-room-proof.bend as Room
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-initial-window-proof.bend as Init
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import bend-mathlib@0.8.0.0/nat.bend as N

type Narrowed<-cap: Nat,-d: Nat,-n: Nat,-lim: Nat,-out: Maybe<&2,F.Floor>> is Type:
  Missed{choice: {out == None{} : Maybe<&2,F.Floor>}}
  Found{packed: F.W4,exact: Bool,choice: {out == Some{F.Floor{packed,exact}} : Maybe<&2,F.Floor>},
    rank: {W.rank(cap,F.Fast.low(packed)) == Q.rank(packed,cap) : Nat},fit: N.lt(Q.rank(packed,cap),lim),
    edge: Init.Edge<W.rank(cap,F.Fast.low(packed)),d,n,exact>}

def edge(+a: Nat,+q: Nat,+d: Nat,+n: Nat,+exact: Bool,+rank: {a == q : Nat},
    l: N.le(Nat.mul(q,d),n),h: N.lt(n,Nat.mul(1n+q,d)),e: Cell.Endpoint(exact,Nat.mul(q,d),n)) -> Init.Edge<a,d,n,exact>:
  %Equal.sym(Nat,a,q,rank) : Init.Edge<_,d,n,exact>
  Init.Edge{l,h,e}

def found(+cap: Nat,+d: Nat,+n: Nat,+lim: Nat,+packed: F.W4,+exact: Bool,+out: Maybe<&2,F.Floor>,
    choice: {out == Some{F.Floor{packed,exact}} : Maybe<&2,F.Floor>},+lower: N.le(Nat.mul(Q.rank(packed,cap),d),n),
    upper: N.lt(n,Nat.mul(1n+Q.rank(packed,cap),d)),end: Cell.Endpoint(exact,Nat.mul(Q.rank(packed,cap),d),n),
    limit: N.lt(n,Nat.mul(lim,d)),fits: N.le(lim,Product.block(cap))) -> Narrowed<cap,d,n,lim,out>:
  +q = Q.rank(packed,cap)
  +fit = Room.quotient(q,n,d,lim,lower,limit)
  +rank = Limbs.low_rank(cap,packed,N.lt_of_lt_of_le(q,lim,Product.block(cap),fit,fits))
  Found{packed,exact,choice,rank,fit,edge(W.rank(cap,F.Fast.low(packed)),q,d,n,exact,rank,lower,upper,end)}

def narrow(+cap: Nat,+d: Nat,+n: Nat,+lim: Nat,+out: Maybe<&2,F.Floor>,
    limit: N.lt(n,Nat.mul(lim,d)),fits: N.le(lim,Product.block(cap)),proof: Floor.RationalFloor<cap,d,n,out>) -> Narrowed<cap,d,n,lim,out>:
  match proof:
    case Floor.Fallback{choice}: Missed{choice}
    case Floor.Accepted{q,exact,choice,l,h,e}: found(cap,d,n,lim,q,exact,out,choice,l,h,e,limit,fits)
