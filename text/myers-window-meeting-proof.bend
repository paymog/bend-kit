import Base
import ./text.bend as T
import ./myers-clip-proof.bend as C
import ./myers-frontier-cell-proof.bend as Cell
import ./myers-index-probe-proof.bend as I
import ./myers-odd-split-proof.bend as Odd
import ./myers-opposite-count-proof.bend as Opp
import ./myers-overlap-word-proof.bend as Word
import ./myers-probe-window-proof.bend as W
import ./myers-segment-proof.bend as G
import ./myers-sweep-room-proof.bend as R
import ./myers-window-frontier-proof.bend as Win
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def mass(+off: Nat) -> Nat: Nat.add(off,off)

def bound(+x: Nat,+off: Nat,+cap: Nat,fit: N.le(x,off),room: N.lt(mass(mass(off)),cap)) -> N.lt(x,cap):
  +m = mass(off)
  N.lt_of_le_of_lt(x,mass(m),cap,N.le_trans(x,m,mass(m),N.le_trans(x,off,m,fit,N.le_add_right(off,off)),N.le_add_right(m,m)),room)

def three(+x: Nat,+y: Nat,+z: Nat,+off: Nat,+cap: Nat,hx: N.le(x,off),hy: N.le(y,off),hz: N.le(z,off),room: N.lt(mass(mass(off)),cap)) -> N.lt(Nat.add(Nat.add(x,y),z),cap):
  +m = mass(off)
  N.lt_of_le_of_lt(Nat.add(Nat.add(x,y),z),mass(m),cap,N.add_le_add(Nat.add(x,y),z,m,m,N.add_le_add(x,y,off,off,hx,hy),N.le_trans(z,off,m,hz,N.le_add_right(off,off))),room)

def four(+x: Nat,+y: Nat,+z: Nat,+w: Nat,+off: Nat,+cap: Nat,hx: N.le(x,off),hy: N.le(y,off),hz: N.le(z,off),hw: N.le(w,off),room: N.lt(mass(mass(off)),cap)) -> N.lt(Nat.add(Nat.add(x,y),Nat.add(z,w)),cap):
  +m = mass(off)
  N.lt_of_le_of_lt(Nat.add(Nat.add(x,y),Nat.add(z,w)),mass(m),cap,N.add_le_add(Nat.add(x,y),Nat.add(z,w),m,m,N.add_le_add(x,y,off,off,hx,hy),N.add_le_add(z,w,off,off,hz,hw)),room)

type Space<-g: T.Geo,-left: C.Chars(),-right: C.Chars(),-a: C.Chars(),-b: C.Chars(),-cap: Nat> is Data:
  Space{view: Win.SlicePair<g,left,right,a,b,cap>,old: N.le(U32.to_nat(T.geo.n(g)),U32.to_nat(T.geo.off(g))),
    new: N.le(U32.to_nat(T.geo.m(g)),U32.to_nat(T.geo.off(g))),room: N.lt(mass(mass(U32.to_nat(T.geo.off(g)))),cap)}

def end(+left: C.Chars(),+right: C.Chars(),+seed: Char,+g: T.Geo,+rev: Bool,+d: Nat,+i: Nat) -> U32:
  Cell.end(~W.Reads,~Char,~Char.is_eq,~W.old_at,~W.new_at,W.Reads{left,right,seed},rev,g,d,i)

def old_end(+a: C.Chars(),+b: C.Chars(),+rev: Bool,+d: Nat,+i: Nat) -> Nat:
  Nat.add(d,Odd.end(G.orient(rev,a),G.orient(rev,b),I.width(a),d,i))

def packed_diag(+g: T.Geo,+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+d: Nat,+i: Nat,+e: Nat,+j: Nat,
  geom: Space<g,left,right,a,b,cap>,hd: N.le(d,U32.to_nat(T.geo.off(g))),hi: N.le(i,U32.to_nat(T.geo.off(g))),he: N.le(e,U32.to_nat(T.geo.off(g))),hj: N.le(j,U32.to_nat(T.geo.off(g))),
  align: {Nat.add(Nat.add(d,e),I.width(b)) == Nat.add(Nat.add(i,j),I.width(a)) : Nat}) ->
  {Opp.opposite(g,R.diag(d,i)) == R.diag(e,j) : U32}:
  Space{view,ho,hn,+room} = geom
  Win.SlicePair{old,new,pow,_} = view
  +n = T.geo.n(g)
  +m = T.geo.m(g)
  +off = U32.to_nat(T.geo.off(g))
  +le = Win.width(T.geo.os(g),n,cap,left,a,old)
  +re = Win.width(T.geo.ns(g),m,cap,right,b,new)
  Word.packed(g,d,i,e,j,cap,pow,(%Equal.sym(Nat,U32.to_nat(m),I.width(b),re) : {Nat.add(Nat.add(d,e),_) == Nat.add(Nat.add(i,j),U32.to_nat(n)) : Nat};
    %Equal.sym(Nat,U32.to_nat(n),I.width(a),le) : {Nat.add(Nat.add(d,e),I.width(b)) == Nat.add(Nat.add(i,j),_) : Nat}; align),
    three(d,e,U32.to_nat(m),off,cap,hd,he,hn,room),three(i,j,U32.to_nat(n),off,cap,hi,hj,ho,room))

def to_natural_diag(+g: T.Geo,+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+d: Nat,+i: Nat,+e: Nat,+j: Nat,
  geom: Space<g,left,right,a,b,cap>,hd: N.le(d,U32.to_nat(T.geo.off(g))),hi: N.le(i,U32.to_nat(T.geo.off(g))),he: N.le(e,U32.to_nat(T.geo.off(g))),hj: N.le(j,U32.to_nat(T.geo.off(g))),
  align: {Opp.opposite(g,R.diag(d,i)) == R.diag(e,j) : U32}) ->
  {Nat.add(Nat.add(d,e),I.width(b)) == Nat.add(Nat.add(i,j),I.width(a)) : Nat}:
  Space{view,ho,hn,+room} = geom
  Win.SlicePair{old,new,pow,_} = view
  +n = T.geo.n(g)
  +m = T.geo.m(g)
  +off = U32.to_nat(T.geo.off(g))
  %Win.width(T.geo.ns(g),m,cap,right,b,new) : {Nat.add(Nat.add(d,e),_) == Nat.add(Nat.add(i,j),I.width(a)) : Nat}
  %Win.width(T.geo.os(g),n,cap,left,a,old) : {Nat.add(Nat.add(d,e),U32.to_nat(m)) == Nat.add(Nat.add(i,j),_) : Nat}
  Word.natural(g,d,i,e,j,cap,pow,align,three(d,e,U32.to_nat(m),off,cap,hd,he,hn,room),three(i,j,U32.to_nat(n),off,cap,hi,hj,ho,room))

def count_fit(+g: T.Geo,+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+p: Nat,geom: Space<g,left,right,a,b,cap>,
  size: N.le(p,I.width(a))) -> N.le(p,U32.to_nat(T.geo.off(g))):
  Space{view,ho,_,_} = geom
  Win.SlicePair{old,_,_,_} = view
  +w = U32.to_nat(T.geo.n(g))
  +e = Win.width(T.geo.os(g),T.geo.n(g),cap,left,a,old)
  N.le_trans(p,w,U32.to_nat(T.geo.off(g)),(%Equal.sym(Nat,w,I.width(a),e) : N.le(p,_); size),ho)

def Axes(+g: T.Geo,+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+seed: Char,+rev: Bool,+d: Nat,+i: Nat) -> Data:
  +x = end(left,right,seed,g,rev,d,i)
  Win.Axes<x,U32.sub(x,R.diag(d,i)),d,i,Odd.end(G.orient(rev,a),G.orient(rev,b),I.width(a),d,i),I.width(a)>

def coverage_axes(+g: T.Geo,+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+seed: Char,+cap: Nat,+rev: Bool,+d: Nat,+i: Nat,+e: Nat,+j: Nat,
  +geom: Space<g,left,right,a,b,cap>,hd: N.le(d,U32.to_nat(T.geo.off(g))),he: N.le(e,U32.to_nat(T.geo.off(g))),
  front: Axes(g,left,right,a,b,seed,rev,d,i),back: Axes(g,left,right,a,b,seed,Bool.not(rev),e,j)) ->
  {U32.is_le(T.geo.n(g),U32.add(end(left,right,seed,g,rev,d,i),end(left,right,seed,g,Bool.not(rev),e,j))) ==
    Nat.is_le(I.width(a),Nat.add(old_end(a,b,rev,d,i),old_end(a,b,Bool.not(rev),e,j))) : Bool}:
  Space{+view,_,_,room} = geom
  Win.SlicePair{old,_,pow,_} = view
  Win.Axes{ex,_,p} = front
  Win.Axes{ey,_,q} = back
  +n = T.geo.n(g)
  +off = U32.to_nat(T.geo.off(g))
  +s = Odd.end(G.orient(rev,a),G.orient(rev,b),I.width(a),d,i)
  +t = Odd.end(G.orient(Bool.not(rev),a),G.orient(Bool.not(rev),b),I.width(a),e,j)
  +x = end(left,right,seed,g,rev,d,i)
  +y = end(left,right,seed,g,Bool.not(rev),e,j)
  +u = Nat.add(d,s)
  +v = Nat.add(e,t)
  %Win.width(T.geo.os(g),n,cap,left,a,old) : {U32.is_le(n,U32.add(x,y)) == Nat.is_le(_,Nat.add(u,v)) : Bool}
  Word.cover(g,x,y,u,v,cap,pow,ex,ey,
    four(d,s,e,t,off,cap,hd,count_fit(g,left,right,a,b,cap,s,geom,p),he,count_fit(g,left,right,a,b,cap,t,geom,q),room))

def coverage(+g: T.Geo,+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+seed: Char,+cap: Nat,+rev: Bool,+d: Nat,+i: Nat,+e: Nat,+j: Nat,
  +geom: Space<g,left,right,a,b,cap>,+hd: N.le(d,U32.to_nat(T.geo.off(g))),hi: N.le(i,U32.to_nat(T.geo.off(g))),
  +he: N.le(e,U32.to_nat(T.geo.off(g))),hj: N.le(j,U32.to_nat(T.geo.off(g)))) ->
  {U32.is_le(T.geo.n(g),U32.add(end(left,right,seed,g,rev,d,i),end(left,right,seed,g,Bool.not(rev),e,j))) ==
    Nat.is_le(I.width(a),Nat.add(old_end(a,b,rev,d,i),old_end(a,b,Bool.not(rev),e,j))) : Bool}:
  Space{+view,_,_,_} = geom
  coverage_axes(g,left,right,a,b,seed,cap,rev,d,i,e,j,geom,hd,he,
    Win.best(g,rev,left,right,a,b,seed,cap,d,i,view,hd,hi),Win.best(g,Bool.not(rev),left,right,a,b,seed,cap,e,j,view,he,hj))
