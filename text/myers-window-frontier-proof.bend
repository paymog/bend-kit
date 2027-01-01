import Base
import ./text.bend as T
import ./myers-clip-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ./myers-diagonal-proof.bend as D
import ./myers-frontier-cell-proof.bend as Cell
import ./myers-frontier-proof.bend as F
import ./myers-index-probe-proof.bend as I
import ./myers-match-proof.bend as M
import ./myers-odd-split-proof.bend as Odd
import ./myers-probe-window-proof.bend as Window
import ./myers-reach-limit-proof.bend as Limit
import ./myers-row-seed-proof.bend as Seed
import ./myers-segment-proof.bend as G
import ./myers-segment-word-proof.bend as Word
import ./myers-sweep-room-proof.bend as Room
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type SlicePair<-g: T.Geo,-left: C.Chars(),-right: C.Chars(),-a: C.Chars(),-b: C.Chars(),-cap: Nat> is Data:
  SlicePair{old: Word.Slice<T.geo.os(g),T.geo.n(g),cap,left,a>,new: Word.Slice<T.geo.ns(g),T.geo.m(g),cap,right,b>,
    pow: {cap == L.pow2(32n) : Nat},fit: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),I.width(a)),cap)}

def width(+base: U32,+len: U32,+cap: Nat,+source: C.Chars(),+part: C.Chars(),view: Word.Slice<base,len,cap,source,part>) -> {U32.to_nat(len) == I.width(part) : Nat}:
  Word.Slice{_,_,_,_,e,_} = view
  e

def oracle(+g: T.Geo,+rev: Bool,+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+seed: Char,+cap: Nat,
  view: SlicePair<g,left,right,a,b,cap>) ->
  Window.relation(M.Inputs{G.orient(rev,a),G.orient(rev,b)},D.Env{Window.Reads{left,right,seed},rev,g},U32.to_nat(T.geo.off(g)),U32.to_nat(T.geo.off(g)),I.width(a)):
  SlicePair{old,new,pow,+fit} = view
  Window.Oracle{a,b,cap,{==},old,new,pow,{==},fit,fit}

type Axes<-old: U32,-new: U32,-d: Nat,-i: Nat,-s: Nat,-f: Nat> is Data:
  Axes{ox: {U32.to_nat(old) == Nat.add(d,s) : Nat},ny: {U32.to_nat(new) == Nat.add(i,s) : Nat},count: N.le(s,f)}

def axes(+d: Nat,+i: Nat,+s: Nat,+t: Nat,+f: Nat,+off: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(Nat.add(off,f),cap),
  hd: N.le(d,off),hi: N.le(i,off),result: Limit.Ends<s,t,f>) ->
  Axes<K.axis(U32.from_nat(d),t),U32.sub(K.axis(U32.from_nat(d),t),Room.diag(d,i)),d,i,s,f>:
  Limit.Both{+eq,+bound} = result
  +x = K.axis(U32.from_nat(d),s)
  +y = K.axis(U32.from_nat(i),s)
  %eq : Axes<K.axis(U32.from_nat(d),_),U32.sub(K.axis(U32.from_nat(d),_),Room.diag(d,i)),d,i,s,f>
  %Equal.sym(U32,U32.sub(x,Room.diag(d,i)),y,K.axis_pair(U32.from_nat(d),U32.from_nat(i),s)) : Axes<x,_,d,i,s,f>
  Axes{Window.cast(d,s,cap,pow,Seed.room(d,s,off,f,cap,hd,bound,fit)),Window.cast(i,s,cap,pow,Seed.room(i,s,off,f,cap,hi,bound,fit)),bound}

def packed_best(+env: D.Env<Window.Reads>,+f: Nat,+d: Nat,+i: Nat) -> Nat:
  F.best(~D.Env<Window.Reads>,~D.probe(~Window.Reads,~Char,~Char.is_eq,~Window.old_at,~Window.new_at),env,f,d,i)

def best(+g: T.Geo,+rev: Bool,+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+seed: Char,+cap: Nat,+d: Nat,+i: Nat,
  +view: SlicePair<g,left,right,a,b,cap>,+hd: N.le(d,U32.to_nat(T.geo.off(g))),+hi: N.le(i,U32.to_nat(T.geo.off(g)))) ->
  Axes<Cell.end(~Window.Reads,~Char,~Char.is_eq,~Window.old_at,~Window.new_at,Window.Reads{left,right,seed},rev,g,d,i),
    U32.sub(Cell.end(~Window.Reads,~Char,~Char.is_eq,~Window.old_at,~Window.new_at,Window.Reads{left,right,seed},rev,g,d,i),Room.diag(d,i)),
    d,i,Odd.end(G.orient(rev,a),G.orient(rev,b),I.width(a),d,i),I.width(a)>:
  SlicePair{old,_,pow,fit} = view
  +r = U32.to_nat(T.geo.off(g))
  +f = I.width(a)
  +read : Window.Reads = Window.Reads{left,right,seed}
  +env : D.Env<Window.Reads> = D.Env{read,rev,g}
  +input : M.Inputs = M.Inputs{G.orient(rev,a),G.orient(rev,b)}
  +s = Odd.end(G.orient(rev,a),G.orient(rev,b),f,d,i)
  +t = packed_best(env,f,d,i)
  +len = width(T.geo.os(g),T.geo.n(g),cap,left,a,old)
  %Equal.sym(Nat,U32.to_nat(T.geo.n(g)),f,len) : Axes<K.axis(U32.from_nat(d),packed_best(env,_,d,i)),U32.sub(K.axis(U32.from_nat(d),packed_best(env,_,d,i)),Room.diag(d,i)),d,i,s,f>
  axes(d,i,s,t,f,r,cap,pow,fit,hd,hi,Window.best(input,env,r,r,f,f,d,i,oracle(g,rev,left,right,a,b,seed,cap,view),hd,hi))

def packed_seed(+env: D.Env<Window.Reads>,+f: Nat,+d: Nat,+i: Nat) -> Nat:
  F.seed(~D.Env<Window.Reads>,~D.probe(~Window.Reads,~Char,~Char.is_eq,~Window.old_at,~Window.new_at),env,f,d,i)

def seed(+g: T.Geo,+rev: Bool,+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+origin: Char,+cap: Nat,+d: Nat,+i: Nat,
  +view: SlicePair<g,left,right,a,b,cap>,+hd: N.le(d,U32.to_nat(T.geo.off(g))),+hi: N.le(i,U32.to_nat(T.geo.off(g)))) ->
  Axes<Cell.start(~Window.Reads,~Char,~Char.is_eq,~Window.old_at,~Window.new_at,Window.Reads{left,right,origin},rev,g,d,i),
    U32.sub(Cell.start(~Window.Reads,~Char,~Char.is_eq,~Window.old_at,~Window.new_at,Window.Reads{left,right,origin},rev,g,d,i),Room.diag(d,i)),
    d,i,Odd.seed(G.orient(rev,a),G.orient(rev,b),I.width(a),d,i),I.width(a)>:
  SlicePair{old,_,pow,fit} = view
  +r = U32.to_nat(T.geo.off(g))
  +f = I.width(a)
  +env : D.Env<Window.Reads> = D.Env{Window.Reads{left,right,origin},rev,g}
  +input : M.Inputs = M.Inputs{G.orient(rev,a),G.orient(rev,b)}
  +s = Odd.seed(G.orient(rev,a),G.orient(rev,b),f,d,i)
  +t = packed_seed(env,f,d,i)
  +len = width(T.geo.os(g),T.geo.n(g),cap,left,a,old)
  %Equal.sym(Nat,U32.to_nat(T.geo.n(g)),f,len) : Axes<K.axis(U32.from_nat(d),packed_seed(env,_,d,i)),U32.sub(K.axis(U32.from_nat(d),packed_seed(env,_,d,i)),Room.diag(d,i)),d,i,s,f>
  axes(d,i,s,t,f,r,cap,pow,fit,hd,hi,Window.seed(input,env,r,r,f,f,d,i,oracle(g,rev,left,right,a,b,origin,cap,view),hd,hi))
