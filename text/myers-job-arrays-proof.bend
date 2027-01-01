import Base
import ./text.bend as T
import ./myers-cell-proof.bend as Cell
import ./myers-clip-proof.bend as C
import ./myers-index-probe-proof.bend as W
import ./myers-job-window-proof.bend as Job
import ./myers-middle-optimum-proof.bend as Middle
import ./myers-odd-split-proof.bend as Odd
import ./myers-segment-array-proof.bend as A
import ./myers-probe-window-proof.bend as Probe
import ./myers-segment-proof.bend as G
import ./myers-segment-word-proof.bend as Word
import ./myers-slide-trim-proof.bend as Slide
import ./myers-snake-proof.bend as S
import ./myers-window-frontier-proof.bend as Win
import ./myers-window-meeting-proof.bend as Meet
import ../collections/vec-list-model.bend as V
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type ArrayRoom<-given: Nat,-used: Nat,-cap: Nat> is Data:
  ArrayRoom{depth: N.lt(given,32n),fit: N.lt(used,L.pow2(given)),within: N.le(L.pow2(given),cap)}

type Layout<-left: C.Chars(),-right: C.Chars(),-off: U32,-cap: Nat,-dl: Nat,-dr: Nat,-df: Nat> is Data:
  Layout{machine: Job.Machine<left,right,off,cap>,old: ArrayRoom<dl,W.width(left),cap>,new: ArrayRoom<dr,W.width(right),cap>,frontier: ArrayRoom<df,Meet.mass(U32.to_nat(off)),cap>}

def old(+left: C.Chars(),+dl: Nat,+il: Char) -> Array<Char>: V.build(Char,dl,il,left)
def new(+right: C.Chars(),+dr: Nat,+ir: Char) -> Array<Char>: V.build(Char,dr,ir,right)

def ctx(+left: C.Chars(),+right: C.Chars(),+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words()) -> T.Ctx<Char>:
  T.Ctx{old(left,dl,il),new(right,dr,ir),Cell.array(df,vf),Cell.array(df,vb)}

def lookup(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+g: T.Geo,+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+rev: Bool,
  layout: Layout<left,right,T.geo.off(g),cap,dl,dr,df>,geom: Meet.Space<g,left,right,a,b,cap>) ->
  S.Lookup(Probe.Reads,Char,old(left,dl,il),new(right,dr,ir),Probe.old_at,Probe.new_at,Probe.Reads{left,right,il},rev,g):
  Layout{_,ArrayRoom{da,lf,_},ArrayRoom{db,rf,_},_} = layout
  Meet.Space{Win.SlicePair{va,vb,pow,_},ha,hb,+room} = geom
  +off = U32.to_nat(T.geo.off(g))
  +n = U32.to_nat(T.geo.n(g))
  +m = U32.to_nat(T.geo.m(g))
  A.lookup(g,rev,left,right,il,ir,il,dl,dr,a,b,cap,va,vb,pow,da,db,N.le_of_lt(W.width(left),L.pow2(dl),lf),N.le_of_lt(W.width(right),L.pow2(dr),rf),
    N.le_of_lt(n,cap,Meet.bound(n,off,cap,ha,room)),N.le_of_lt(m,cap,Meet.bound(m,off,cap,hb,room)))

def slide_space(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+g: T.Geo,+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+rev: Bool,
  layout: Layout<left,right,T.geo.off(g),cap,dl,dr,df>,+geom: Meet.Space<g,left,right,a,b,cap>) ->
  Slide.Trimmed<G.orient(rev,a),G.orient(rev,b),Odd.end(G.orient(rev,a),G.orient(rev,b),W.width(a),0n,0n),old(left,dl,il),new(right,dr,ir),
    T.slide(~Char,~Char.is_eq,old(left,dl,il),new(right,dr,ir),rev,g,0,0)>:
  Meet.Space{view,_,_,_} = geom
  Slide.exact(g,rev,left,right,a,b,il,cap,old(left,dl,il),new(right,dr,ir),view,lookup(left,right,a,b,g,cap,dl,dr,df,il,ir,rev,layout,geom))

def slide(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+g: T.Geo,+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+rev: Bool,
  +layout: Layout<left,right,T.geo.off(g),cap,dl,dr,df>,va: Word.Slice<T.geo.os(g),T.geo.n(g),cap,left,a>,vb: Word.Slice<T.geo.ns(g),T.geo.m(g),cap,right,b>) ->
  Slide.Trimmed<G.orient(rev,a),G.orient(rev,b),Odd.end(G.orient(rev,a),G.orient(rev,b),W.width(a),0n,0n),old(left,dl,il),new(right,dr,ir),
    T.slide(~Char,~Char.is_eq,old(left,dl,il),new(right,dr,ir),rev,g,0,0)>:
  Layout{machine,_,_,_} = layout
  slide_space(left,right,a,b,g,cap,dl,dr,df,il,ir,rev,layout,Job.pair_space(g,left,right,a,b,cap,va,vb,machine))

def middle_room(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+g: T.Geo,+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words(),
  +layout: Layout<left,right,T.geo.off(g),cap,dl,dr,df>,+geom: Meet.Space<g,left,right,a,b,cap>,room: Job.RadiusArgs<g,a,b,cap,L.pow2(df)>) ->
  Middle.Split<a,b,g,old(left,dl,il),new(right,dr,ir),df,T.middle(~Char,~Char.is_eq,ctx(left,right,dl,dr,df,il,ir,vf,vb),g)>:
  Layout{Job.Machine{pow,_,_},_,_,ArrayRoom{wd,_,within}} = layout
  Job.RadiusArgs{slack,full,center,edge,sentinel} = room
  Middle.exact(left,right,a,b,il,g,old(left,dl,il),new(right,dr,ir),df,L.pow2(df),slack,vf,vb,cap,
    lookup(left,right,a,b,g,cap,dl,dr,df,il,ir,False{},layout,geom),lookup(left,right,a,b,g,cap,dl,dr,df,il,ir,True{},layout,geom),
    geom,wd,{==},pow,within,edge,sentinel,center,full)

def middle(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+g: T.Geo,+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words(),
  +layout: Layout<left,right,T.geo.off(g),cap,dl,dr,df>,+va: Word.Slice<T.geo.os(g),T.geo.n(g),cap,left,a>,+vb0: Word.Slice<T.geo.ns(g),T.geo.m(g),cap,right,b>) ->
  Middle.Split<a,b,g,old(left,dl,il),new(right,dr,ir),df,T.middle(~Char,~Char.is_eq,ctx(left,right,dl,dr,df,il,ir,vf,vb),g)>:
  Layout{+machine,_,_,ArrayRoom{_,size,_}} = layout
  middle_room(left,right,a,b,g,cap,dl,dr,df,il,ir,vf,vb,layout,Job.pair_space(g,left,right,a,b,cap,va,vb0,machine),
    Job.radius_args(g,left,right,a,b,L.pow2(df),cap,va,vb0,machine,size))
