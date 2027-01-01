import Base
import ./text.bend as T
import ./myers-window-meeting-proof.bend as Meet
import ./myers-clip-proof.bend as C
import ./myers-diagonal-proof.bend as D
import ./myers-greedy-trim-proof.bend as Greedy
import ./myers-index-probe-proof.bend as W
import ./myers-odd-split-proof.bend as Odd
import ./myers-probe-window-proof.bend as Probe
import ./myers-segment-proof.bend as G
import ./myers-snake-proof.bend as S
import ./myers-window-frontier-proof.bend as Win
import bend-mathlib@0.8.0.0/nat.bend as N

type Trimmed<-a: C.Chars(),-b: C.Chars(),-n: Nat,-left: Array<Char>,-right: Array<Char>,-out: Array<Char> & Array<Char> & U32> is Type:
  Trimmed{w: U32,width: {U32.to_nat(w) == n : Nat},trim: Greedy.Prefix<a,b,n>,exact: {out == (left,right,w) : Array<Char> & Array<Char> & U32}}

def result(+g: T.Geo,+rev: Bool,+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+seed: Char,-la: Array<Char>,-ra: Array<Char>,
  proof: Meet.Axes(g,left,right,a,b,seed,rev,0n,0n),
  exact: {T.slide(~Char,~Char.is_eq,la,ra,rev,g,0,0) == (la,ra,Meet.end(left,right,seed,g,rev,0n,0n)) : Array<Char> & Array<Char> & U32}) ->
  Trimmed<G.orient(rev,a),G.orient(rev,b),Odd.end(G.orient(rev,a),G.orient(rev,b),W.width(a),0n,0n),la,ra,T.slide(~Char,~Char.is_eq,la,ra,rev,g,0,0)>:
  Win.Axes{count,_,_} = proof
  +old = G.orient(rev,a)
  +new = G.orient(rev,b)
  Trimmed{Meet.end(left,right,seed,g,rev,0n,0n),count,Greedy.initial(old,new,W.width(a)),exact}

def exact(+g: T.Geo,+rev: Bool,+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+seed: Char,+cap: Nat,-la: Array<Char>,-ra: Array<Char>,
  view: Win.SlicePair<g,left,right,a,b,cap>,look: S.Lookup(Probe.Reads,Char,la,ra,Probe.old_at,Probe.new_at,Probe.Reads{left,right,seed},rev,g)) ->
  Trimmed<G.orient(rev,a),G.orient(rev,b),Odd.end(G.orient(rev,a),G.orient(rev,b),W.width(a),0n,0n),la,ra,T.slide(~Char,~Char.is_eq,la,ra,rev,g,0,0)>:
  +off = U32.to_nat(T.geo.off(g))
  +read : Probe.Reads = Probe.Reads{left,right,seed}
  result(g,rev,left,right,a,b,seed,la,ra,Win.best(g,rev,left,right,a,b,seed,cap,0n,0n,view,N.zero_le(off),N.zero_le(off)),
    D.slide(~Probe.Reads,~Char,~Char.is_eq,~Probe.old_at,~Probe.new_at,read,la,ra,g,rev,look,0n,0n,0n))
