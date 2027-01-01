import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-clip-proof.bend as Ch
import ./myers-first-optimal-proof.bend as First
import ./myers-frontier-radius-proof.bend as Radius
import ./myers-frontier-search-proof.bend as Search
import ./myers-index-probe-proof.bend as W
import ./myers-landing-point-proof.bend as Landing
import ./myers-middle-history-proof.bend as History
import ./myers-middle-replay-proof.bend as M
import ./myers-point-optimum-proof.bend as Pt
import ./myers-probe-window-proof.bend as Probe
import ./myers-round-replay-proof.bend as R
import ./myers-snake-proof.bend as S
import ./myers-window-meeting-proof.bend as Meet
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Split<-a: Ch.Chars(),-b: Ch.Chars(),-g: T.Geo,-left: Array<Char>,-right: Array<Char>,-depth: Nat,-out: T.Ctx<Char> & Maybe<&2,T.Pt>> is Type:
  Split{p: T.Pt,front: C.Words(),back: C.Words(),point: Pt.Point<a,b,g,p>,
    exact: {out == (T.Ctx{left,right,C.array(depth,front),C.array(depth,back)},Some{p}) : T.Ctx<Char> & Maybe<&2,T.Pt>}}

def fix_result(+a: Ch.Chars(),+b: Ch.Chars(),+g: T.Geo,-la: Array<Char>,-ra: Array<Char>,+depth: Nat,+mid: R.State,
  -run: T.Ctx<Char> & Maybe<&2,T.Pt>,eq: {run == R.view(~Char,la,ra,depth,mid) : T.Ctx<Char> & Maybe<&2,T.Pt>},proof: Landing.Split<a,b,g,mid>) -> Split<a,b,g,la,ra,depth,run>:
  Landing.Split{+p,+front,+back,point,out} = proof
  +result : R.State = R.State{front,back,Some{p}}
  Split{p,front,back,point,Equal.trans(T.Ctx<Char> & Maybe<&2,T.Pt>,run,R.view(~Char,la,ra,depth,mid),R.view(~Char,la,ra,depth,result),eq,
    Equal.cong(R.State,T.Ctx<Char> & Maybe<&2,T.Pt>,state => R.view(~Char,la,ra,depth,state),mid,result,out))}

def certify(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,-la: Array<Char>,-ra: Array<Char>,+depth: Nat,+slack: Nat,+vf: C.Words(),+vb: C.Words(),+cap: Nat,
  +geom: Meet.Space<g,left,right,a,b,cap>,pow: {cap == L.pow2(32n) : Nat},full: {M.radius_count(g) == 1n+Nat.add(W.width(a),W.width(b)) : Nat},
  room: Radius.Limits<g,0,M.radius_count(g),slack,cap>,
  checked: {T.middle(~Char,~Char.is_eq,T.Ctx{la,ra,C.array(depth,vf),C.array(depth,vb)},g) ==
    R.view(~Char,la,ra,depth,M.middle(~Probe.Reads,~Char,~Char.is_eq,~Probe.old_at,~Probe.new_at,Probe.Reads{left,right,seed},M.radius_count(g),M.start(g,vf,vb),g,0)) : T.Ctx<Char> & Maybe<&2,T.Pt>} &
    Search.History<First.Step(left,right,seed,g),M.radius_count(g),slack,0,C.write(vf,M.sentinel(g),0),C.write(vb,M.sentinel(g),0),
      M.middle(~Probe.Reads,~Char,~Char.is_eq,~Probe.old_at,~Probe.new_at,Probe.Reads{left,right,seed},M.radius_count(g),M.start(g,vf,vb),g,0)>) ->
  Split<a,b,g,la,ra,depth,T.middle(~Char,~Char.is_eq,T.Ctx{la,ra,C.array(depth,vf),C.array(depth,vb)},g)>:
  (eq,history) = checked
  +n = M.radius_count(g)
  +read : Probe.Reads = Probe.Reads{left,right,seed}
  +mid = M.middle(~Probe.Reads,~Char,~Char.is_eq,~Probe.old_at,~Probe.new_at,read,n,M.start(g,vf,vb),g,0)
  fix_result(a,b,g,la,ra,depth,mid,T.middle(~Char,~Char.is_eq,T.Ctx{la,ra,C.array(depth,vf),C.array(depth,vb)},g),eq,
    Landing.exact(left,right,a,b,seed,g,cap,mid,geom,First.search(left,right,a,b,seed,g,cap,n,slack,C.write(vf,M.sentinel(g),0),C.write(vb,M.sentinel(g),0),mid,geom,pow,full,room,history)))

def exact(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,-la: Array<Char>,-ra: Array<Char>,+depth: Nat,+limit: Nat,+slack: Nat,+vf: C.Words(),+vb: C.Words(),+cap: Nat,
  fl: S.Lookup(Probe.Reads,Char,la,ra,Probe.old_at,Probe.new_at,Probe.Reads{left,right,seed},False{},g),
  bl: S.Lookup(Probe.Reads,Char,la,ra,Probe.old_at,Probe.new_at,Probe.Reads{left,right,seed},True{},g),
  +geom: Meet.Space<g,left,right,a,b,cap>,wd: N.lt(depth,32n),slots_pow: {limit == L.pow2(depth) : Nat},+pow: {cap == L.pow2(32n) : Nat},+within: N.le(limit,cap),
  +edge: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),M.radius_count(g)),limit),sentinel: N.lt(U32.to_nat(M.sentinel(g)),L.pow2(depth)),
  +center: {U32.to_nat(T.geo.off(g)) == Nat.add(Nat.add(M.radius_count(g),slack),0n) : Nat},full: {M.radius_count(g) == 1n+Nat.add(W.width(a),W.width(b)) : Nat}) ->
  Split<a,b,g,la,ra,depth,T.middle(~Char,~Char.is_eq,T.Ctx{la,ra,C.array(depth,vf),C.array(depth,vb)},g)>:
  Meet.Space{_,+old_fit,_,_} = geom
  +read : Probe.Reads = Probe.Reads{left,right,seed}
  +room : Radius.Limits<g,0,M.radius_count(g),slack,cap> = Radius.Limit{center,N.lt_of_lt_of_le(Nat.add(U32.to_nat(T.geo.off(g)),M.radius_count(g)),limit,cap,edge,within),old_fit}
  certify(left,right,a,b,seed,g,la,ra,depth,slack,vf,vb,cap,geom,pow,full,room,
    History.exact(~Probe.Reads,~Char,~Char.is_eq,~Probe.old_at,~Probe.new_at,read,la,ra,g,fl,bl,depth,limit,slack,vf,vb,cap,wd,slots_pow,pow,within,edge,sentinel,center,old_fit))
