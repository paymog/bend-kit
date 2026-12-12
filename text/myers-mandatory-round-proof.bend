import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-candidate-hit-proof.bend as Hit
import ./myers-cell-proof.bend as C
import ./myers-clip-proof.bend as Ch
import ./myers-frontier-radius-proof.bend as Radius
import ./myers-frontier-round-proof.bend as F
import ./myers-frontier-search-proof.bend as Search
import ./myers-frontier-sweep-proof.bend as Scan
import ./myers-meeting-candidate-proof.bend as Candidate
import ./myers-optimum-round-proof.bend as Opt
import ./myers-opposite-slot-proof.bend as Slot
import ./myers-overlap-read-proof.bend as Read
import ./myers-probe-window-proof.bend as W
import ./myers-round-replay-proof.bend as R
import ./myers-window-meeting-proof.bend as Meet
import bend-mathlib@0.8.0.0/nat.bend as N
import ./myers-diagonal-proof.bend as D
import ./myers-row-seed-proof.bend as Seed

def Check(+left: Ch.Chars(),+right: Ch.Chars(),+seed: Char,+g: T.Geo,+r: U32,+base: Nat,+f: C.Words(),+b: C.Words(),+mid: R.State) -> Data:
  Search.Evidence(~W.Reads,~Char,~Char.is_eq,~W.old_at,~W.new_at,W.Reads{left,right,seed},g,r,base,f,b,mid)

def SeedReady(+left: Ch.Chars(),+right: Ch.Chars(),+seed: Char,+g: T.Geo,+base: Nat,+b: C.Words(),+n: Nat) -> Data:
  Seed.Ready(~D.Env<W.Reads>,~D.probe(~W.Reads,~Char,~Char.is_eq,~W.old_at,~W.new_at),D.Env{W.Reads{left,right,seed},True{},g},U32.to_nat(T.geo.n(g)),g,b,base,n)

def Prior(+left: Ch.Chars(),+right: Ch.Chars(),+seed: Char,+g: T.Geo,+r: U32,+base: Nat,+b: C.Words()) -> Data:
  SeedReady(left,right,seed,g,base,b,U32.to_nat(r))
def fit(+g: T.Geo,+base: Nat,+r: Nat,center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,r) : Nat}) -> N.le(r,U32.to_nat(T.geo.off(g))):
  %Equal.sym(Nat,U32.to_nat(T.geo.off(g)),Nat.add(base,r),center) : N.le(r,_)
  N.le_add_left(r,base)

def edge(+base: Nat,+r: Nat,+cap: Nat,room: N.lt(1n+Nat.add(Nat.add(base,r),r),cap)) -> N.lt(Nat.add(Nat.add(base,r),r),cap):
  +s = Nat.add(Nat.add(base,r),r)
  N.lt_trans(s,1n+s,cap,N.lt_succ_self(s),room)

def odd_center(+g: T.Geo,+r: U32,+base: Nat,+k: Nat,center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},
  at: {U32.to_nat(r) == 1n+k : Nat},prev: {U32.to_nat(U32.sub(r,1)) == k : Nat}) ->
  {U32.to_nat(T.geo.off(g)) == Nat.add(1n+base,U32.to_nat(U32.sub(r,1))) : Nat}:
  %Equal.sym(Nat,U32.to_nat(U32.sub(r,1)),k,prev) : {U32.to_nat(T.geo.off(g)) == Nat.add(1n+base,_) : Nat}
  %N.add_succ(base,k) : {U32.to_nat(T.geo.off(g)) == _ : Nat}
  %at : {U32.to_nat(T.geo.off(g)) == Nat.add(base,_) : Nat}
  center

def odd_miss(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+r: U32,+base: Nat,+xs: C.Words(),+cap: Nat,+k: Nat,
  +geom: Meet.Space<g,left,right,a,b,cap>,+at: {U32.to_nat(r) == 1n+k : Nat},budget: {I.optimal(a,b) == 1n+Nat.add(k,k) : Nat},
  +center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},slots: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),
  prior: Prior(left,right,seed,g,r,base,xs),miss: Scan.Misses((d => i => Hit.point(left,right,seed,False{},g,r,xs,d,i)),0n,U32.to_nat(r))) -> Empty:
  +p = U32.to_nat(r)
  +q = U32.to_nat(U32.sub(r,1))
  +o = U32.to_nat(T.geo.off(g))
  +prev = Opt.prev(r,k,at)
  +pos = Opt.positive(r,k,at)
  +there = odd_center(g,r,base,k,center,at,prev)
  +le : N.le(q,p) = Slot.before(r,Slot.nonzero(Nat.is_le(1n,p),r,{==},pos))
  +fit1 = fit(g,base,p,center)
  +fit2 = N.le_trans(q,p,o,le,fit1)
  +room : N.lt(Nat.add(Nat.add(1n+base,q),q),cap) = (
    %there : N.lt(Nat.add(_,q),cap);
    N.lt_of_le_of_lt(Nat.add(o,q),Nat.add(o,p),cap,N.add_le_add_left(q,p,o,le),(%Equal.sym(Nat,o,Nat.add(base,p),center) : N.lt(Nat.add(_,p),cap); edge(base,p,cap,slots))))
  Hit.no_forward(left,right,a,b,seed,g,r,xs,1n+base,cap,geom,there,room,pos,fit1,fit2,
    (%Equal.sym(Nat,q,k,prev) : Hit.Entries(left,right,seed,True{},g,xs,1n+base,_); %at : SeedReady(left,right,seed,g,base,xs,_); prior),miss,
    (%Equal.sym(Nat,p,1n+k,at) : Candidate.Candidate<a,b,_,q>; %Equal.sym(Nat,q,k,prev) : Candidate.Candidate<a,b,1n+k,_>; Hit.witness(a,b,1n+k,k,budget)))

def point_of(s: R.State) -> Maybe<&2,T.Pt>:
  R.State{_,_,p} = s
  p

def not_miss(+mid: R.State,+f: C.Words(),+b: C.Words(),+ff: C.Words(),+bb: C.Words(),+p: T.Pt,
  miss: {mid == R.State{f,b,None{}} : R.State},hit: {mid == R.State{ff,bb,Some{p}} : R.State}) -> Empty:
  +x = point_of(mid)
  Read.impossible(p,Equal.trans(Maybe<&2,T.Pt>,None{},x,Some{p},
    Equal.cong(R.State,Maybe<&2,T.Pt>,point_of,R.State{f,b,None{}},mid,Equal.sym(R.State,mid,R.State{f,b,None{}},miss)),
    Equal.cong(R.State,Maybe<&2,T.Pt>,point_of,mid,R.State{ff,bb,Some{p}},hit)))

def ScanAt(+left: Ch.Chars(),+right: Ch.Chars(),+seed: Char,+g: T.Geo,+r: U32,+base: Nat,+b: C.Words(),+mid: R.State) -> Data:
  Search.Step(~W.Reads,~Char,~Char.is_eq,~W.old_at,~W.new_at,W.Reads{left,right,seed},g,r,base,b,mid)

def reject_even_scan(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+k: Nat,+r: U32,+base: Nat,+old_b: C.Words(),+mid: R.State,+ff: C.Words(),+bb: C.Words(),+cap: Nat,
  geom: Meet.Space<g,left,right,a,b,cap>,+at: {U32.to_nat(r) == k : Nat},budget: {I.optimal(a,b) == Nat.add(k,k) : Nat},
  +center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},slots: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),
  scan: ScanAt(left,right,seed,g,r,base,old_b,mid),miss: {mid == R.State{ff,bb,None{}} : R.State}) -> Empty:
  match scan:
    case F.BothDone{+f,_,_,front,_,_,no_b}:
      +p = U32.to_nat(r)
      Hit.no_reverse(left,right,a,b,seed,g,r,f,base,cap,geom,center,edge(base,p,cap,slots),fit(g,base,p,center),front,no_b,
        (%Equal.sym(Nat,p,k,at) : Candidate.Candidate<a,b,_,_>; Hit.witness(a,b,k,k,budget)))
    case F.FrontHit{f,p,_,_,_,_,hit}: not_miss(mid,ff,bb,f,old_b,p,miss,hit)
    case F.BackHit{f,b0,p,_,_,_,_,hit,_,_}: not_miss(mid,ff,bb,f,b0,p,miss,hit)

def reject_odd_scan(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+k: Nat,+r: U32,+base: Nat,+old_b: C.Words(),+mid: R.State,+ff: C.Words(),+bb: C.Words(),+cap: Nat,
  geom: Meet.Space<g,left,right,a,b,cap>,at: {U32.to_nat(r) == 1n+k : Nat},budget: {I.optimal(a,b) == 1n+Nat.add(k,k) : Nat},
  center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},slots: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),
  prior: Prior(left,right,seed,g,r,base,old_b),scan: ScanAt(left,right,seed,g,r,base,old_b,mid),miss: {mid == R.State{ff,bb,None{}} : R.State}) -> Empty:
  match scan:
    case F.BothDone{_,_,_,_,_,no_f,_}: odd_miss(left,right,a,b,seed,g,r,base,old_b,cap,k,geom,at,budget,center,slots,prior,no_f)
    case F.FrontHit{f,p,_,_,_,_,hit}: not_miss(mid,ff,bb,f,old_b,p,miss,hit)
    case F.BackHit{f,b0,p,_,_,_,_,hit,_,_}: not_miss(mid,ff,bb,f,b0,p,miss,hit)

def reject_even(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+k: Nat,+slack: Nat,+cap: Nat,+r: U32,+tail: Nat,+old_f: C.Words(),+old_b: C.Words(),+mid: R.State,+ff: C.Words(),+bb: C.Words(),
  geom: Meet.Space<g,left,right,a,b,cap>,budget: {I.optimal(a,b) == Nat.add(k,k) : Nat},at: {U32.to_nat(r) == k : Nat},
  room: Radius.RoundLimits<g,r,tail,slack,cap>,check: Check(left,right,seed,g,r,1n+Nat.add(tail,slack),old_f,old_b,mid),
  miss: {mid == R.State{ff,bb,None{}} : R.State}) -> Empty:
  Radius.Bounds{center,slots,_,_,_} = room
  (_,second) = check
  (_,scan) = second
  reject_even_scan(left,right,a,b,seed,g,k,r,1n+Nat.add(tail,slack),old_b,mid,ff,bb,cap,geom,at,budget,center,slots,scan,miss)

def reject_odd(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+k: Nat,+slack: Nat,+cap: Nat,+r: U32,+tail: Nat,+old_f: C.Words(),+old_b: C.Words(),+mid: R.State,+ff: C.Words(),+bb: C.Words(),
  geom: Meet.Space<g,left,right,a,b,cap>,budget: {I.optimal(a,b) == 1n+Nat.add(k,k) : Nat},at: {U32.to_nat(r) == 1n+k : Nat},
  room: Radius.RoundLimits<g,r,tail,slack,cap>,check: Check(left,right,seed,g,r,1n+Nat.add(tail,slack),old_f,old_b,mid),
  miss: {mid == R.State{ff,bb,None{}} : R.State}) -> Empty:
  Radius.Bounds{center,slots,_,_,_} = room
  (_,second) = check
  (prior,scan) = second
  reject_odd_scan(left,right,a,b,seed,g,k,r,1n+Nat.add(tail,slack),old_b,mid,ff,bb,cap,geom,at,budget,center,slots,prior,scan,miss)
