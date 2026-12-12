import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-diagonal-proof.bend as D
import ./myers-frontier-sweep-proof.bend as Scan
import ./myers-round-replay-proof.bend as Round
import ./myers-row-seed-proof.bend as Seed
import ./myers-sweep-replay-proof.bend as Sweep
import ./myers-sweep-row-proof.bend as Row
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Current(-value: Bool -> Nat -> U32,+rev: Bool,+xs: C.Words(),+base: Nat,+r: Nat) -> Data:
  Row.Entries(xs,base,1n+r,value(rev))

type RoundScan<-check: Bool -> C.Words() -> Nat -> Nat -> Maybe<&2,T.Pt>,-value: Bool -> Nat -> U32,-base: Nat,-r: Nat,-out: Round.State,-old_rev: C.Words()> is Data:
  BothDone{f: C.Words(),b: C.Words(),exact: {out == Round.State{f,b,None{}} : Round.State},front: Current(value,False{},f,base,r),back: Current(value,True{},b,base,r),
    no_fwd: Scan.Misses(check(False{},old_rev),0n,r),no_rev: Scan.Misses(check(True{},f),0n,r)}
  FrontHit{f: C.Words(),p: T.Pt,d: Nat,i: Nat,radius: {Nat.add(d,i) == r : Nat},hit: {check(False{},old_rev,d,i) == Some{p} : Maybe<&2,T.Pt>},
    exact: {out == Round.State{f,old_rev,Some{p}} : Round.State}}
  BackHit{f: C.Words(),b: C.Words(),p: T.Pt,d: Nat,i: Nat,radius: {Nat.add(d,i) == r : Nat},hit: {check(True{},f,d,i) == Some{p} : Maybe<&2,T.Pt>},
    exact: {out == Round.State{f,b,Some{p}} : Round.State},front: Current(value,False{},f,base,r),no_fwd: Scan.Misses(check(False{},old_rev),0n,r)}

def finish_back(-check: Bool -> C.Words() -> Nat -> Nat -> Maybe<&2,T.Pt>,-value: Bool -> Nat -> U32,+base: Nat,+r: Nat,+original: C.Words(),+f: C.Words(),+out: Sweep.Row,
  front: Current(value,False{},f,base,r),nf: Scan.Misses(check(False{},original),0n,r),
  back: Scan.Scan<check(True{},f),value(True{}),base,r,0n,r,out>) -> RoundScan<check,value,base,r,Round.direction_words(out,f),original>:
  match back:
    case Scan.RowDone{+b,e,cells,nr}:
      BothDone{f,b,Equal.cong(Sweep.Row,Round.State,v => Round.direction_words(v,f),out,Sweep.Row{b,None{}},e),front,cells,nf,nr}
    case Scan.RowHit{+b,+p,d,i,rs,h,e}:
      BackHit{f,b,p,d,i,rs,h,Equal.cong(Sweep.Row,Round.State,v => Round.direction_words(v,f),out,Sweep.Row{b,Some{p}},e),front,nf}

def eval(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+r: U32,+rev: Bool,+d: Nat) -> U32:
  Seed.value(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),U32.to_nat(r),d)

def finish_front(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+r: U32,+base: Nat,+rev: C.Words(),+front: Sweep.Row,+cap: Nat,
  center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},pow: {cap == L.pow2(32n) : Nat},
  edge: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),fit: N.lt(Nat.add(U32.to_nat(r),U32.to_nat(T.geo.n(g))),cap),
  prior: Seed.Ready(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,True{},g},U32.to_nat(T.geo.n(g)),g,rev,base,U32.to_nat(r)),
  proof: Scan.Scan<(d => i => Scan.point(~E,~A,~eq,~ax,~bx,lookup_state,False{},g,r,rev,d,i)),(d => eval(~E,~A,~eq,~ax,~bx,lookup_state,g,r,False{},d)),base,U32.to_nat(r),0n,U32.to_nat(r),front>) ->
  RoundScan<(dir => ys => d => i => Scan.point(~E,~A,~eq,~ax,~bx,lookup_state,dir,g,r,ys,d,i)),(dir => d => eval(~E,~A,~eq,~ax,~bx,lookup_state,g,r,dir,d)),base,U32.to_nat(r),Round.back(~E,~A,~eq,~ax,~bx,lookup_state,g,r,front,rev),rev>:
  match proof:
    case Scan.RowDone{+f,e,cells,no}:
      -at : Bool -> C.Words() -> Nat -> Nat -> Maybe<&2,T.Pt> = dir => ys => d => i => Scan.point(~E,~A,~eq,~ax,~bx,lookup_state,dir,g,r,ys,d,i)
      -v : Bool -> Nat -> U32 = dir => d => eval(~E,~A,~eq,~ax,~bx,lookup_state,g,r,dir,d)
      +n = U32.to_nat(r)
      %Equal.sym(Sweep.Row,front,Sweep.Row{f,None{}},e) : RoundScan<at,v,base,n,Round.back(~E,~A,~eq,~ax,~bx,lookup_state,g,r,_,rev),rev>
      finish_back(at,v,base,n,rev,f,Sweep.sweep(~E,~A,~eq,~ax,~bx,lookup_state,Round.width(r),Sweep.Row{rev,None{}},True{},g,r,Round.first(r),f),cells,no,
        Scan.full(~E,~A,~eq,~ax,~bx,lookup_state,True{},g,r,f,base,rev,cap,center,pow,edge,fit,prior))
    case Scan.RowHit{+f,+p,d,i,rs,h,e}:
      FrontHit{f,p,d,i,rs,h,Equal.cong(Sweep.Row,Round.State,v => Round.back(~E,~A,~eq,~ax,~bx,lookup_state,g,r,v,rev),front,Sweep.Row{f,Some{p}},e)}

def exact(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+r: U32,+base: Nat,+f: C.Words(),+b: C.Words(),+cap: Nat,
  +center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},+pow: {cap == L.pow2(32n) : Nat},
  +edge: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),+fit: N.lt(Nat.add(U32.to_nat(r),U32.to_nat(T.geo.n(g))),cap),
  front: Seed.Ready(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,False{},g},U32.to_nat(T.geo.n(g)),g,f,base,U32.to_nat(r)),
  back: Seed.Ready(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,True{},g},U32.to_nat(T.geo.n(g)),g,b,base,U32.to_nat(r))) ->
  RoundScan<(dir => ys => d => i => Scan.point(~E,~A,~eq,~ax,~bx,lookup_state,dir,g,r,ys,d,i)),(dir => d => eval(~E,~A,~eq,~ax,~bx,lookup_state,g,r,dir,d)),base,U32.to_nat(r),Round.round(~E,~A,~eq,~ax,~bx,lookup_state,g,r,f,b),b>:
  finish_front(~E,~A,~eq,~ax,~bx,lookup_state,g,r,base,b,Sweep.sweep(~E,~A,~eq,~ax,~bx,lookup_state,Round.width(r),Sweep.Row{f,None{}},False{},g,r,Round.first(r),b),cap,center,pow,edge,fit,back,
    Scan.full(~E,~A,~eq,~ax,~bx,lookup_state,False{},g,r,b,base,f,cap,center,pow,edge,fit,front))
