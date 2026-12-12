import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-diagonal-proof.bend as D
import ./myers-frontier-radius-proof.bend as Radius
import ./myers-frontier-round-proof.bend as F
import ./myers-frontier-sweep-proof.bend as Scan
import ./myers-middle-replay-proof.bend as M
import ./myers-round-replay-proof.bend as R
import ./myers-row-seed-proof.bend as Seed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def Step(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+r: U32,+base: Nat,+b: C.Words(),+mid: R.State) -> Data:
  F.RoundScan<(dir => ys => d => i => Scan.point(~E,~A,~eq,~ax,~bx,lookup_state,dir,g,r,ys,d,i)),(dir => d => F.eval(~E,~A,~eq,~ax,~bx,lookup_state,g,r,dir,d)),base,U32.to_nat(r),mid,b>

def Ready(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+r: U32,+rev: Bool,+base: Nat,+xs: C.Words()) -> Data:
  Seed.Ready(~D.Env<E>,~D.probe(~E,~A,~eq,~ax,~bx),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),g,xs,base,U32.to_nat(r))

type History<-step: U32 -> Nat -> C.Words() -> C.Words() -> R.State -> Data,-fuel: Nat,-slack: Nat,-r: U32,-f: C.Words(),-b: C.Words(),-out: R.State> is Data:
  Spent{end: {fuel == 0n : Nat},exact: {out == R.State{f,b,None{}} : R.State}}
  Landed{tail: Nat,width: {fuel == 1n+tail : Nat},mid: R.State,checked: step(r,1n+Nat.add(tail,slack),f,b,mid),
    front: C.Words(),back: C.Words(),p: T.Pt,hit: {mid == R.State{front,back,Some{p}} : R.State},exact: {out == R.State{front,back,Some{p}} : R.State}}
  Continued{tail: Nat,width: {fuel == 1n+tail : Nat},mid: R.State,checked: step(r,1n+Nat.add(tail,slack),f,b,mid),
    front: C.Words(),back: C.Words(),miss: {mid == R.State{front,back,None{}} : R.State},rest: History<step,tail,slack,U32.add(r,1),front,back,out>}

def Evidence(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+r: U32,+base: Nat,+f: C.Words(),+b: C.Words(),+mid: R.State) -> Data:
  +Sigma<Ready(~E,~A,~eq,~ax,~bx,lookup_state,g,r,False{},base,f),_ => +Sigma<Ready(~E,~A,~eq,~ax,~bx,lookup_state,g,r,True{},base,b),_ => Step(~E,~A,~eq,~ax,~bx,lookup_state,g,r,base,b,mid)>>

def stops(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+r: U32,fuel: Nat,+f: C.Words(),+b: C.Words(),+p: T.Pt) ->
  {M.middle(~E,~A,~eq,~ax,~bx,lookup_state,fuel,R.State{f,b,Some{p}},g,r) == R.State{f,b,Some{p}} : R.State}:
  match fuel:
    case 0n: {==}
    case 1n+_: {==}

def stopped_out(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+r: U32,+fuel: Nat,+f: C.Words(),+b: C.Words(),+p: T.Pt,+mid: R.State,
  e: {mid == R.State{f,b,Some{p}} : R.State}) ->
  {M.middle(~E,~A,~eq,~ax,~bx,lookup_state,fuel,mid,g,r) == R.State{f,b,Some{p}} : R.State}:
  %Equal.sym(R.State,mid,R.State{f,b,Some{p}},e) : {M.middle(~E,~A,~eq,~ax,~bx,lookup_state,fuel,_,g,r) == R.State{f,b,Some{p}} : R.State}
  stops(~E,~A,~eq,~ax,~bx,lookup_state,g,r,fuel,f,b,p)

def record(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+r: U32,+tail: Nat,+slack: Nat,+old_f: C.Words(),+b: C.Words(),+mid: R.State,
  +e: {U32.to_nat(U32.add(r,1)) == 1n+U32.to_nat(r) : Nat},
  next: @+f: C.Words() -> @+b0: C.Words() -> Ready(~E,~A,~eq,~ax,~bx,lookup_state,g,U32.add(r,1),False{},Nat.add(tail,slack),f) -> Ready(~E,~A,~eq,~ax,~bx,lookup_state,g,U32.add(r,1),True{},Nat.add(tail,slack),b0) ->
    History<(rad => base => f0 => b1 => s => Evidence(~E,~A,~eq,~ax,~bx,lookup_state,g,rad,base,f0,b1,s)),tail,slack,U32.add(r,1),f,b0,M.middle(~E,~A,~eq,~ax,~bx,lookup_state,tail,R.State{f,b0,None{}},g,U32.add(r,1))>,
  checked: Evidence(~E,~A,~eq,~ax,~bx,lookup_state,g,r,1n+Nat.add(tail,slack),old_f,b,mid),
  state: Step(~E,~A,~eq,~ax,~bx,lookup_state,g,r,1n+Nat.add(tail,slack),b,mid)) ->
  History<(rad => base => f => b0 => s => Evidence(~E,~A,~eq,~ax,~bx,lookup_state,g,rad,base,f,b0,s)),1n+tail,slack,r,old_f,b,M.middle(~E,~A,~eq,~ax,~bx,lookup_state,tail,mid,g,U32.add(r,1))>:
  match state:
    case F.BothDone{+f,+b1,+exact,front,back,_,_}:
      +base = Nat.add(tail,slack)
      Continued{tail,{==},mid,checked,f,b1,exact,
        (%Equal.sym(R.State,mid,R.State{f,b1,None{}},exact) : History<(rad => base0 => f0 => b0 => s => Evidence(~E,~A,~eq,~ax,~bx,lookup_state,g,rad,base0,f0,b0,s)),tail,slack,U32.add(r,1),f,b1,M.middle(~E,~A,~eq,~ax,~bx,lookup_state,tail,_,g,U32.add(r,1))>;
         next(f,b1,Radius.next_ready(~E,~A,~eq,~ax,~bx,lookup_state,g,r,False{},base,f,e,front),Radius.next_ready(~E,~A,~eq,~ax,~bx,lookup_state,g,r,True{},base,b1,e,back)))}
    case F.FrontHit{+f,+p,_,_,_,_,+exact}:
      Landed{tail,{==},mid,checked,f,b,p,exact,stopped_out(~E,~A,~eq,~ax,~bx,lookup_state,g,U32.add(r,1),tail,f,b,p,mid,exact)}
    case F.BackHit{+f,+b1,+p,_,_,_,_,+exact,_,_}:
      Landed{tail,{==},mid,checked,f,b1,p,exact,stopped_out(~E,~A,~eq,~ax,~bx,lookup_state,g,U32.add(r,1),tail,f,b1,p,mid,exact)}

def extend(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+tail: Nat,+slack: Nat,+r: U32,+f: C.Words(),+b: C.Words(),+cap: Nat,
  +pow: {cap == L.pow2(32n) : Nat},bounds: Radius.RoundLimits<g,r,tail,slack,cap>,
  +front: Ready(~E,~A,~eq,~ax,~bx,lookup_state,g,r,False{},1n+Nat.add(tail,slack),f),+back: Ready(~E,~A,~eq,~ax,~bx,lookup_state,g,r,True{},1n+Nat.add(tail,slack),b),
  next: Radius.Limits<g,U32.add(r,1),tail,slack,cap> -> @+f0: C.Words() -> @+b0: C.Words() ->
    Ready(~E,~A,~eq,~ax,~bx,lookup_state,g,U32.add(r,1),False{},Nat.add(tail,slack),f0) -> Ready(~E,~A,~eq,~ax,~bx,lookup_state,g,U32.add(r,1),True{},Nat.add(tail,slack),b0) ->
    History<(rad => base => x => y => s => Evidence(~E,~A,~eq,~ax,~bx,lookup_state,g,rad,base,x,y,s)),tail,slack,U32.add(r,1),f0,b0,M.middle(~E,~A,~eq,~ax,~bx,lookup_state,tail,R.State{f0,b0,None{}},g,U32.add(r,1))>) ->
  History<(rad => base => f0 => b0 => s => Evidence(~E,~A,~eq,~ax,~bx,lookup_state,g,rad,base,f0,b0,s)),1n+tail,slack,r,f,b,M.middle(~E,~A,~eq,~ax,~bx,lookup_state,1n+tail,R.State{f,b,None{}},g,r)>:
  Radius.Bounds{center,slots,packed,size,rest} = bounds
  +base = Nat.add(tail,slack)
  +mid = R.round(~E,~A,~eq,~ax,~bx,lookup_state,g,r,f,b)
  +checked = F.exact(~E,~A,~eq,~ax,~bx,lookup_state,g,r,1n+base,f,b,cap,center,pow,slots,packed,front,back)
  record(~E,~A,~eq,~ax,~bx,lookup_state,g,r,tail,slack,f,b,mid,size,next(rest),(front,(back,checked)),checked)

def trace(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,fuel: Nat,+slack: Nat,+r: U32,+f: C.Words(),+b: C.Words(),+cap: Nat,
  +pow: {cap == L.pow2(32n) : Nat},limits: Radius.Limits<g,r,fuel,slack,cap>,
  +front: Ready(~E,~A,~eq,~ax,~bx,lookup_state,g,r,False{},Nat.add(fuel,slack),f),+back: Ready(~E,~A,~eq,~ax,~bx,lookup_state,g,r,True{},Nat.add(fuel,slack),b)) ->
  History<(rad => base => f0 => b0 => s => Evidence(~E,~A,~eq,~ax,~bx,lookup_state,g,rad,base,f0,b0,s)),fuel,slack,r,f,b,M.middle(~E,~A,~eq,~ax,~bx,lookup_state,fuel,R.State{f,b,None{}},g,r)>:
  match fuel:
    case 0n: Spent{{==},{==}}
    case 1n+ +tail:
      extend(~E,~A,~eq,~ax,~bx,lookup_state,g,tail,slack,r,f,b,cap,pow,Radius.step(g,r,tail,slack,cap,pow,limits),front,back,
        rest => f0 => b0 => fr => bk => trace(~E,~A,~eq,~ax,~bx,lookup_state,g,tail,slack,U32.add(r,1),f0,b0,cap,pow,rest,fr,bk))
