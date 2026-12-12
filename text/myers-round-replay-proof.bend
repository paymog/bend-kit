import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-snake-proof.bend as S
import ./myers-sweep-replay-proof.bend as R
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type State is Data:
  State{front: C.Words(),back: C.Words(),hit: Maybe<&2,T.Pt>}

def view(~A: Data,a: Array<A>,b: Array<A>,+depth: Nat,s: State) -> T.Ctx<A> & Maybe<&2,T.Pt>:
  State{f,r,p} = s
  (T.Ctx{a,b,C.array(depth,f),C.array(depth,r)},p)

def direction_words(s: R.Row,+forward: C.Words()) -> State:
  R.Row{back,p} = s
  State{forward,back,p}

def width(+d: U32) -> Nat: U32.to_nat(U32.add(d,1))
def first(+d: U32) -> U32: U32.sub(0,d)

def back(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+d: U32,fwd: R.Row,+reverse: C.Words()) -> State:
  match fwd:
    case R.Row{+f,None{}}: direction_words(R.sweep(~E,~A,~eq,~ax,~bx,lookup_state,width(d),R.Row{reverse,None{}},True{},g,d,first(d),f),f)
    case R.Row{f,Some{p}}: State{f,reverse,Some{p}}

def round(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,+g: T.Geo,+d: U32,+fwd: C.Words(),+rev: C.Words()) -> State:
  back(~E,~A,~eq,~ax,~bx,lookup_state,g,d,R.sweep(~E,~A,~eq,~ax,~bx,lookup_state,width(d),R.Row{fwd,None{}},False{},g,d,first(d),rev),rev)

def round_view(~A: Data,-a: Array<A>,-b: Array<A>,+depth: Nat,s: R.Row,+forward: C.Words()) ->
  {R.materialize(~A,a,b,True{},depth,forward,s) == view(~A,a,b,depth,direction_words(s,forward)) : T.Ctx<A> & Maybe<&2,T.Pt>}:
  R.Row{_,_} = s
  {==}

def replay_back(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,+g: T.Geo,
  +look: S.Lookup(E,A,a,b,ax,bx,lookup_state,True{},g),+depth: Nat,+cap: Nat,+d: U32,+fwd: R.Row,+rev: C.Words(),wd: N.lt(depth,32n),
  pow: {cap == L.pow2(depth) : Nat},rooms: R.Cells(True{},g,d,first(d),cap,width(d))) ->
  {T.round.back(~A,~eq,R.materialize(~A,a,b,False{},depth,rev,fwd),g,d) == view(~A,a,b,depth,back(~E,~A,~eq,~ax,~bx,lookup_state,g,d,fwd,rev)) : T.Ctx<A> & Maybe<&2,T.Pt>}:
  match fwd:
    case R.Row{+f,None{}}:
      +base : R.Row = R.Row{rev,None{}}
      +out = R.sweep(~E,~A,~eq,~ax,~bx,lookup_state,width(d),base,True{},g,d,first(d),f)
      -mid = R.materialize(~A,a,b,True{},depth,f,out)
      Equal.trans(T.Ctx<A> & Maybe<&2,T.Pt>,T.sweep(~A,~eq,width(d),R.materialize(~A,a,b,True{},depth,f,base),True{},g,d,first(d)),mid,
        view(~A,a,b,depth,direction_words(out,f)),R.replay(~E,~A,~eq,~ax,~bx,lookup_state,a,b,True{},g,look,width(d),base,depth,cap,d,first(d),f,wd,pow,rooms),
        round_view(~A,a,b,depth,out,f))
    case R.Row{_,Some{_}}: {==}

def replay(~E: Data,~A: Data,~eq: A -> A -> Bool,~ax: E -> U32 -> A,~bx: E -> U32 -> A,+lookup_state: E,-a: Array<A>,-b: Array<A>,+g: T.Geo,
  +front_look: S.Lookup(E,A,a,b,ax,bx,lookup_state,False{},g),+back_look: S.Lookup(E,A,a,b,ax,bx,lookup_state,True{},g),+depth: Nat,+cap: Nat,+d: U32,+fwd: C.Words(),+rev: C.Words(),
  +wd: N.lt(depth,32n),+pow: {cap == L.pow2(depth) : Nat},fc: R.Cells(False{},g,d,first(d),cap,width(d)),bc: R.Cells(True{},g,d,first(d),cap,width(d))) ->
  {T.round(~A,~eq,T.Ctx{a,b,C.array(depth,fwd),C.array(depth,rev)},g,d) == view(~A,a,b,depth,round(~E,~A,~eq,~ax,~bx,lookup_state,g,d,fwd,rev)) : T.Ctx<A> & Maybe<&2,T.Pt>}:
  +base : R.Row = R.Row{fwd,None{}}
  +out = R.sweep(~E,~A,~eq,~ax,~bx,lookup_state,width(d),base,False{},g,d,first(d),rev)
  -actual = T.sweep(~A,~eq,width(d),R.materialize(~A,a,b,False{},depth,rev,base),False{},g,d,first(d))
  -modeled = R.materialize(~A,a,b,False{},depth,rev,out)
  %Equal.sym(T.Ctx<A> & Maybe<&2,T.Pt>,actual,modeled,
    R.replay(~E,~A,~eq,~ax,~bx,lookup_state,a,b,False{},g,front_look,width(d),base,depth,cap,d,first(d),rev,wd,pow,fc)) :
    {T.round.back(~A,~eq,_,g,d) == view(~A,a,b,depth,back(~E,~A,~eq,~ax,~bx,lookup_state,g,d,out,rev)) : T.Ctx<A> & Maybe<&2,T.Pt>}
  replay_back(~E,~A,~eq,~ax,~bx,lookup_state,a,b,g,back_look,depth,cap,d,out,rev,wd,pow,bc)
