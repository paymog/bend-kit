import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-driver-proof.bend as Driver
import ./json-recursive-budget-proof.bend as Budget
import ./json-key-transition-proof.bend as Input
import ./json-replay-values-proof.bend as V
import ./json-replay-prefix-proof.bend as Prefix
import ./json-string-progress-proof.bend as Progress
import ./json-replay-progress-proof.bend as Ledger
import ./json-whitespace-proof.bend as Space
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def offset(+p: String,+s: String,+o: U32) -> U32:
  P.off(Progress.consume(p,s,o))

def src(+p: String,+s: String,+o: U32) -> P.Cur:
  P.Cur{p ++ s,o,String.length(p ++ s)}

def dest(+p: String,+s: String,+o: U32) -> P.Cur:
  P.Cur{s,offset(p,s,o),String.length(s)}

def raw(+p: String,+s: String,+o: U32,+i: U32,+j: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+left: Nat,+up: State.Frames,
    +dom: Domain.Text(p ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ s)),lim),+cur: Scan.Cur(Wire.bytes(p ++ s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(1n+String.length(p ++ s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(p ++ s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +rv: V.Value,+v: J.Val,+proj: {Project.value(V.emit(rv,True{})) == v : J.Val},+significant: N.le(1n,String.length(p)),
    +post: Scan.Cur(Wire.bytes(s),t,n,j),sbill: {sf == Nat.add(0n,Nat.sub(sf,0n)) : Nat} & N.le(2n+String.length(s),Nat.sub(sf,0n)),
    +enough: N.le(Budget.budget(Scan.len(Wire.bytes(s))),left),
    packed: {Space.run(pf,g,t,n,Ref.BValue{i,State.packed_stack(up)},State.depth(up)) ==
      Space.run(left,g,t,n,Ref.BAfter{V.emit(rv,True{}),j,State.packed_stack(up)},State.depth(up)) : Maybe<&1,Ref.Val>},
    text: {J.open(src(p,s,o)) == P.Ok{P.Leaf{v},dest(p,s,o)} : P.Res<P.Step<J.Val,J.Fr>>}) ->
    Replay.Step(String.length(p ++ s),State.State{p ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (_,sleft) = sbill
  +nonempty = N.lt_of_succ_le(0n,String.length(p),significant)
  +moves = Progress.advance(p,s,o,lim,cap,fit,nonempty)
  +next = Prefix.at_end(p,s,o,lim,t,n,j,cap,dom,fit,post)
  +dep = Prefix.depth(p,s,t,n,i,j,State.level(up),cur,post,depth)
  +fuel : N.le(2n+String.length(s),sf) = (%N.sub_zero(sf) : N.le(2n+String.length(s),_); sleft)
  +dst : State.State<String.length(s)> = State.State{s,offset(p,s,o),j,t,n,lim,g,sf,left,State.After{rv,v,proj},up,{==},next,cap,size,room,fuel,enough,dep}
  Driver.Continue{String.length(s),dst,Progress.shorter(p,s,nonempty),packed,
    Driver.value_leaf(sf,src(p,s,o),v,s,offset(p,s,o),String.length(s),State.string_stack(up),text,moves)}

def accept(+p: String,+s: String,+o: U32,+i: U32,+j: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+left: Nat,+up: State.Frames,
    +dom: Domain.Text(p ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ s)),lim),+cur: Scan.Cur(Wire.bytes(p ++ s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(1n+String.length(p ++ s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(p ++ s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +rv: V.Value,+v: J.Val,+proj: {Project.value(V.emit(rv,True{})) == v : J.Val},+significant: N.le(1n,String.length(p)),
    +post: Scan.Cur(Wire.bytes(s),t,n,j),+enough: N.le(Budget.budget(Scan.len(Wire.bytes(s))),left),
    packed: {Space.run(pf,g,t,n,Ref.BValue{i,State.packed_stack(up)},State.depth(up)) ==
      Space.run(left,g,t,n,Ref.BAfter{V.emit(rv,True{}),j,State.packed_stack(up)},State.depth(up)) : Maybe<&1,Ref.Val>},
    text: {J.open(src(p,s,o)) == P.Ok{P.Leaf{v},dest(p,s,o)} : P.Res<P.Step<J.Val,J.Fr>>}) ->
    Replay.Step(String.length(p ++ s),State.State{p ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  raw(p,s,o,i,j,t,n,lim,g,sf,pf,left,up,dom,fit,cur,cap,size,room,sr,pr,depth,rv,v,proj,significant,post,
    Ledger.text(p,s,1n,2n,0n,sf,sr,N.succ_le_succ(1n,String.length(p),significant)),enough,packed,text)
