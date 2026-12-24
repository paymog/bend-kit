import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-driver-proof.bend as Driver
import ./json-key-transition-proof.bend as Input
import ./json-recursive-budget-proof.bend as Budget
import ./json-replay-end-proof.bend as End
import ./json-value-lead-reject-agreement-proof.bend as Lead
import ./json-packed-value-dispatch-proof.bend as Dispatch
import ./json-quote-string-failure-proof.bend as Fail
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-ascii-dispatch-proof.bend as Ascii
import ./json-number-string-proof.bend as Digits
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-whitespace-proof.bend as Space
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fuel_one(+len: Nat,+f: Nat,room: N.le(1n+len,f)) -> {f == 1n+Nat.sub(f,1n) : Nat}:
  +bound = N.le_trans(1n,1n+len,f,N.succ_le_succ(0n,len,N.zero_le(len)),room)
  Equal.sym(Nat,1n+Nat.sub(f,1n),f,N.add_sub_of_le(1n,f,bound))

def text_failed(+s: String,+o: U32,+sf: Nat,+up: List<&2,J.Fr>,eq: {sf == 1n+Nat.sub(sf,1n) : Nat},
    fail: Fail.Failure<P.Step<J.Val,J.Fr>,J.open(P.Cur{s,o,String.length(s)})>) ->
    {Driver.value(sf,P.Cur{s,o,String.length(s)},up) == None{} : Maybe<&2,J.Val>}:
  Fail.Failed{at,msg,form} = fail
  %Equal.sym(Nat,sf,1n+Nat.sub(sf,1n),eq) : {Driver.value(_,P.Cur{s,o,String.length(s)},up) == None{} : Maybe<&2,J.Val>}
  Driver.value_fail(Nat.sub(sf,1n),P.Cur{s,o,String.length(s)},at,msg,up,form)

def from_failure(+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(s)),lim),+cur: Scan.Cur(Wire.bytes(s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(1n+String.length(s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    failure: Fail.Failure<P.Step<J.Val,J.Fr>,J.open(P.Cur{s,o,String.length(s)})> &
      {Space.run(3n+Nat.sub(pf,3n),g,t,n,Ref.BValue{i,State.packed_stack(up)},State.depth(up)) == None{} : Maybe<&1,Ref.Val>}) ->
    Replay.Step(String.length(s),State.State{s,o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (text,packed) = failure
  +d = State.depth(up)
  -st : Ref.Sb = Ref.BValue{i,State.packed_stack(up)}
  +paid = End.fuel_packed(Scan.len(Wire.bytes(s)),pf,pr)
  Driver.Rejected{(%Equal.sym(Nat,pf,3n+Nat.sub(pf,3n),paid) : {Space.run(_,g,t,n,st,d) == None{} : Maybe<&1,Ref.Val>}; packed),
    text_failed(s,o,sf,State.string_stack(up),fuel_one(String.length(s),sf,sr),text)}

def neither(+p: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(p ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ s)),lim),+cur: Scan.Cur(Wire.bytes(p ++ s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(1n+String.length(p ++ s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(p ++ s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),stop: Suffix.nonspace(s),bad: Dispatch.NonValue<Ascii.first(s)>,
    minus: {U32.is_eq(Ascii.first(s),45) == False{} : Bool},digit: Digits.no_digit(s)) ->
    Replay.Step(String.length(p ++ s),State.State{p ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  +valid = Suffix.valid_tail(p,s,Replay.domain_scalars(p ++ s,lim,dom))
  from_failure(p ++ s,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,
    Lead.both(p,s,o,String.length(p ++ s),2n+Nat.sub(pf,3n),g,t,n,i,State.depth(up),State.packed_stack(up),white,stop,valid,room,cur,bad,minus,digit))
