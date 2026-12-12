import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-driver-proof.bend as Driver
import ./json-recursive-budget-proof.bend as Budget
import ./json-key-transition-proof.bend as Input
import ./json-key-agreement-proof.bend as Good
import ./json-key-payload-proof.bend as Payload
import ./json-reference.bend as Project
import ./json-key-reject-agreement-proof.bend as Bad
import ./json-quote-string-failure-proof.bend as Fail
import ./json-replay-progress-proof.bend as Ledger
import ./json-replay-prefix-proof.bend as Prefix
import ./json-replay-trace-cost-proof.bend as Cost
import ./json-replay-reject-fuel-proof.bend as Reject
import ./json-container-projection-proof.bend as Projection
import ./json-replay-values-proof.bend as V
import ./json-number-string-proof.bend as Number
import ./json-string-progress-proof.bend as Progress
import ./json-whitespace-proof.bend as Space
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def begin(+s: String,+o: U32) -> P.Cur:
  P.Cur{s,o,String.length(s)}

def run(+pf: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+fields: List<&2,V.Field>,+up: State.Frames) -> Maybe<&1,Ref.Val>:
  Space.run(pf,g,t,n,Ref.BKey{i,Ref.OObj{State.reverse_fields(fields)} <> State.packed_stack(up)},U32.add(State.depth(up),1))

type Outcome<-s: String,-o: U32,-pf: Nat,-sf: Nat,-g: Nat,-t: Tree.Tree<U32>,-n: U32,-i: U32,
    -fields: List<&2,V.Field>,-map: Map<&2,J.Val>,-up: State.Frames> is Type:
  Failed{text: Fail.Failure<String,J.key(begin(s,o))>,packed: {run(pf,g,t,n,i,fields,up) == None{} : Maybe<&1,Ref.Val>}}
  Member{tail: String,next_o: U32,name: String,next: State.State<String.length(tail)>,
    smaller: N.le(String.length(tail),String.length(s)),moves: N.le(U32.to_nat(o),U32.to_nat(next_o)),
    read: {J.key(begin(s,o)) == P.Ok{name,begin(tail,next_o)} : P.Res<String>},
    packed: {run(pf,g,t,n,i,fields,up) == State.packed(String.length(tail),next) : Maybe<&1,Ref.Val>},
    text: {Driver.value(sf,begin(tail,next_o),J.FObj{map,name} <> State.string_stack(up)) == State.text(String.length(tail),next) : Maybe<&2,J.Val>}}

def suffix_le(+prefix: String,+s: String,+tail: String,form: {s == prefix ++ tail : String}) -> N.le(String.length(tail),String.length(s)):
  +x = String.length(prefix)
  +y = String.length(tail)
  +eq = Equal.trans(Nat,String.length(s),String.length(prefix ++ tail),Nat.add(x,y),
    Equal.cong(String,Nat,String.length,s,prefix ++ tail,form),Number.length_append(prefix,tail))
  %Equal.sym(Nat,String.length(s),Nat.add(x,y),eq) : N.le(y,_)
  N.le_add_left(y,x)

def good_at(+s: String,+o: U32,+pf: Nat,+sf: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+lim: Nat,
    +fields: List<&2,V.Field>,+map: Map<&2,J.Val>,+up: State.Frames,
    +items: {Projection.reversed(State.reverse_fields(fields),Map.new(&2,J.Val)) == map : Map<&2,J.Val>},
    +cap: N.le(lim,L.pow2(32n)),size: N.lt(Nat.add(U32.to_nat(n),3n),lim),room: N.le(U32.to_nat(n),g),
    sr: N.le(1n+String.length(s),sf),depth: N.le(1n+State.level(up),U32.to_nat(i)),
    +h: String,+tail: String,+j: U32,+key: V.Name,+name: String,+cost: Nat,+form: {s == h ++ tail : String},
    +dom: Domain.Text(h ++ tail,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(h ++ tail)),lim),
    cur: Scan.Cur(Wire.bytes(h ++ tail),t,n,i),+post: Scan.Cur(Wire.bytes(tail),t,n,j),
    decoded: {Payload.text(Project.value(Ref.Str{V.name(key)})) == name : String},
    read: {J.key(begin(s,o)) == P.Ok{name,begin(tail,P.off(Progress.consume(h,tail,o)))} : P.Res<String>},
    bill: {pf == Nat.add(cost,Nat.sub(pf,cost)) : Nat} & N.le(Budget.budget(Scan.len(Wire.bytes(tail))),Nat.sub(pf,cost)),
    replay: {run(Nat.add(cost,Nat.sub(pf,cost)),g,t,n,i,fields,up) ==
      Space.run(Nat.sub(pf,cost),g,t,n,Ref.BValue{j,Ref.OKey{State.reverse_fields(fields),V.name(key)} <> State.packed_stack(up)},U32.add(State.depth(up),1)) : Maybe<&1,Ref.Val>}) ->
    Outcome<s,o,pf,sf,g,t,n,i,fields,map,up>:
  (paid,p_left) = bill
  +a = String.length(tail)
  +r = String.length(s)
  +limit = suffix_le(h,s,tail,form)
  +o1 = P.off(Progress.consume(h,tail,o))
  +end = Prefix.at_end(h,tail,o,lim,t,n,j,cap,dom,fit,post)
  +level = Prefix.depth(h,tail,t,n,i,j,1n+State.level(up),cur,post,depth)
  +s_left = N.le_trans(1n+a,1n+r,sf,N.succ_le_succ(a,r,limit),sr)
  +frames : State.Frames = State.ObjectFrame{fields,map,key,name,items,decoded,up}
  +dst : State.State<a> = State.State{tail,o1,j,t,n,lim,g,sf,Nat.sub(pf,cost),State.Value{},frames,{==},end,cap,size,room,s_left,p_left,level}
  Member{tail,o1,name,dst,limit,Prefix.moves(h,tail,o,lim,cap,fit),read,
    (%Equal.sym(Nat,pf,Nat.add(cost,Nat.sub(pf,cost)),paid) : {run(_,g,t,n,i,fields,up) == State.packed(a,dst) : Maybe<&1,Ref.Val>}; replay),{==}}

def accepted(+s: String,+o: U32,+pf: Nat,+sf: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+lim: Nat,
    +fields: List<&2,V.Field>,+map: Map<&2,J.Val>,+up: State.Frames,
    items: {Projection.reversed(State.reverse_fields(fields),Map.new(&2,J.Val)) == map : Map<&2,J.Val>},
    cap: N.le(lim,L.pow2(32n)),size: N.lt(Nat.add(U32.to_nat(n),3n),lim),room: N.le(U32.to_nat(n),g),
    sr: N.le(1n+String.length(s),sf),pr: N.le(Budget.budget(Scan.len(Wire.bytes(s))),pf),depth: N.le(1n+State.level(up),U32.to_nat(i)),
    +dom: Domain.Text(s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(s)),lim),cur: Scan.Cur(Wire.bytes(s),t,n,i),
    +tail: String,step: Good.Matched<s,o,pf,g,t,n,i,U32.add(State.depth(up),1),State.reverse_fields(fields),State.packed_stack(up),tail>) ->
    Outcome<s,o,pf,sf,g,t,n,i,fields,map,up>:
  Good.Matched{+h,+form,+cost,charge,+key,+j,+name,post,decoded,at,read,normalized,replay} = step
  +src = h ++ tail
  +rest : Domain.Text(src,lim) = (%form : Domain.Text(_,lim); dom)
  +bound : N.lt(Nat.add(U32.to_nat(o),String.length(src)),lim) = (%form : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit)
  +bytes : Scan.Cur(Wire.bytes(src),t,n,i) = (%form : Scan.Cur(Wire.bytes(_),t,n,i); cur)
  +box : N.le(Budget.budget(Scan.len(Wire.bytes(src))),pf) = (%form : N.le(Budget.budget(Scan.len(Wire.bytes(_))),pf); pr)
  good_at(s,o,pf,sf,g,t,n,i,lim,fields,map,up,items,cap,size,room,sr,depth,h,tail,j,key,name,cost,form,rest,bound,bytes,post,decoded,
    Good.move_key(s,o,name,at,begin(tail,P.off(Progress.consume(h,tail,o))),read,normalized),
    Ledger.packed(h,tail,cost,pf,box,Cost.boost(cost,Scan.len(Wire.bytes(h)),charge)),replay)

def rejected(+s: String,+o: U32,+pf: Nat,+sf: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+fields: List<&2,V.Field>,+map: Map<&2,J.Val>,+up: State.Frames,
    failure: Bad.Rejected<s,o,pf,g,t,n,i,U32.add(State.depth(up),1),Ref.OObj{State.reverse_fields(fields)} <> State.packed_stack(up)>) ->
    Outcome<s,o,pf,sf,g,t,n,i,fields,map,up>:
  Bad.Rejected{+ticks,fit,text,packed} = failure
  Failed{text,Reject.shorter(pf,ticks,g,t,n,Ref.BKey{i,Ref.OObj{State.reverse_fields(fields)} <> State.packed_stack(up)},U32.add(State.depth(up),1),fit,packed)}

def choose(+s: String,+o: U32,+pf: Nat,+sf: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+lim: Nat,
    +fields: List<&2,V.Field>,+map: Map<&2,J.Val>,+up: State.Frames,
    items: {Projection.reversed(State.reverse_fields(fields),Map.new(&2,J.Val)) == map : Map<&2,J.Val>},
    cap: N.le(lim,L.pow2(32n)),size: N.lt(Nat.add(U32.to_nat(n),3n),lim),room: N.le(U32.to_nat(n),g),
    sr: N.le(1n+String.length(s),sf),pr: N.le(Budget.budget(Scan.len(Wire.bytes(s))),pf),depth: N.le(1n+State.level(up),U32.to_nat(i)),
    +dom: Domain.Text(s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(s)),lim),cur: Scan.Cur(Wire.bytes(s),t,n,i),
    step: Input.KeyStep<s,o,pf,g,t,n,i,U32.add(State.depth(up),1),State.reverse_fields(fields),State.packed_stack(up)>) ->
    Outcome<s,o,pf,sf,g,t,n,i,fields,map,up>:
  match step:
    case Input.Accepted{+tail,proof}: accepted(s,o,pf,sf,g,t,n,i,lim,fields,map,up,items,cap,size,room,sr,pr,depth,dom,fit,cur,tail,proof)
    case Input.Rejected{proof}: rejected(s,o,pf,sf,g,t,n,i,fields,map,up,proof)

def member(+s: String,+o: U32,+pf: Nat,+sf: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+lim: Nat,
    +fields: List<&2,V.Field>,+map: Map<&2,J.Val>,+up: State.Frames,
    items: {Projection.reversed(State.reverse_fields(fields),Map.new(&2,J.Val)) == map : Map<&2,J.Val>},
    +cap: N.le(lim,L.pow2(32n)),size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    sr: N.le(1n+String.length(s),sf),pr: N.le(Budget.budget(Scan.len(Wire.bytes(s))),pf),depth: N.le(1n+State.level(up),U32.to_nat(i)),
    +dom: Domain.Text(s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(s)),lim),+cur: Scan.Cur(Wire.bytes(s),t,n,i)) ->
    Outcome<s,o,pf,sf,g,t,n,i,fields,map,up>:
  choose(s,o,pf,sf,g,t,n,i,lim,fields,map,up,items,cap,size,room,sr,pr,depth,dom,fit,cur,
    Input.key(s,o,pf,g,t,n,i,U32.add(State.depth(up),1),State.reverse_fields(fields),State.packed_stack(up),lim,cap,room,Input.SourceAt{dom,fit,cur}))
