import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-parser-context-proof.bend as State
import ./json-key-transition-proof.bend as Input
import ./json-recursive-driver-proof.bend as Driver
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-budget-proof.bend as Budget
import ./json-valid.bend as Domain
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def length(+s: String,+b: String,+r: Nat,form: {s == b : String},sz: {String.length(s) == r : Nat}) -> {String.length(b) == r : Nat}:
  Equal.trans(Nat,String.length(b),String.length(s),r,Equal.cong(String,Nat,String.length,b,s,Equal.sym(String,s,b,form)),sz)

def text_room(+pr: State.Phase,+a: Nat,+b: Nat,+f: Nat,eq: {a == b : Nat},room: N.le(State.reserve(pr,b),f)) -> N.le(State.reserve(pr,a),f):
  %Equal.sym(Nat,a,b,eq) : N.le(State.reserve(pr,_),f)
  room

def packed_room(+a: String,+b: String,+f: Nat,eq: {a == b : String},room: N.le(Budget.budget(Scan.len(Wire.bytes(a))),f)) -> N.le(Budget.budget(Scan.len(Wire.bytes(b))),f):
  %eq : N.le(Budget.budget(Scan.len(Wire.bytes(_))),f)
  room


def same_text(+a: String,+b: String,+o: U32,+sf: Nat,+p: State.Phase,+frames: State.Frames,eq: {a == b : String}) ->
    {State.string_result(p,sf,P.Cur{a,o,String.length(a)},State.string_stack(frames)) ==
      State.string_result(p,sf,P.Cur{b,o,String.length(b)},State.string_stack(frames)) : Maybe<&2,J.Val>}:
  %eq : {State.string_result(p,sf,P.Cur{a,o,String.length(a)},State.string_stack(frames)) ==
    State.string_result(p,sf,P.Cur{_,o,String.length(_)},State.string_stack(frames)) : Maybe<&2,J.Val>}
  {==}

def lift(+s: String,+b: String,+r: Nat,+p: State.Phase,+frames: State.Frames,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,
    +g: Nat,+sf: Nat,+pf: Nat,+form: {s == b : String},+sz: {String.length(s) == r : Nat},
    +in: Input.SourceAt<s,o,lim,t,n,i>,+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(State.reserve(p,r),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(s))),pf),+dep: N.le(State.level(frames),U32.to_nat(i)),
    +ready: Input.SourceAt<b,o,lim,t,n,i>,+sready: N.le(State.reserve(p,String.length(b)),sf),+pready: N.le(Budget.budget(Scan.len(Wire.bytes(b))),pf),
    transition: Replay.Step(String.length(b),State.State{b,o,i,t,n,lim,g,sf,pf,p,frames,{==},ready,cap,size,room,sready,pready,dep})) ->
    Replay.Step(r,State.State{s,o,i,t,n,lim,g,sf,pf,p,frames,sz,in,cap,size,room,sr,pr,dep}):
  +orig : State.State<r> = State.State{s,o,i,t,n,lim,g,sf,pf,p,frames,sz,in,cap,size,room,sr,pr,dep}
  +next : State.State<String.length(b)> = State.State{b,o,i,t,n,lim,g,sf,pf,p,frames,{==},ready,cap,size,room,sready,pready,dep}
  Driver.reframe(~Replay.Family,~State.packed,~State.text,String.length(b),r,next,orig,length(s,b,r,form,sz),{==},
    same_text(s,b,o,sf,p,frames,form),transition)

def apply(+s: String,+b: String,+r: Nat,+p: State.Phase,+frames: State.Frames,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,
    +g: Nat,+sf: Nat,+pf: Nat,+form: {s == b : String},+sz: {String.length(s) == r : Nat},
    +dom: Domain.Text(s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(s)),lim),+cur: Scan.Cur(Wire.bytes(s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(State.reserve(p,r),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(s))),pf),+dep: N.le(State.level(frames),U32.to_nat(i)),
    rule: @+data: Domain.Text(b,lim) -> @+bound: N.lt(Nat.add(U32.to_nat(o),String.length(b)),lim) -> @+scan: Scan.Cur(Wire.bytes(b),t,n,i) ->
      @+sready: N.le(State.reserve(p,String.length(b)),sf) -> @+pready: N.le(Budget.budget(Scan.len(Wire.bytes(b))),pf) ->
      Replay.Step(String.length(b),State.State{b,o,i,t,n,lim,g,sf,pf,p,frames,{==},Input.SourceAt{data,bound,scan},cap,size,room,sready,pready,dep})) ->
    Replay.Step(r,State.State{s,o,i,t,n,lim,g,sf,pf,p,frames,sz,Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,dep}):
  +next_dom : Domain.Text(b,lim) = (%form : Domain.Text(_,lim); dom)
  +next_fit : N.lt(Nat.add(U32.to_nat(o),String.length(b)),lim) = (%form : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit)
  +next_cur : Scan.Cur(Wire.bytes(b),t,n,i) = (%form : Scan.Cur(Wire.bytes(_),t,n,i); cur)
  +next_s = text_room(p,String.length(b),r,sf,length(s,b,r,form,sz),sr)
  +next_p = packed_room(s,b,pf,form,pr)
  lift(s,b,r,p,frames,o,i,t,n,lim,g,sf,pf,form,sz,Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,dep,
    Input.SourceAt{next_dom,next_fit,next_cur},next_s,next_p,rule(next_dom,next_fit,next_cur,next_s,next_p))
