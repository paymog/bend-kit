import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-recursive-driver-proof.bend as Driver
import ./json-replay-array-open-proof.bend as ArrayOpen
import ./json-replay-object-open-proof.bend as ObjectOpen
import ./json-replay-value-reject-proof.bend as Rejected
import ./json-replay-delimiter-proof.bend as Mark
import ./json-context-cursor-proof.bend as Cursor
import ./json-string-object-context-proof.bend as Obj
import ./json-string-key-reject-proof.bend as Key
import ./json-quote-string-failure-proof.bend as Fail
import ./json-value-lead-reject-agreement-proof.bend as Lead
import ./json-packed-value-dispatch-proof.bend as Dispatch
import ./json-container-punctuation-proof.bend as Punct
import ./json-whitespace-proof.bend as Space
import ./json-replay-wrong-closer-proof.bend as Wrong
import ./json-replay-container-pair-proof.bend as Pair
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-replay-array-proof.bend as ArrayStep
import ./json-replay-empty-container-proof.bend as Empty
import ./json-replay-depth-proof.bend as Depth
import ./json-replay-end-proof.bend as End
import ./json-recursive-budget-proof.bend as Budget
import ./json-key-transition-proof.bend as Input
import ./json-packed-container-space-proof.bend as White
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def array(+p: String,+q: String,+s: String,+o: U32,+sf: Nat,+up: List<&2,J.Fr>,
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),
    moves: {U32.is_lt(o,P.off(Cursor.str_end(p,91,Mark.source(q,125,s),o))) == True{} : Bool},
    bill: {sf == 1n+Nat.sub(sf,1n) : Nat} & N.le(1n+String.length(Mark.source(q,125,s)),Nat.sub(sf,1n))) ->
    {Driver.value(sf,P.Cur{Pair.source(p,q,91,125,s),o,String.length(Pair.source(p,q,91,125,s))},up) == None{} : Maybe<&2,J.Val>}:
  (+paid,left) = bill
  +r : String = SCon{Chr{125},s}
  +src = Pair.source(p,q,91,125,s)
  +mid = q ++ r
  +j = P.off(Cursor.str_end(p,91,mid,o))
  +d : P.Cur = P.Cur{mid,j,String.length(mid)}
  +f = Nat.sub(sf,1n)
  +stack : List<&2,J.Fr> = J.FArr{Nil{}} <> up
  +first = ArrayOpen.text_open(p,q,r,o,sf,up,white,post,{==},Punct.Wrong{125,s,{==},{==}},moves,paid)
  +second = Rejected.text_failed(mid,j,f,stack,Rejected.fuel_one(String.length(mid),f,left),
    Lead.string(r,q,j,String.length(mid),Space.chars_ok(q,post),{==},Dispatch.NonValue{{==},{==},{==},{==},{==},{==}},{==},{==}))
  Equal.trans(Maybe<&2,J.Val>,Driver.value(sf,P.Cur{src,o,String.length(src)},up),Driver.value(f,d,stack),None{},first,second)

def object(+p: String,+q: String,+s: String,+o: U32,+sf: Nat,+up: List<&2,J.Fr>,
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),room: N.le(1n+String.length(Pair.source(p,q,123,93,s)),sf)) ->
    {Driver.value(sf,P.Cur{Pair.source(p,q,123,93,s),o,String.length(Pair.source(p,q,123,93,s))},up) == None{} : Maybe<&2,J.Val>}:
  +r : String = SCon{Chr{93},s}
  +mid = q ++ r
  +src = Pair.source(p,q,123,93,s)
  +j = P.off(Cursor.str_end(p,123,mid,o))
  +empty = ObjectOpen.miss_close(p,q,r,o,post,{==},Punct.Wrong{93,s,{==},{==}})
  +key = ObjectOpen.bad_key(p,mid,o,Key.no_open(q,r,j,String.length(mid),Space.chars_ok(q,post),{==},Punct.Wrong{93,s,{==},{==}}))
  Rejected.text_failed(src,o,sf,up,Rejected.fuel_one(String.length(src),sf,room),Obj.rejected(p,mid,o,String.length(src),Space.chars_ok(p,white),empty,key))

def ascii_open(obj: Bool) -> {U32.is_lt(Wrong.opening(obj),128) == True{} : Bool}:
  match obj:
    case False{}: {==}
    case True{}: {==}

def ascii_close(obj: Bool) -> {U32.is_lt(Wrong.wrong(obj),128) == True{} : Bool}:
  match obj:
    case False{}: {==}
    case True{}: {==}

def reject_text(obj: Bool,+p: String,+q: String,+s: String,+o: U32,+sf: Nat,+up: List<&2,J.Fr>,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),s))),lim),
    +room: N.le(1n+String.length(Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),s)),sf)) ->
    {Driver.value(sf,P.Cur{Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),s),o,String.length(Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),s))},up) ==
      None{} : Maybe<&2,J.Val>}:
  match obj:
    case False{}:
      +r = Mark.source(q,125,s)
      array(p,q,s,o,sf,up,white,post,Mark.moves(p,91,r,o,lim,cap,fit),Mark.text_room(p,91,r,1n,1n,1n,sf,room,{==}))
    case True{}: object(p,q,s,o,sf,up,white,post,room)

def reject(+obj: Bool,+p: String,+q: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),s),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),s))),lim),
    +cur: Scan.Cur(Wire.bytes(Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),s)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),s)),sf),
    +pr: N.le(Budget.budget(Scan.len(Wire.bytes(Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),s)))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q))) ->
    Replay.Step(String.length(Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),s)),State.State{Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),s),o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  +a = Wrong.opening(obj)
  +b = Wrong.wrong(obj)
  +src = Pair.source(p,q,a,b,s)
  +r = Mark.source(q,b,s)
  +j = U32.add(White.after(Domain.codes(p),i),1)
  +o1 = P.off(Cursor.str_end(p,a,r,o))
  +after = Cursor.step(p,a,r,o,lim,t,n,i,cap,white,ascii_open(obj),Input.SourceAt{dom,fit,cur})
  +cur1 = ArrayStep.at_cursor(r,o1,lim,t,n,j,after)
  +next_depth = Mark.push_room(p,a,r,t,n,i,j,State.level(up),cur,cur1,depth)
  +guard = Depth.can_push(up,i,n,depth,N.le_trans(1n+State.level(up),U32.to_nat(j),U32.to_nat(n),next_depth,ArrayOpen.byte_le(r,t,n,j,cur1)))
  +d = State.depth(up)
  -stack = State.packed_stack(up)
  +fuel = End.fuel_packed(Scan.len(Wire.bytes(src)),pf,pr)
  Driver.Rejected{(%Equal.sym(Nat,pf,3n+Nat.sub(pf,3n),fuel) : {Space.run(_,g,t,n,Ref.BValue{i,stack},d) == None{} : Maybe<&1,Ref.Val>};
      Wrong.packed(obj,Domain.codes(p),Domain.codes(q),Wire.bytes(s),1n+Nat.sub(pf,3n),g,t,n,i,d,stack,
        Empty.wire_at(a,b,p,q,s,t,n,i,white,post,ascii_open(obj),ascii_close(obj),cur),
        Space.bytes_ok(p,Space.chars_ok(p,white)),Space.bytes_ok(q,Space.chars_ok(q,post)),room,guard)),
    reject_text(obj,p,q,s,o,sf,State.string_stack(up),lim,cap,white,post,fit,sr)}
