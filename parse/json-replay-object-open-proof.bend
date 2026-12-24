import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-driver-proof.bend as Driver
import ./json-recursive-budget-proof.bend as Budget
import ./json-replay-delimiter-proof.bend as Mark
import ./json-replay-depth-proof.bend as Depth
import ./json-replay-array-open-proof.bend as ArrayOpen
import ./json-replay-object-more-proof.bend as More
import ./json-replay-value-reject-proof.bend as Failed
import ./json-replay-member-proof.bend as Member
import ./json-context-cursor-proof.bend as Cursor
import ./json-key-transition-proof.bend as Input
import ./json-key-reject-agreement-proof.bend as Key
import ./json-string-object-context-proof.bend as Text
import ./json-container-punctuation-proof.bend as Punct
import ./json-punctuation-wire-proof.bend as Miss
import ./json-container-evidence-proof.bend as Evidence
import ./json-quote-string-failure-proof.bend as Fail
import ./json-quote-grammar-copy-proof.bend as Copy
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-packed-container-open-proof.bend as Packed
import ./json-packed-container-space-proof.bend as White
import ./json-whitespace-proof.bend as Space
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def empty_map() -> Map<&2,J.Val>:
  Map.new(&2,J.Val)

def packed_begin(+p: String,+q: String,+r: String,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+f: Nat,+up: State.Frames,
    +cur: Scan.Cur(Wire.bytes(Mark.source(p,123,q ++ r)),t,n,i),cur1: Scan.Cur(Wire.bytes(q ++ r),t,n,U32.add(White.after(Domain.codes(p),i),1)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),+stop: Suffix.nonspace(r),+valid: Utf8.scalars(r),
    +room: N.le(U32.to_nat(n),g),dep: {U32.is_lt(State.depth(up),n) == True{} : Bool},not_arr: Punct.Missing<93,r>,not_obj: Punct.Missing<125,r>) ->
    {Space.run(2n+f,g,t,n,Ref.BValue{i,State.packed_stack(up)},State.depth(up)) ==
      Member.run(f,g,t,n,U32.add(White.after(Domain.codes(p),i),1),Nil{},up) : Maybe<&1,Ref.Val>}:
  +a = Domain.codes(p)
  +b = Domain.codes(q)
  +j = U32.add(White.after(a,i),1)
  +d = State.depth(up)
  +s = q ++ r
  -stack = State.packed_stack(up)
  -first = Space.run(1n+f,g,t,n,Ref.BFirst{j,Ref.OObj{Nil{}},stack},d)
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(2n+f,g,t,n,Ref.BValue{i,stack},d),first,Member.run(f,g,t,n,j,Nil{},up),
    Packed.object(a,Wire.bytes(s),1n+f,g,t,n,i,d,stack,Key.ready(p,SCon{Chr{123},s},t,n,i,Space.chars_ok(p,white),cur),Space.bytes_ok(p,Space.chars_ok(p,white)),room),
    Packed.object_fields(b,Wire.bytes(r),f,g,t,n,j,d,stack,Key.ready(q,r,t,n,j,Space.chars_ok(q,post),cur1),Space.bytes_ok(q,Space.chars_ok(q,post)),room,
      Suffix.wire_stop(r,Suffix.string_stop(r,stop),valid),Miss.absent(r,93,{==},valid,not_arr),Miss.absent(r,125,{==},valid,not_obj),dep,Evidence.octets(r,valid)))

def miss_close(+p: String,+q: String,+r: String,+o: U32,+post: Scan.Oks(~J.is_ws,Domain.codes(q)),+stop: Suffix.nonspace(r),not_obj: Punct.Missing<125,r>) ->
    Fail.Failure<U32,J.tok(125,Cursor.str_end(p,123,q ++ r,o))>:
  +s = q ++ r
  +d = Cursor.str_end(p,123,s,o)
  +j = P.off(d)
  %Equal.sym(P.Cur,d,Member.begin(s,j),Cursor.str_rest(p,123,s,o)) : Fail.Failure<U32,J.tok(125,_)>
  Punct.miss(125,s,q,r,j,String.length(s),{==},Space.chars_ok(q,post),Suffix.string_stop(r,stop),not_obj)

def lift_key(+p: String,+s: String,+o: U32,+k: String,+tail: String,+j: U32,
    read: {J.key(Member.begin(s,P.off(Cursor.str_end(p,123,s,o)))) == P.Ok{k,Member.begin(tail,j)} : P.Res<String>}) ->
    {J.key(Cursor.str_end(p,123,s,o)) == P.Ok{k,Member.begin(tail,j)} : P.Res<String>}:
  +d = Cursor.str_end(p,123,s,o)
  %Equal.sym(P.Cur,d,Member.begin(s,P.off(d)),Cursor.str_rest(p,123,s,o)) : {J.key(_) == P.Ok{k,Member.begin(tail,j)} : P.Res<String>}
  read

def bad_key(+p: String,+s: String,+o: U32,read: Fail.Failure<String,J.key(Member.begin(s,P.off(Cursor.str_end(p,123,s,o))))>) ->
    Fail.Failure<String,J.key(Cursor.str_end(p,123,s,o))>:
  +d = Cursor.str_end(p,123,s,o)
  %Equal.sym(P.Cur,d,Member.begin(s,P.off(d)),Cursor.str_rest(p,123,s,o)) : Fail.Failure<String,J.key(_)>
  read

def decide(+p: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Mark.source(p,123,s),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,123,s))),lim),
    +cur: Scan.Cur(Wire.bytes(Mark.source(p,123,s)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Mark.source(p,123,s)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,123,s)))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(p)),s_eq: {sf == 1n+Nat.sub(sf,1n) : Nat},
    close: Fail.Failure<U32,J.tok(125,Cursor.str_end(p,123,s,o))>,
    first: {State.packed(String.length(Mark.source(p,123,s)),State.State{Mark.source(p,123,s),o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},
        Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}) ==
      Member.run(Nat.sub(pf,2n),g,t,n,U32.add(White.after(Domain.codes(p),i),1),Nil{},up) : Maybe<&1,Ref.Val>},
    result: Member.Outcome<s,P.off(Cursor.str_end(p,123,s,o)),Nat.sub(pf,2n),Nat.sub(sf,1n),g,t,n,U32.add(White.after(Domain.codes(p),i),1),Nil{},empty_map(),up>) ->
    Replay.Step(String.length(Mark.source(p,123,s)),State.State{Mark.source(p,123,s),o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},
      Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  match result:
    case Member.Failed{text,bytes}:
      +src = Mark.source(p,123,s)
      -a = State.packed(String.length(src),State.State{src,o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth})
      -mid = Member.run(Nat.sub(pf,2n),g,t,n,U32.add(White.after(Domain.codes(p),i),1),Nil{},up)
      Driver.Rejected{Equal.trans(Maybe<&1,Ref.Val>,a,mid,None{},first,bytes),
        Failed.text_failed(src,o,sf,State.string_stack(up),s_eq,Text.rejected(p,s,o,String.length(src),Space.chars_ok(p,white),close,bad_key(p,s,o,text)))}
    case Member.Member{+tail,+j,+key,+next,less,moved,read,bytes,text}:
      +src = Mark.source(p,123,s)
      -a = State.packed(String.length(src),State.State{src,o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth})
      -mid = Member.run(Nat.sub(pf,2n),g,t,n,U32.add(White.after(Domain.codes(p),i),1),Nil{},up)
      +k = String.length(tail)
      +moves = More.progress(o,P.off(Cursor.str_end(p,123,s,o)),j,Mark.moves(p,123,s,o,lim,cap,fit),moved)
      +c = Member.begin(src,o)
      +end = Member.begin(tail,j)
      +frame : J.Fr = J.FObj{empty_map(),key}
      +before = State.string_stack(up)
      +good = Text.opened(p,s,o,String.length(src),key,end,Space.chars_ok(p,white),close,lift_key(p,s,o,key,tail,j,read))
      +string : {Driver.value(sf,c,before) == Driver.value(Nat.sub(sf,1n),end,frame <> before) : Maybe<&2,J.Val>} =
        (%Equal.sym(Nat,sf,1n+Nat.sub(sf,1n),s_eq) : {Driver.value(_,c,before) == Driver.value(Nat.sub(sf,1n),end,frame <> before) : Maybe<&2,J.Val>};
          Driver.value_open(Nat.sub(sf,1n),c,frame,tail,j,k,before,good,moves))
      Driver.Continue{k,next,N.lt_of_le_of_lt(k,String.length(s),String.length(src),less,Mark.shorter(p,123,s)),
        Equal.trans(Maybe<&1,Ref.Val>,a,mid,State.packed(k,next),first,bytes),
        Equal.trans(Maybe<&2,J.Val>,Driver.value(sf,c,before),Driver.value(Nat.sub(sf,1n),end,frame <> before),State.text(k,next),string,text)}

def after_brace(+p: String,+q: String,+r: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Mark.source(p,123,q ++ r),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,123,q ++ r))),lim),
    +cur: Scan.Cur(Wire.bytes(Mark.source(p,123,q ++ r)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Mark.source(p,123,q ++ r)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,123,q ++ r)))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),+stop: Suffix.nonspace(r),
    not_arr: Punct.Missing<93,r>,misses: Copy.Dup(Punct.Missing<125,r>),
    sbill: {sf == 1n+Nat.sub(sf,1n) : Nat} & N.le(1n+String.length(q ++ r),Nat.sub(sf,1n)),
    pbill: {pf == 2n+Nat.sub(pf,2n) : Nat} & N.le(Budget.budget(Scan.len(Wire.bytes(q ++ r))),Nat.sub(pf,2n)),
    end: Input.SourceAt<q ++ r,P.off(Cursor.str_end(p,123,q ++ r,o)),lim,t,n,U32.add(White.after(Domain.codes(p),i),1)>) ->
    Replay.Step(String.length(Mark.source(p,123,q ++ r)),State.State{Mark.source(p,123,q ++ r),o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},
      Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (text_miss,packed_miss) = misses
  (s_eq,s_left) = sbill
  (p_eq,p_left) = pbill
  Input.SourceAt{+dom1,fit1,+cur1} = end
  +s = q ++ r
  +src = Mark.source(p,123,s)
  +o1 = P.off(Cursor.str_end(p,123,s,o))
  +j = U32.add(White.after(Domain.codes(p),i),1)
  +next = Mark.push_room(p,123,s,t,n,i,j,State.level(up),cur,cur1,depth)
  +guard = Depth.can_push(up,i,n,depth,N.le_trans(1n+State.level(up),U32.to_nat(j),U32.to_nat(n),next,ArrayOpen.byte_le(s,t,n,j,cur1)))
  +valid = Suffix.valid_tail(q,r,Replay.domain_scalars(s,lim,dom1))
  +d = State.depth(up)
  -stack = State.packed_stack(up)
  first : {Space.run(pf,g,t,n,Ref.BValue{i,stack},d) == Member.run(Nat.sub(pf,2n),g,t,n,j,Nil{},up) : Maybe<&1,Ref.Val>} =
    (%Equal.sym(Nat,pf,2n+Nat.sub(pf,2n),p_eq) : {Space.run(_,g,t,n,Ref.BValue{i,stack},d) == Member.run(Nat.sub(pf,2n),g,t,n,j,Nil{},up) : Maybe<&1,Ref.Val>};
    packed_begin(p,q,r,g,t,n,i,Nat.sub(pf,2n),up,cur,cur1,white,post,stop,valid,room,guard,not_arr,packed_miss))
  decide(p,s,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,s_eq,miss_close(p,q,r,o,post,stop,text_miss),first,
    Member.member(s,o1,Nat.sub(pf,2n),Nat.sub(sf,1n),g,t,n,j,lim,Nil{},empty_map(),up,{==},cap,size,room,s_left,p_left,next,dom1,fit1,cur1))

def opened(+p: String,+q: String,+r: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Mark.source(p,123,q ++ r),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,123,q ++ r))),lim),
    +cur: Scan.Cur(Wire.bytes(Mark.source(p,123,q ++ r)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Mark.source(p,123,q ++ r)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,123,q ++ r)))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),+stop: Suffix.nonspace(r),
    not_arr: Punct.Missing<93,r>,not_obj: Punct.Missing<125,r>) ->
    Replay.Step(String.length(Mark.source(p,123,q ++ r)),State.State{Mark.source(p,123,q ++ r),o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},
      Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  +s = q ++ r
  after_brace(p,q,r,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,post,stop,not_arr,Evidence.duplicate(125,r,not_obj),
    Mark.text_room(p,123,s,1n,1n,1n,sf,sr,{==}),Mark.packed_room(p,123,s,2n,pf,pr,{==}),Cursor.step(p,123,s,o,lim,t,n,i,cap,white,{==},Input.SourceAt{dom,fit,cur}))
