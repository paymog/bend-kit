import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-driver-proof.bend as Driver
import ./json-string-container-driver-proof.bend as StringDriver
import ./json-recursive-budget-proof.bend as Budget
import ./json-replay-delimiter-proof.bend as Mark
import ./json-replay-depth-proof.bend as Depth
import ./json-replay-array-proof.bend as ArrayStep
import ./json-context-cursor-proof.bend as Cursor
import ./json-key-transition-proof.bend as Input
import ./json-array-open-agreement-proof.bend as Open
import ./json-container-punctuation-proof.bend as Punct
import ./json-container-evidence-proof.bend as Evidence
import ./json-quote-grammar-copy-proof.bend as Copy
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-packed-container-space-proof.bend as White
import ./json-whitespace-proof.bend as Space
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def text_open(+p: String,+q: String,+r: String,+o: U32,+f: Nat,+up: List<&2,J.Fr>,
    white: Scan.Oks(~J.is_ws,Domain.codes(p)),post: Scan.Oks(~J.is_ws,Domain.codes(q)),stop: Suffix.nonspace(r),miss: Punct.Missing<93,r>,
    moves: {U32.is_lt(o,P.off(Cursor.str_end(p,91,q ++ r,o))) == True{} : Bool},fuel: {f == 1n+Nat.sub(f,1n) : Nat}) ->
    {Driver.value(f,P.Cur{Mark.source(p,91,q ++ r),o,String.length(Mark.source(p,91,q ++ r))},up) ==
      Driver.value(Nat.sub(f,1n),P.Cur{q ++ r,P.off(Cursor.str_end(p,91,q ++ r,o)),String.length(q ++ r)},J.FArr{Nil{}} <> up) : Maybe<&2,J.Val>}:
  +s = q ++ r
  +src = Mark.source(p,91,s)
  +n = String.length(src)
  +c : P.Cur = P.Cur{src,o,n}
  +o1 = P.off(Cursor.str_end(p,91,s,o))
  +next : J.Fr = J.FArr{Nil{}}
  +mid : P.Res<StringDriver.Step()> = P.Ok{P.Open{next},Cursor.str_end(p,91,s,o)}
  +dst : P.Cur = P.Cur{s,o1,String.length(s)}
  +read = Equal.trans(P.Res<StringDriver.Step()>,J.open(c),mid,P.Ok{P.Open{next},dst},
    Open.string(p,q,r,o,n,Space.chars_ok(p,white),Space.chars_ok(q,post),stop,miss),
    Equal.cong(P.Cur,P.Res<StringDriver.Step()>,x => P.Ok{P.Open{next},x},Cursor.str_end(p,91,s,o),dst,Cursor.str_rest(p,91,s,o)))
  %Equal.sym(Nat,f,1n+Nat.sub(f,1n),fuel) : {Driver.value(_,c,up) == Driver.value(Nat.sub(f,1n),dst,next <> up) : Maybe<&2,J.Val>}
  Driver.value_open(Nat.sub(f,1n),c,next,s,o1,String.length(s),up,read,moves)

def packed_open(+p: String,+q: String,+r: String,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),stop: Suffix.nonspace(r),valid: Utf8.scalars(r),
    +room: N.le(U32.to_nat(n),g),dep: {U32.is_lt(d,n) == True{} : Bool},cur: Scan.Cur(Wire.bytes(Mark.source(p,91,q ++ r)),t,n,i),
    miss_arr: Punct.Missing<93,r>,miss_obj: Punct.Missing<125,r>,fuel: {f == 2n+Nat.sub(f,2n) : Nat}) ->
    {Space.run(f,g,t,n,Ref.BValue{i,up},d) == Space.run(Nat.sub(f,2n),g,t,n,
      Ref.BValue{U32.add(White.after(Domain.codes(p),i),1),Ref.OArr{Nil{}} <> up},U32.add(d,1)) : Maybe<&1,Ref.Val>}:
  +j = U32.add(White.after(Domain.codes(p),i),1)
  %Equal.sym(Nat,f,2n+Nat.sub(f,2n),fuel) : {Space.run(_,g,t,n,Ref.BValue{i,up},d) ==
    Space.run(Nat.sub(f,2n),g,t,n,Ref.BValue{j,Ref.OArr{Nil{}} <> up},U32.add(d,1)) : Maybe<&1,Ref.Val>}
  Open.packed(p,q,r,Nat.sub(f,2n),g,t,n,i,d,up,white,post,stop,valid,room,dep,cur,miss_arr,miss_obj)

def byte_le(+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,cur: Scan.Cur(Wire.bytes(s),t,n,i)) -> N.le(U32.to_nat(i),U32.to_nat(n)):
  +a = U32.to_nat(i)
  +b = Scan.len(Wire.bytes(s))
  %Scan.cur.len(Wire.bytes(s),t,n,i,cur) : N.le(a,_)
  N.le_add_left(a,b)

def opened_at(+p: String,+q: String,+r: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Mark.source(p,91,q ++ r),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,91,q ++ r))),lim),
    +cur: Scan.Cur(Wire.bytes(Mark.source(p,91,q ++ r)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Mark.source(p,91,q ++ r)),sf),
    +pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,91,q ++ r)))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),+stop: Suffix.nonspace(r),
    misses: Copy.Dup(Punct.Missing<93,r>),miss_obj: Punct.Missing<125,r>,
    sbill: {sf == 1n+Nat.sub(sf,1n) : Nat} & N.le(1n+String.length(q ++ r),Nat.sub(sf,1n)),
    pbill: {pf == 2n+Nat.sub(pf,2n) : Nat} & N.le(Budget.budget(Scan.len(Wire.bytes(q ++ r))),Nat.sub(pf,2n))) ->
    Replay.Step(String.length(Mark.source(p,91,q ++ r)),State.State{Mark.source(p,91,q ++ r),o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},
      Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (text_miss,packed_miss) = misses
  (s_eq,sleft) = sbill
  (p_eq,pleft) = pbill
  +s = q ++ r
  +src = Mark.source(p,91,s)
  +j = U32.add(White.after(Domain.codes(p),i),1)
  +new_o = P.off(Cursor.str_end(p,91,s,o))
  +end : Input.SourceAt<s,new_o,lim,t,n,j> = Cursor.step(p,91,s,o,lim,t,n,i,cap,white,{==},Input.SourceAt{dom,fit,cur})
  +next_cur = ArrayStep.at_cursor(s,new_o,lim,t,n,j,end)
  +next_dep = Mark.push_room(p,91,s,t,n,i,j,State.level(up),cur,next_cur,depth)
  +dep = Depth.can_push(up,i,n,depth,N.le_trans(1n+State.level(up),U32.to_nat(j),U32.to_nat(n),next_dep,byte_le(s,t,n,j,next_cur)))
  +valid = Replay.domain_scalars(src,lim,dom)
  +rs = Suffix.valid_tail(q,r,Wire.scalar_tail(91,s,Suffix.valid_tail(p,SCon{Chr{91},s},valid)))
  +frames : State.Frames = State.ArrayFrame{Nil{},Nil{},{==},up}
  +dest : State.State<String.length(s)> = State.State{s,new_o,j,t,n,lim,g,Nat.sub(sf,1n),Nat.sub(pf,2n),State.Value{},frames,{==},end,cap,size,room,sleft,pleft,next_dep}
  Driver.Continue{String.length(s),dest,Mark.shorter(p,91,s),
    packed_open(p,q,r,pf,g,t,n,i,State.depth(up),State.packed_stack(up),white,post,stop,rs,room,dep,cur,packed_miss,miss_obj,p_eq),
    text_open(p,q,r,o,sf,State.string_stack(up),white,post,stop,text_miss,Mark.moves(p,91,s,o,lim,cap,fit),s_eq)}

def opened(+p: String,+q: String,+r: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Mark.source(p,91,q ++ r),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,91,q ++ r))),lim),
    +cur: Scan.Cur(Wire.bytes(Mark.source(p,91,q ++ r)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Mark.source(p,91,q ++ r)),sf),
    +pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,91,q ++ r)))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),+stop: Suffix.nonspace(r),
    miss_arr: Punct.Missing<93,r>,miss_obj: Punct.Missing<125,r>) ->
    Replay.Step(String.length(Mark.source(p,91,q ++ r)),State.State{Mark.source(p,91,q ++ r),o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},
      Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  opened_at(p,q,r,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,post,stop,Evidence.duplicate(93,r,miss_arr),miss_obj,
    Mark.text_room(p,91,q ++ r,1n,1n,1n,sf,sr,{==}),Mark.packed_room(p,91,q ++ r,2n,pf,pr,{==}))
