import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-driver-proof.bend as Driver
import ./json-string-container-driver-proof.bend as StringDriver
import ./json-recursive-budget-proof.bend as Budget
import ./json-replay-values-proof.bend as V
import ./json-context-cursor-proof.bend as Cursor
import ./json-key-transition-proof.bend as Input
import ./json-replay-delimiter-proof.bend as Mark
import ./json-container-projection-proof.bend as Projection
import ./json-container-frame-proof.bend as Frame
import ./json-container-proof.bend as Text
import ./json-key-reject-agreement-proof.bend as Key
import ./json-packed-container-next-proof.bend as Packed
import ./json-packed-container-space-proof.bend as White
import ./json-whitespace-proof.bend as Space
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def set_items(+rv: V.Value,+v: J.Val,+xs: List<&2,V.Value>,+text: List<&2,J.Val>,+up: State.Frames,
    item: {Project.value(V.emit(rv,True{})) == v : J.Val},old: {Projection.items(State.reverse_items(xs)) == text : List<&2,J.Val>}) -> State.Frames:
  State.ArrayFrame{rv <> xs,v <> text,Frame.array_add(V.emit(rv,True{}),State.reverse_items(xs),v,text,item,old),up}

def packed_more(+p: String,+s: String,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -rv: Ref.Val,-xs: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,+white: Scan.Oks(~J.is_ws,Domain.codes(p)),
    cur: Scan.Cur(Wire.bytes(Mark.source(p,44,s)),t,n,i),room: N.le(U32.to_nat(n),g),fuel: {f == 2n+Nat.sub(f,2n) : Nat}) ->
    {Space.run(f,g,t,n,Ref.BAfter{rv,i,Ref.OArr{xs} <> up},d) ==
      Space.run(Nat.sub(f,2n),g,t,n,Ref.BValue{U32.add(White.after(Domain.codes(p),i),1),Ref.OArr{rv <> xs} <> up},d) : Maybe<&1,Ref.Val>}:
  +q = Domain.codes(p)
  +end = U32.add(White.after(q,i),1)
  %Equal.sym(Nat,f,2n+Nat.sub(f,2n),fuel) : {Space.run(_,g,t,n,Ref.BAfter{rv,i,Ref.OArr{xs} <> up},d) ==
    Space.run(Nat.sub(f,2n),g,t,n,Ref.BValue{end,Ref.OArr{rv <> xs} <> up},d) : Maybe<&1,Ref.Val>}
  Packed.array_more(q,Wire.bytes(s),Nat.sub(f,2n),g,t,n,i,d,rv,xs,up,
    Key.ready(p,SCon{Chr{44},s},t,n,i,Space.chars_ok(p,white),cur),Space.bytes_ok(p,Space.chars_ok(p,white)),room)

def text_more(+p: String,+s: String,+o: U32,+f: Nat,+v: J.Val,+xs: List<&2,J.Val>,+up: List<&2,J.Fr>,
    white: Scan.Oks(~J.is_ws,Domain.codes(p)),moves: {U32.is_lt(o,P.off(Cursor.str_end(p,44,s,o))) == True{} : Bool},fuel: {f == 2n+Nat.sub(f,2n) : Nat}) ->
    {Driver.after(f,P.Cur{Mark.source(p,44,s),o,String.length(Mark.source(p,44,s))},v,J.FArr{xs} <> up) ==
      Driver.value(Nat.sub(f,2n),P.Cur{s,P.off(Cursor.str_end(p,44,s,o)),String.length(s)},J.FArr{v <> xs} <> up) : Maybe<&2,J.Val>}:
  +src = Mark.source(p,44,s)
  +len = String.length(src)
  +c : P.Cur = P.Cur{src,o,len}
  +j = P.off(Cursor.str_end(p,44,s,o))
  +next : J.Fr = J.FArr{v <> xs}
  +lhs = J.next(J.FArr{xs},v,c)
  +mid : P.Res<StringDriver.Step()> = P.Ok{P.Open{next},Cursor.str_end(p,44,s,o)}
  +rhs : P.Res<StringDriver.Step()> = P.Ok{P.Open{next},P.Cur{s,j,String.length(s)}}
  +read = Equal.trans(P.Res<StringDriver.Step()>,lhs,mid,rhs,Text.arr_more(xs,v,p,s,o,len,Space.chars_ok(p,white)),
    Equal.cong(P.Cur,P.Res<StringDriver.Step()>,x => P.Ok{P.Open{next},x},Cursor.str_end(p,44,s,o),P.Cur{s,j,String.length(s)},Cursor.str_rest(p,44,s,o)))
  %Equal.sym(Nat,f,2n+Nat.sub(f,2n),fuel) : {Driver.after(_,c,v,J.FArr{xs} <> up) ==
    Driver.value(Nat.sub(f,2n),P.Cur{s,j,String.length(s)},next <> up) : Maybe<&2,J.Val>}
  Driver.after_open(Nat.sub(f,2n),c,v,J.FArr{xs},next,s,j,String.length(s),up,read,moves)

def at_cursor(+p: String,+o: U32,+lim: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,a: Input.SourceAt<p,o,lim,t,n,i>) ->
    Scan.Cur(Wire.bytes(p),t,n,i):
  Input.SourceAt{_,_,cur} = a
  cur

def more_at(+p: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,
    +rv: V.Value,+v: J.Val,+xs: List<&2,V.Value>,+texts: List<&2,J.Val>,+up: State.Frames,
    +proj: {Project.value(V.emit(rv,True{})) == v : J.Val},+items: {Projection.items(State.reverse_items(xs)) == texts : List<&2,J.Val>},
    +dom: Domain.Text(Mark.source(p,44,s),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,44,s))),lim),
    +cur: Scan.Cur(Wire.bytes(Mark.source(p,44,s)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(2n+String.length(Mark.source(p,44,s)),sf),
    +pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,44,s)))),pf),
    +depth: N.le(U32.to_nat(State.depth(State.ArrayFrame{xs,texts,items,up})),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(p)),
    sbill: {sf == 2n+Nat.sub(sf,2n) : Nat} & N.le(1n+String.length(s),Nat.sub(sf,2n)),
    pbill: {pf == 2n+Nat.sub(pf,2n) : Nat} & N.le(Budget.budget(Scan.len(Wire.bytes(s))),Nat.sub(pf,2n))) ->
    Replay.Step(String.length(Mark.source(p,44,s)),State.State{Mark.source(p,44,s),o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},
      State.ArrayFrame{xs,texts,items,up},{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (s_eq,sleft) = sbill
  (p_eq,pleft) = pbill
  +origin : Input.SourceAt<Mark.source(p,44,s),o,lim,t,n,i> = Input.SourceAt{dom,fit,cur}
  +new_o = P.off(Cursor.str_end(p,44,s,o))
  +j = U32.add(White.after(Domain.codes(p),i),1)
  +end : Input.SourceAt<s,new_o,lim,t,n,j> = Cursor.step(p,44,s,o,lim,t,n,i,cap,white,{==},origin)
  +next_cur = at_cursor(s,new_o,lim,t,n,j,end)
  +d = State.depth(State.ArrayFrame{xs,texts,items,up})
  +dep = Mark.depth_room(p,44,s,t,n,i,j,d,cur,next_cur,depth)
  +frames = set_items(rv,v,xs,texts,up,proj,items)
  +dest : State.State<String.length(s)> = State.State{s,new_o,j,t,n,lim,g,Nat.sub(sf,2n),Nat.sub(pf,2n),State.Value{},frames,{==},end,cap,size,room,sleft,pleft,dep}
  Driver.Continue{String.length(s),dest,Mark.shorter(p,44,s),
    packed_more(p,s,pf,g,t,n,i,d,V.emit(rv,True{}),State.reverse_items(xs),State.packed_stack(up),white,cur,room,p_eq),
    text_more(p,s,o,sf,v,texts,State.string_stack(up),white,Mark.moves(p,44,s,o,lim,cap,fit),s_eq)}

def more(+p: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,
    +rv: V.Value,+v: J.Val,+xs: List<&2,V.Value>,+texts: List<&2,J.Val>,+up: State.Frames,
    +proj: {Project.value(V.emit(rv,True{})) == v : J.Val},+items: {Projection.items(State.reverse_items(xs)) == texts : List<&2,J.Val>},
    +dom: Domain.Text(Mark.source(p,44,s),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,44,s))),lim),
    +cur: Scan.Cur(Wire.bytes(Mark.source(p,44,s)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(2n+String.length(Mark.source(p,44,s)),sf),
    +pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,44,s)))),pf),
    +depth: N.le(U32.to_nat(State.depth(State.ArrayFrame{xs,texts,items,up})),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(p))) ->
    Replay.Step(String.length(Mark.source(p,44,s)),State.State{Mark.source(p,44,s),o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},
      State.ArrayFrame{xs,texts,items,up},{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  more_at(p,s,o,i,t,n,lim,g,sf,pf,rv,v,xs,texts,up,proj,items,dom,fit,cur,cap,size,room,sr,pr,depth,white,
    Mark.text_room(p,44,s,2n,1n,2n,sf,sr,{==}),Mark.packed_room(p,44,s,2n,pf,pr,{==}))
