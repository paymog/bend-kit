import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-driver-proof.bend as Driver
import ./json-recursive-budget-proof.bend as Budget
import ./json-replay-values-proof.bend as V
import ./json-context-cursor-proof.bend as Cursor
import ./json-key-transition-proof.bend as Input
import ./json-replay-delimiter-proof.bend as Mark
import ./json-replay-member-proof.bend as KeyReplay
import ./json-container-frame-proof.bend as Frame
import ./json-container-projection-proof.bend as Projection
import ./json-container-proof.bend as Text
import ./json-container-separator-reject-proof.bend as Reject
import ./json-quote-string-failure-proof.bend as Fail
import ./json-key-reject-agreement-proof.bend as Key
import ./json-packed-container-next-proof.bend as Packed
import ./json-packed-container-space-proof.bend as White
import ./json-whitespace-proof.bend as Space
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import ../encoding/encoding.bend as Encoding
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def packed_more(+p: String,+s: String,+pf: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+up: State.Frames,
    +rv: V.Value,+fields: List<&2,V.Field>,+key: V.Name,+white: Scan.Oks(~J.is_ws,Domain.codes(p)),
    cur: Scan.Cur(Wire.bytes(Mark.source(p,44,s)),t,n,i),room: N.le(U32.to_nat(n),g),fuel: {pf == 2n+Nat.sub(pf,2n) : Nat}) ->
    {Space.run(pf,g,t,n,Ref.BAfter{V.emit(rv,True{}),i,Ref.OKey{State.reverse_fields(fields),V.name(key)} <> State.packed_stack(up)},U32.add(State.depth(up),1)) ==
      KeyReplay.run(Nat.sub(pf,2n),g,t,n,U32.add(White.after(Domain.codes(p),i),1),V.Field{key,rv} <> fields,up) : Maybe<&1,Ref.Val>}:
  +q = Domain.codes(p)
  +j = U32.add(White.after(q,i),1)
  +d = U32.add(State.depth(up),1)
  -a : Ref.Sb = Ref.BAfter{V.emit(rv,True{}),i,Ref.OKey{State.reverse_fields(fields),V.name(key)} <> State.packed_stack(up)}
  %Equal.sym(Nat,pf,2n+Nat.sub(pf,2n),fuel) : {Space.run(_,g,t,n,a,d) == KeyReplay.run(Nat.sub(pf,2n),g,t,n,j,V.Field{key,rv} <> fields,up) : Maybe<&1,Ref.Val>}
  Packed.object_more(q,Wire.bytes(s),Nat.sub(pf,2n),g,t,n,i,d,V.name(key),V.emit(rv,True{}),State.reverse_fields(fields),State.packed_stack(up),
    Key.ready(p,SCon{Chr{44},s},t,n,i,Space.chars_ok(p,white),cur),Space.bytes_ok(p,Space.chars_ok(p,white)),room)

def failure_at(+p: String,+s: String,+o: U32,+v: J.Val,+m: Map<&2,J.Val>,+k: String,
    white: Scan.Oks(~J.is_ws,Domain.codes(p)),bad: Fail.Failure<String,J.key(KeyReplay.begin(s,P.off(Cursor.str_end(p,44,s,o))))>) ->
    Fail.Failure<P.Step<J.Val,J.Fr>,J.next(J.FObj{m,k},v,KeyReplay.begin(Mark.source(p,44,s),o))>:
  +c = KeyReplay.begin(Mark.source(p,44,s),o)
  +r : String = SCon{Chr{44},s}
  +at = Text.at(p,r,o,String.length(Mark.source(p,44,s)))
  +d = Cursor.str_end(p,44,s,o)
  +a = P.off(at)
  +b = P.fuel(at)
  Reject.bad_key_at(c,p,s,a,b,m,k,v,Text.space_run(p,r,o,String.length(Mark.source(p,44,s)),Space.chars_ok(p,white),{==}),
    (%Equal.sym(P.Cur,d,KeyReplay.begin(s,P.off(d)),Cursor.str_rest(p,44,s,o)) : Fail.Failure<String,J.key(_)>; bad))

def fail_text(+p: String,+s: String,+o: U32,+sf: Nat,+v: J.Val,+m: Map<&2,J.Val>,+k: String,+up: List<&2,J.Fr>,
    eq: {sf == 2n+Nat.sub(sf,2n) : Nat},bad: Fail.Failure<P.Step<J.Val,J.Fr>,J.next(J.FObj{m,k},v,KeyReplay.begin(Mark.source(p,44,s),o))>) ->
    {Driver.after(sf,KeyReplay.begin(Mark.source(p,44,s),o),v,J.FObj{m,k} <> up) == None{} : Maybe<&2,J.Val>}:
  Fail.Failed{at,why,form} = bad
  +c = KeyReplay.begin(Mark.source(p,44,s),o)
  %Equal.sym(Nat,sf,2n+Nat.sub(sf,2n),eq) : {Driver.after(_,c,v,J.FObj{m,k} <> up) == None{} : Maybe<&2,J.Val>}
  Driver.after_fail(Nat.sub(sf,2n),c,v,J.FObj{m,k},at,why,up,form)

def text_more(+p: String,+s: String,+o: U32,+sf: Nat,+v: J.Val,+m: Map<&2,J.Val>,+k: String,+up: List<&2,J.Fr>,+name: String,+tail: String,+j: U32,
    white: Scan.Oks(~J.is_ws,Domain.codes(p)),moves: {U32.is_lt(o,j) == True{} : Bool},eq: {sf == 2n+Nat.sub(sf,2n) : Nat},
    read: {J.key(KeyReplay.begin(s,P.off(Cursor.str_end(p,44,s,o)))) == P.Ok{name,KeyReplay.begin(tail,j)} : P.Res<String>}) ->
    {Driver.after(sf,KeyReplay.begin(Mark.source(p,44,s),o),v,J.FObj{m,k} <> up) ==
      Driver.value(Nat.sub(sf,2n),KeyReplay.begin(tail,j),J.FObj{Map.set(&2,J.Val,m,k,v),name} <> up) : Maybe<&2,J.Val>}:
  +c = KeyReplay.begin(Mark.source(p,44,s),o)
  +end = KeyReplay.begin(tail,j)
  +d = Cursor.str_end(p,44,s,o)
  +next : J.Fr = J.FObj{Map.set(&2,J.Val,m,k,v),name}
  +good = Text.obj_more(m,k,v,p,s,o,String.length(Mark.source(p,44,s)),name,end,Space.chars_ok(p,white),
    (%Equal.sym(P.Cur,d,KeyReplay.begin(s,P.off(d)),Cursor.str_rest(p,44,s,o)) : {J.key(_) == P.Ok{name,end} : P.Res<String>}; read))
  %Equal.sym(Nat,sf,2n+Nat.sub(sf,2n),eq) : {Driver.after(_,c,v,J.FObj{m,k} <> up) == Driver.value(Nat.sub(sf,2n),end,next <> up) : Maybe<&2,J.Val>}
  Driver.after_open(Nat.sub(sf,2n),c,v,J.FObj{m,k},next,tail,j,String.length(tail),up,good,moves)

def progress(+a: U32,+b: U32,+c: U32,first: {U32.is_lt(a,b) == True{} : Bool},last: N.le(U32.to_nat(b),U32.to_nat(c))) -> {U32.is_lt(a,c) == True{} : Bool}:
  +p = U32.to_nat(a)
  +q = U32.to_nat(b)
  +r = U32.to_nat(c)
  +ab = Equal.trans(Bool,Nat.is_lt(p,q),U32.is_lt(a,b),True{},Equal.sym(Bool,U32.is_lt(a,b),Nat.is_lt(p,q),L.u32_is_lt_nat(a,b)),first)
  Equal.trans(Bool,U32.is_lt(a,c),Nat.is_lt(p,r),True{},L.u32_is_lt_nat(a,c),N.lt_of_lt_of_le(p,q,r,ab,last))

def decide(+p: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,
    +rv: V.Value,+v: J.Val,+fields: List<&2,V.Field>,+map: Map<&2,J.Val>,+key: V.Name,+k: String,+up: State.Frames,
    +proj: {Project.value(V.emit(rv,True{})) == v : J.Val},+items: {Projection.reversed(State.reverse_fields(fields),Map.new(&2,J.Val)) == map : Map<&2,J.Val>},
    +name: {Encoding.utf8.decode(V.name(key)) == k : String},+dom: Domain.Text(Mark.source(p,44,s),lim),
    +fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,44,s))),lim),+cur: Scan.Cur(Wire.bytes(Mark.source(p,44,s)),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(2n+String.length(Mark.source(p,44,s)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,44,s)))),pf),
    +depth: N.le(1n+State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(p)),
    +s_eq: {sf == 2n+Nat.sub(sf,2n) : Nat},+p_eq: {pf == 2n+Nat.sub(pf,2n) : Nat},
    result: KeyReplay.Outcome<s,P.off(Cursor.str_end(p,44,s,o)),Nat.sub(pf,2n),Nat.sub(sf,2n),g,t,n,U32.add(White.after(Domain.codes(p),i),1),V.Field{key,rv} <> fields,Map.set(&2,J.Val,map,k,v),up>) ->
    Replay.Step(String.length(Mark.source(p,44,s)),State.State{Mark.source(p,44,s),o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},
      State.ObjectFrame{fields,map,key,k,items,name,up},{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  match result:
    case KeyReplay.Failed{text,bytes}:
      -from = State.packed(String.length(Mark.source(p,44,s)),State.State{Mark.source(p,44,s),o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},
        State.ObjectFrame{fields,map,key,k,items,name,up},{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth})
      -keyed = KeyReplay.run(Nat.sub(pf,2n),g,t,n,U32.add(White.after(Domain.codes(p),i),1),V.Field{key,rv} <> fields,up)
      Driver.Rejected{Equal.trans(Maybe<&1,Ref.Val>,from,keyed,None{},packed_more(p,s,pf,g,t,n,i,up,rv,fields,key,white,cur,room,p_eq),bytes),
        fail_text(p,s,o,sf,v,map,k,State.string_stack(up),s_eq,failure_at(p,s,o,v,map,k,white,text))}
    case KeyReplay.Member{+tail,+j,+other,+next,less,moved,read,bytes,text}:
      -from = State.packed(String.length(Mark.source(p,44,s)),State.State{Mark.source(p,44,s),o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},
        State.ObjectFrame{fields,map,key,k,items,name,up},{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth})
      -keyed = KeyReplay.run(Nat.sub(pf,2n),g,t,n,U32.add(White.after(Domain.codes(p),i),1),V.Field{key,rv} <> fields,up)
      +a = String.length(tail)
      +child = Driver.value(Nat.sub(sf,2n),KeyReplay.begin(tail,j),J.FObj{Map.set(&2,J.Val,map,k,v),other} <> State.string_stack(up))
      +old = Driver.after(sf,KeyReplay.begin(Mark.source(p,44,s),o),v,J.FObj{map,k} <> State.string_stack(up))
      +walk = progress(o,P.off(Cursor.str_end(p,44,s,o)),j,Mark.moves(p,44,s,o,lim,cap,fit),moved)
      Driver.Continue{a,next,N.lt_of_le_of_lt(a,String.length(s),String.length(Mark.source(p,44,s)),less,Mark.shorter(p,44,s)),
        Equal.trans(Maybe<&1,Ref.Val>,from,keyed,State.packed(a,next),packed_more(p,s,pf,g,t,n,i,up,rv,fields,key,white,cur,room,p_eq),bytes),
        Equal.trans(Maybe<&2,J.Val>,old,child,State.text(a,next),text_more(p,s,o,sf,v,map,k,State.string_stack(up),other,tail,j,white,walk,s_eq,read),text)}

def after_delimiter(+p: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,
    +rv: V.Value,+v: J.Val,+fields: List<&2,V.Field>,+map: Map<&2,J.Val>,+key: V.Name,+k: String,+up: State.Frames,
    +proj: {Project.value(V.emit(rv,True{})) == v : J.Val},+items: {Projection.reversed(State.reverse_fields(fields),Map.new(&2,J.Val)) == map : Map<&2,J.Val>},
    +name: {Encoding.utf8.decode(V.name(key)) == k : String},+dom: Domain.Text(Mark.source(p,44,s),lim),
    +fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,44,s))),lim),+cur: Scan.Cur(Wire.bytes(Mark.source(p,44,s)),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(2n+String.length(Mark.source(p,44,s)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,44,s)))),pf),
    +depth: N.le(1n+State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(p)),
    sbill: {sf == 2n+Nat.sub(sf,2n) : Nat} & N.le(1n+String.length(s),Nat.sub(sf,2n)),
    pbill: {pf == 2n+Nat.sub(pf,2n) : Nat} & N.le(Budget.budget(Scan.len(Wire.bytes(s))),Nat.sub(pf,2n)),
    end: Input.SourceAt<s,P.off(Cursor.str_end(p,44,s,o)),lim,t,n,U32.add(White.after(Domain.codes(p),i),1)>) ->
    Replay.Step(String.length(Mark.source(p,44,s)),State.State{Mark.source(p,44,s),o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},
      State.ObjectFrame{fields,map,key,k,items,name,up},{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (s_eq,s_left) = sbill
  (p_eq,p_left) = pbill
  Input.SourceAt{new_dom,new_fit,+new_cur} = end
  +j = U32.add(White.after(Domain.codes(p),i),1)
  +o1 = P.off(Cursor.str_end(p,44,s,o))
  +updated = Map.set(&2,J.Val,map,k,v)
  +both = Frame.object_add(V.name(key),V.emit(rv,True{}),State.reverse_fields(fields),k,v,map,name,proj,items)
  +dep = Mark.depth_room(p,44,s,t,n,i,j,1n+State.level(up),cur,new_cur,depth)
  decide(p,s,o,i,t,n,lim,g,sf,pf,rv,v,fields,map,key,k,up,proj,items,name,dom,fit,cur,cap,size,room,sr,pr,depth,white,s_eq,p_eq,
    KeyReplay.member(s,o1,Nat.sub(pf,2n),Nat.sub(sf,2n),g,t,n,j,lim,V.Field{key,rv} <> fields,updated,up,both,cap,size,room,s_left,p_left,dep,new_dom,new_fit,new_cur))

def more(+p: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,
    +rv: V.Value,+v: J.Val,+fields: List<&2,V.Field>,+map: Map<&2,J.Val>,+key: V.Name,+k: String,+up: State.Frames,
    +proj: {Project.value(V.emit(rv,True{})) == v : J.Val},+items: {Projection.reversed(State.reverse_fields(fields),Map.new(&2,J.Val)) == map : Map<&2,J.Val>},
    +name: {Encoding.utf8.decode(V.name(key)) == k : String},+dom: Domain.Text(Mark.source(p,44,s),lim),
    +fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,44,s))),lim),+cur: Scan.Cur(Wire.bytes(Mark.source(p,44,s)),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(2n+String.length(Mark.source(p,44,s)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,44,s)))),pf),
    +depth: N.le(1n+State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(p))) ->
    Replay.Step(String.length(Mark.source(p,44,s)),State.State{Mark.source(p,44,s),o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},
      State.ObjectFrame{fields,map,key,k,items,name,up},{==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  after_delimiter(p,s,o,i,t,n,lim,g,sf,pf,rv,v,fields,map,key,k,up,proj,items,name,dom,fit,cur,cap,size,room,sr,pr,depth,white,
    Mark.text_room(p,44,s,2n,1n,2n,sf,sr,{==}),Mark.packed_room(p,44,s,2n,pf,pr,{==}),
    Cursor.step(p,44,s,o,lim,t,n,i,cap,white,{==},Input.SourceAt{dom,fit,cur}))
