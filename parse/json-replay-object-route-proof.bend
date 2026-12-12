import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-driver-proof.bend as Driver
import ./json-replay-shape-proof.bend as Shape
import ./json-replay-end-proof.bend as End
import ./json-replay-array-route-proof.bend as ArrayRoute
import ./json-recursive-budget-proof.bend as Budget
import ./json-replay-values-proof.bend as V
import ./json-key-transition-proof.bend as Input
import ./json-container-projection-proof.bend as Projection
import ./json-container-delimiter-syntax-proof.bend as Syntax
import ./json-container-evidence-proof.bend as Evidence
import ./json-container-punctuation-proof.bend as Punct
import ./json-quote-string-failure-proof.bend as Fail
import ./json-quote-grammar-copy-proof.bend as Copy
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-container-separator-reject-proof.bend as Text
import ./json-key-reject-agreement-proof.bend as Key
import ./json-punctuation-wire-proof.bend as Miss
import ./json-packed-container-route-proof.bend as Route
import ./json-packed-container-step-proof.bend as Step
import ./json-packed-container-space-proof.bend as White
import ./json-replay-object-more-proof.bend as More
import ./json-replay-object-close-proof.bend as Close
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-whitespace-proof.bend as Space
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/encoding.bend as Encoding
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def packed_reject(+p: String,+s: String,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -rv: Ref.Val,-seen: Project.Fields(),-k: Bytes.Bytes,-up: List<&1,Ref.Open>,
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),cap: N.le(U32.to_nat(n),g),cur: Scan.Cur(Wire.bytes(p ++ s),t,n,i),
    +valid: Utf8.scalars(s),+stop: Suffix.nonspace(s),comma: Punct.Missing<44,s>,end: Punct.Missing<125,s>) ->
    {Space.run(2n+f,g,t,n,Ref.BAfter{rv,i,Ref.OKey{seen,k} <> up},d) == None{} : Maybe<&1,Ref.Val>}:
  +bytes = Wire.bytes(s)
  +pre = Domain.codes(p)
  +place = Key.ready(p,s,t,n,i,Space.chars_ok(p,white),cur)
  -all : Project.Fields() = (k,rv) <> seen
  -frame : Ref.Open = Ref.OObj{all}
  -mid = Space.run(1n+f,g,t,n,Ref.BSep{i,frame,up},d)
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(2n+f,g,t,n,Ref.BAfter{rv,i,Ref.OKey{seen,k} <> up},d),mid,None{},
    Step.object_item(1n+f,g,t,n,i,d,rv,k,seen,up),Route.sep_bad(pre,bytes,f,g,t,n,i,d,frame,up,place,Space.bytes_ok(p,Space.chars_ok(p,white)),cap,
      Suffix.wire_stop(s,Suffix.string_stop(s,stop),valid),Miss.absent(s,44,{==},valid,comma),Evidence.octets(s,valid),
      Route.object_close_bad(Scan.first(bytes),U32.add(White.after(pre,i),1),all,up,Miss.absent(s,125,{==},valid,end))))

def text_reject(+s: String,+o: U32,+f: Nat,+v: J.Val,+m: Map<&2,J.Val>,+k: String,+up: List<&2,J.Fr>,room: N.le(2n+String.length(s),f),
    bad: Fail.Failure<P.Step<J.Val,J.Fr>,J.next(J.FObj{m,k},v,P.Cur{s,o,String.length(s)})>) ->
    {Driver.after(f,P.Cur{s,o,String.length(s)},v,J.FObj{m,k} <> up) == None{} : Maybe<&2,J.Val>}:
  Fail.Failed{at,msg,form} = bad
  +c : P.Cur = P.Cur{s,o,String.length(s)}
  %Equal.sym(Nat,f,2n+Nat.sub(f,2n),ArrayRoute.fuel_two(String.length(s),f,room)) : {Driver.after(_,c,v,J.FObj{m,k} <> up) == None{} : Maybe<&2,J.Val>}
  Driver.after_fail(Nat.sub(f,2n),c,v,J.FObj{m,k},at,msg,up,form)

def reject(+p: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,
    +rv: V.Value,+v: J.Val,+fields: List<&2,V.Field>,+map: Map<&2,J.Val>,+key: V.Name,+k: String,+up: State.Frames,
    +proj: {Project.value(V.emit(rv,True{})) == v : J.Val},+items: {Projection.reversed(State.reverse_fields(fields),Map.new(&2,J.Val)) == map : Map<&2,J.Val>},
    +name: {Encoding.utf8.decode(V.name(key)) == k : String},+dom: Domain.Text(p ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ s)),lim),
    +cur: Scan.Cur(Wire.bytes(p ++ s),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(2n+String.length(p ++ s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(p ++ s))),pf),+depth: N.le(1n+State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+stop: Suffix.nonspace(s),commas: Copy.Dup(Punct.Missing<44,s>),ends: Copy.Dup(Punct.Missing<125,s>)) ->
    Replay.Step(String.length(p ++ s),State.State{p ++ s,o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},State.ObjectFrame{fields,map,key,k,items,name,up},
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (ca,cb) = commas
  (ea,eb) = ends
  +src = p ++ s
  +valid = Suffix.valid_tail(p,s,Replay.domain_scalars(src,lim,dom))
  +d = U32.add(State.depth(up),1)
  -sb : Ref.Sb = Ref.BAfter{V.emit(rv,True{}),i,Ref.OKey{State.reverse_fields(fields),V.name(key)} <> State.packed_stack(up)}
  +paid = End.fuel_packed(Scan.len(Wire.bytes(src)),pf,pr)
  Driver.Rejected{(%Equal.sym(Nat,pf,3n+Nat.sub(pf,3n),paid) : {Space.run(_,g,t,n,sb,d) == None{} : Maybe<&1,Ref.Val>};
      packed_reject(p,s,1n+Nat.sub(pf,3n),g,t,n,i,d,V.emit(rv,True{}),State.reverse_fields(fields),V.name(key),State.packed_stack(up),white,room,cur,valid,stop,cb,eb)),
    text_reject(src,o,sf,v,map,k,State.string_stack(up),sr,Text.object(p,s,o,String.length(src),map,k,v,Space.chars_ok(p,white),Suffix.string_stop(s,stop),ca,ea))}

def decide(+r: Nat,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,
    +rv: V.Value,+v: J.Val,+fields: List<&2,V.Field>,+map: Map<&2,J.Val>,+key: V.Name,+k: String,+up: State.Frames,
    +proj: {Project.value(V.emit(rv,True{})) == v : J.Val},+items: {Projection.reversed(State.reverse_fields(fields),Map.new(&2,J.Val)) == map : Map<&2,J.Val>},
    +name: {Encoding.utf8.decode(V.name(key)) == k : String},+dom: Domain.Text(s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(s)),lim),
    +cur: Scan.Cur(Wire.bytes(s),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(2n+r,sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(s))),pf),+depth: N.le(1n+State.level(up),U32.to_nat(i)),
    +sz: {String.length(s) == r : Nat},view: Syntax.Delimiter<125,s>) ->
    Replay.Step(r,State.State{s,o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},State.ObjectFrame{fields,map,key,k,items,name,up},
      sz,Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  match view:
    case Syntax.More{+w,+tail,form,white}:
      +ws = Evidence.white(w,white)
      Shape.apply(s,w ++ SCon{Chr{44},tail},r,State.After{rv,v,proj},State.ObjectFrame{fields,map,key,k,items,name,up},o,i,t,n,lim,g,sf,pf,form,sz,dom,fit,cur,cap,size,room,sr,pr,depth,
        +td => +tf => +tc => +ts => +tp => More.more(w,tail,o,i,t,n,lim,g,sf,pf,rv,v,fields,map,key,k,up,proj,items,name,td,tf,tc,cap,size,room,ts,tp,depth,ws))
    case Syntax.EndContainer{+w,+tail,form,white}:
      +ws = Evidence.white(w,white)
      Shape.apply(s,w ++ SCon{Chr{125},tail},r,State.After{rv,v,proj},State.ObjectFrame{fields,map,key,k,items,name,up},o,i,t,n,lim,g,sf,pf,form,sz,dom,fit,cur,cap,size,room,sr,pr,depth,
        +td => +tf => +tc => +ts => +tp => Close.close(w,tail,o,i,t,n,lim,g,sf,pf,rv,v,fields,map,key,k,up,proj,items,name,td,tf,tc,cap,size,room,ts,tp,depth,ws))
    case Syntax.Invalid{+w,+tail,form,white,stop,comma,end}:
      +ws = Evidence.white(w,white)
      Shape.apply(s,w ++ tail,r,State.After{rv,v,proj},State.ObjectFrame{fields,map,key,k,items,name,up},o,i,t,n,lim,g,sf,pf,form,sz,dom,fit,cur,cap,size,room,sr,pr,depth,
        +td => +tf => +tc => +ts => +tp => reject(w,tail,o,i,t,n,lim,g,sf,pf,rv,v,fields,map,key,k,up,proj,items,name,td,tf,tc,cap,size,room,ts,tp,depth,ws,stop,Evidence.duplicate(44,tail,comma),Evidence.duplicate(125,tail,end)))
