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
import ./json-recursive-budget-proof.bend as Budget
import ./json-replay-values-proof.bend as V
import ./json-key-transition-proof.bend as Input
import ./json-container-projection-proof.bend as Projection
import ./json-container-delimiter-syntax-proof.bend as Syntax
import ./json-container-evidence-proof.bend as Evidence
import ./json-container-punctuation-proof.bend as Punct
import ./json-quote-string-failure-proof.bend as Fail
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-array-next-agreement-proof.bend as Local
import ./json-replay-array-proof.bend as More
import ./json-replay-array-close-proof.bend as Close
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-whitespace-proof.bend as Space
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fuel_two(+len: Nat,+f: Nat,room: N.le(2n+len,f)) -> {f == 2n+Nat.sub(f,2n) : Nat}:
  +start = N.le_trans(2n,2n+len,f,N.succ_le_succ(1n,1n+len,N.succ_le_succ(0n,len,N.zero_le(len))),room)
  Equal.sym(Nat,2n+Nat.sub(f,2n),f,N.add_sub_of_le(2n,f,start))

def failed_text(+s: String,+o: U32,+f: Nat,+v: J.Val,+vs: List<&2,J.Val>,+up: List<&2,J.Fr>,fuel: {f == 2n+Nat.sub(f,2n) : Nat},
    fail: Fail.Failure<P.Step<J.Val,J.Fr>,Local.next_text(vs,v,s,o)>) ->
    {Driver.after(f,P.Cur{s,o,String.length(s)},v,J.FArr{vs} <> up) == None{} : Maybe<&2,J.Val>}:
  Fail.Failed{at,msg,form} = fail
  %Equal.sym(Nat,f,2n+Nat.sub(f,2n),fuel) : {Driver.after(_,P.Cur{s,o,String.length(s)},v,J.FArr{vs} <> up) == None{} : Maybe<&2,J.Val>}
  Driver.after_fail(Nat.sub(f,2n),P.Cur{s,o,String.length(s)},v,J.FArr{vs},at,msg,up,form)

def reject_at(+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,
    +rv: V.Value,+v: J.Val,+xs: List<&2,V.Value>,+texts: List<&2,J.Val>,+up: State.Frames,
    +proj: {Project.value(V.emit(rv,True{})) == v : J.Val},+items: {Projection.items(State.reverse_items(xs)) == texts : List<&2,J.Val>},
    +dom: Domain.Text(s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(s)),lim),+cur: Scan.Cur(Wire.bytes(s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(2n+String.length(s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(s))),pf),+depth: N.le(1n+State.level(up),U32.to_nat(i)),
    failure: Fail.Failure<P.Step<J.Val,J.Fr>,Local.next_text(texts,v,s,o)> &
      {Local.next_bytes(1n+Nat.sub(pf,3n),g,t,n,i,U32.add(State.depth(up),1),V.emit(rv,True{}),State.reverse_items(xs),State.packed_stack(up)) == None{} : Maybe<&1,Ref.Val>}) ->
    Replay.Step(String.length(s),State.State{s,o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},State.ArrayFrame{xs,texts,items,up},
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (str,bytes) = failure
  +d = U32.add(State.depth(up),1)
  -st : Ref.Sb = Ref.BAfter{V.emit(rv,True{}),i,Ref.OArr{State.reverse_items(xs)} <> State.packed_stack(up)}
  +paid = End.fuel_packed(Scan.len(Wire.bytes(s)),pf,pr)
  Driver.Rejected{(%Equal.sym(Nat,pf,3n+Nat.sub(pf,3n),paid) : {Space.run(_,g,t,n,st,d) == None{} : Maybe<&1,Ref.Val>}; bytes),
    failed_text(s,o,sf,v,texts,State.string_stack(up),fuel_two(String.length(s),sf,sr),str)}

def reject(+p: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,
    +rv: V.Value,+v: J.Val,+xs: List<&2,V.Value>,+texts: List<&2,J.Val>,+up: State.Frames,
    +proj: {Project.value(V.emit(rv,True{})) == v : J.Val},+items: {Projection.items(State.reverse_items(xs)) == texts : List<&2,J.Val>},
    +dom: Domain.Text(p ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ s)),lim),+cur: Scan.Cur(Wire.bytes(p ++ s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(2n+String.length(p ++ s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(p ++ s))),pf),+depth: N.le(1n+State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),stop: Suffix.nonspace(s),comma: Punct.Missing<44,s>,end: Punct.Missing<93,s>) ->
    Replay.Step(String.length(p ++ s),State.State{p ++ s,o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},State.ArrayFrame{xs,texts,items,up},
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  +valid = Suffix.valid_tail(p,s,Replay.domain_scalars(p ++ s,lim,dom))
  reject_at(p ++ s,o,i,t,n,lim,g,sf,pf,rv,v,xs,texts,up,proj,items,dom,fit,cur,cap,size,room,sr,pr,depth,
    Local.reject(p,s,o,texts,v,1n+Nat.sub(pf,3n),g,t,n,i,U32.add(State.depth(up),1),V.emit(rv,True{}),State.reverse_items(xs),State.packed_stack(up),
      white,room,cur,valid,stop,Evidence.duplicate(44,s,comma),Evidence.duplicate(93,s,end)))

def decide(+r: Nat,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,
    +rv: V.Value,+v: J.Val,+xs: List<&2,V.Value>,+texts: List<&2,J.Val>,+up: State.Frames,
    +proj: {Project.value(V.emit(rv,True{})) == v : J.Val},+items: {Projection.items(State.reverse_items(xs)) == texts : List<&2,J.Val>},
    +dom: Domain.Text(s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(s)),lim),+cur: Scan.Cur(Wire.bytes(s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(2n+r,sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(s))),pf),+depth: N.le(1n+State.level(up),U32.to_nat(i)),
    +sz: {String.length(s) == r : Nat},view: Syntax.Delimiter<93,s>) ->
    Replay.Step(r,State.State{s,o,i,t,n,lim,g,sf,pf,State.After{rv,v,proj},State.ArrayFrame{xs,texts,items,up},
      sz,Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  match view:
    case Syntax.More{+w,+tail,form,white}:
      +ws = Evidence.white(w,white)
      Shape.apply(s,w ++ SCon{Chr{44},tail},r,State.After{rv,v,proj},State.ArrayFrame{xs,texts,items,up},o,i,t,n,lim,g,sf,pf,form,sz,dom,fit,cur,cap,size,room,sr,pr,depth,
        +td => +tf => +tc => +ts => +tp => More.more(w,tail,o,i,t,n,lim,g,sf,pf,rv,v,xs,texts,up,proj,items,td,tf,tc,cap,size,room,ts,tp,depth,ws))
    case Syntax.EndContainer{+w,+tail,form,white}:
      +ws = Evidence.white(w,white)
      Shape.apply(s,w ++ SCon{Chr{93},tail},r,State.After{rv,v,proj},State.ArrayFrame{xs,texts,items,up},o,i,t,n,lim,g,sf,pf,form,sz,dom,fit,cur,cap,size,room,sr,pr,depth,
        +td => +tf => +tc => +ts => +tp => Close.close(w,tail,o,i,t,n,lim,g,sf,pf,rv,v,xs,texts,up,proj,items,td,tf,tc,cap,size,room,ts,tp,depth,ws))
    case Syntax.Invalid{+w,+tail,form,white,stop,comma,end}:
      +ws = Evidence.white(w,white)
      Shape.apply(s,w ++ tail,r,State.After{rv,v,proj},State.ArrayFrame{xs,texts,items,up},o,i,t,n,lim,g,sf,pf,form,sz,dom,fit,cur,cap,size,room,sr,pr,depth,
        +td => +tf => +tc => +ts => +tp => reject(w,tail,o,i,t,n,lim,g,sf,pf,rv,v,xs,texts,up,proj,items,td,tf,tc,cap,size,room,ts,tp,depth,ws,stop,comma,end))
