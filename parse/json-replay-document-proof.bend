import Base
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-parser-context-proof.bend as State
import ./json-recursive-driver-proof.bend as Driver
import ./json-replay-root-transition-proof.bend as Replay
import ./json-replay-entry-proof.bend as Entry
import ./json-recursive-budget-proof.bend as Budget
import ./json-key-transition-proof.bend as Input
import ./json-replay-shape-proof.bend as Shape
import ./json-replay-value-lead-proof.bend as Lead
import ./json-replay-value-reject-proof.bend as Bad
import ./json-replay-quote-route-proof.bend as Quote
import ./json-replay-container-route-proof.bend as Container
import ./json-replay-keyword-route-proof.bend as Word
import ./json-replay-number-route-proof.bend as Number
import ./json-replay-array-route-proof.bend as Array
import ./json-replay-object-route-proof.bend as Object
import ./json-number-input-proof.bend as Numeric
import ./json-keyword-rejection-proof.bend as Keyword
import ./json-quote-recognize-proof.bend as Quoted
import ./json-prefix-proof.bend as Prefix
import ./json-container-delimiter-syntax-proof.bend as Separator
import ./json-container-punctuation-proof.bend as Punct
import ./json-whitespace-split-proof.bend as White
import ./json-container-evidence-proof.bend as Evidence
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../json/parser-proof.bend as K
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def leader(+w: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(w ++ s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(w ++ s)),lim),+cur: Scan.Cur(Wire.bytes(w ++ s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(1n+String.length(w ++ s),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(w ++ s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),stop: Suffix.nonspace(s),view: Lead.Leader<s>) ->
    Replay.Step(String.length(w ++ s),State.State{w ++ s,o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  match view:
    case Lead.Quote{+tail,form}:
      +src = w ++ s
      +raw : String = SCon{Chr{34},tail}
      Shape.apply(src,w ++ raw,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,Equal.cong(String,String,x => w ++ x,s,raw,form),{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +a => +b => +c => +d => +e => Quote.decide(w,tail,o,i,t,n,lim,g,sf,pf,up,a,b,c,cap,size,room,d,e,depth,white,Quoted.recognize(tail)))
    case Lead.Array{+tail,form}:
      +src = w ++ s
      +raw : String = SCon{Chr{91},tail}
      Shape.apply(src,w ++ raw,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,Equal.cong(String,String,x => w ++ x,s,raw,form),{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +a => +b => +c => +d => +e => Container.decide(False{},w,tail,o,i,t,n,lim,g,sf,pf,up,a,b,c,cap,size,room,d,e,depth,white,Punct.expect(93,tail)))
    case Lead.Object{+tail,form}:
      +src = w ++ s
      +raw : String = SCon{Chr{123},tail}
      Shape.apply(src,w ++ raw,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,Equal.cong(String,String,x => w ++ x,s,raw,form),{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +a => +b => +c => +d => +e => Container.decide(True{},w,tail,o,i,t,n,lim,g,sf,pf,up,a,b,c,cap,size,room,d,e,depth,white,Punct.expect(125,tail)))
    case Lead.Word{+lit,+tail,form}:
      +src = w ++ s
      +raw = Keyword.headed(lit,tail)
      Shape.apply(src,w ++ raw,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,Equal.cong(String,String,x => w ++ x,s,raw,form),{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +a => +b => +c => +d => +e => Word.decide(w,lit,tail,o,i,t,n,lim,g,sf,pf,up,a,b,c,cap,size,room,d,e,depth,white,Prefix.prefix(K.literal.text(lit),raw)))
    case Lead.Numeric{yes}:
      Number.decide(w,s,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,yes,Numeric.number(s))
    case Lead.Invalid{kind,minus,digit}:
      Bad.neither(w,s,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,stop,kind,minus,digit)

def value(+rank: Nat,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +length: {String.length(s) == rank : Nat},+dom: Domain.Text(s,lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(s)),lim),+cur: Scan.Cur(Wire.bytes(s),t,n,i),
    +cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +sr: N.le(1n+rank,sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(s))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),split: White.Split<s>) ->
    Replay.Step(rank,State.State{s,o,i,t,n,lim,g,sf,pf,State.Value{},up,length,Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  White.Split{+w,+r,form,white,stop} = split
  Shape.apply(s,w ++ r,rank,State.Value{},up,o,i,t,n,lim,g,sf,pf,form,length,dom,fit,cur,cap,size,room,sr,pr,depth,
    +a => +b => +c => +d => +e => leader(w,r,o,i,t,n,lim,g,sf,pf,up,a,b,c,cap,size,room,d,e,depth,Evidence.white(w,white),Suffix.stop_data(r,stop),Lead.read(r)))

def step(+rank: Nat,at: State.State<rank>) -> Replay.Step(rank,at):
  match at:
    case State.State{+s,+o,+i,+t,+n,+lim,+g,+sf,+pf,State.Value{},+up,+length,Input.SourceAt{+dom,+fit,+cur},+cap,+size,+room,+sr,+pr,+depth}:
      value(rank,s,o,i,t,n,lim,g,sf,pf,up,length,dom,fit,cur,cap,size,room,sr,pr,depth,White.split(s))
    case State.State{+s,+o,+i,+t,+n,+lim,+g,+sf,+pf,State.After{+rv,+v,+proj},State.Top{},+length,Input.SourceAt{+dom,+fit,+cur},+cap,+size,+room,+sr,+pr,+depth}:
      Replay.finish(rank,s,o,i,t,n,lim,g,sf,pf,rv,v,proj,length,dom,fit,cur,cap,size,room,sr,pr,depth)
    case State.State{+s,+o,+i,+t,+n,+lim,+g,+sf,+pf,State.After{+rv,+v,+proj},State.ArrayFrame{+xs,+texts,+items,+up},+length,Input.SourceAt{+dom,+fit,+cur},+cap,+size,+room,+sr,+pr,+depth}:
      Array.decide(rank,s,o,i,t,n,lim,g,sf,pf,rv,v,xs,texts,up,proj,items,dom,fit,cur,cap,size,room,sr,pr,depth,length,Separator.read(93,s))
    case State.State{+s,+o,+i,+t,+n,+lim,+g,+sf,+pf,State.After{+rv,+v,+proj},State.ObjectFrame{+fields,+map,+key,+k,+items,+name,+up},+length,Input.SourceAt{+dom,+fit,+cur},+cap,+size,+room,+sr,+pr,+depth}:
      Object.decide(rank,s,o,i,t,n,lim,g,sf,pf,rv,v,fields,map,key,k,up,proj,items,name,dom,fit,cur,cap,size,room,sr,pr,depth,length,Separator.read(125,s))

def document(+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+scalar: Utf8.scalars(s),+fits: N.lt(Nat.add(String.length(Utf8.encode(s)),3n),lim)) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(s))) == J.parse(s) : Maybe<&2,J.Val>}:
  +rank = String.length(s)
  +start = Entry.start(s,lim,cap,scalar,fits)
  Driver.compare_next(Ref.parse.bytes(Ref.utf8(s)),State.packed(rank,start),J.parse(s),State.text(rank,start),
    Entry.packed(s,lim,cap,scalar,fits),Equal.sym(Maybe<&2,J.Val>,State.text(rank,start),J.parse(s),Entry.text(s,lim,cap,scalar,fits)),
    Driver.replay(~Replay.Family,~State.packed,~State.text,~step,1n+rank,rank,start,N.lt_succ_self(rank)))
