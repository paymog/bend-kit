import Base
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-replay-shape-proof.bend as Shape
import ./json-recursive-budget-proof.bend as Budget
import ./json-key-transition-proof.bend as Input
import ./json-replay-delimiter-proof.bend as Mark
import ./json-replay-container-pair-proof.bend as Pair
import ./json-replay-array-open-proof.bend as Arr
import ./json-replay-object-open-proof.bend as Obj
import ./json-replay-empty-container-proof.bend as Empty
import ./json-replay-wrong-closer-proof.bend as Wrong
import ./json-replay-wrong-text-proof.bend as Reject
import ./json-container-punctuation-proof.bend as Punct
import ./json-container-evidence-proof.bend as Evidence
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../bytes/append-proof.bend as Word
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Opposite<-c: U32,-s: String> is Type:
  Hit{tail: String,form: {s == SCon{Chr{c},tail} : String}}
  Miss{why: Punct.Missing<c,s>}

def pick(hit: Bool,+c: U32,+h: U32,+s: String,test: {U32.is_eq(h,c) == hit : Bool}) -> Opposite<c,SCon{Chr{h},s}>:
  match hit:
    case True{}: Hit{s,Equal.cong(U32,String,x => SCon{Chr{x},s},h,c,Word.u32_eq_true(h,c,test))}
    case False{}: Miss{Punct.Wrong{h,s,{==},test}}

def other(s: String,+c: U32) -> Opposite<c,s>:
  match s:
    case SNil{}: Miss{Punct.End{{==}}}
    case SCon{Chr{+h},+tail}: pick(U32.is_eq(h,c),c,h,tail,{==})

def nonempty(obj: Bool,+p: String,+q: String,+r: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Mark.source(p,Empty.opener(obj),q ++ r),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,Empty.opener(obj),q ++ r))),lim),
    +cur: Scan.Cur(Wire.bytes(Mark.source(p,Empty.opener(obj),q ++ r)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Mark.source(p,Empty.opener(obj),q ++ r)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,Empty.opener(obj),q ++ r)))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),stop: Suffix.nonspace(r),
    same: Punct.Missing<Empty.closer(obj),r>,opposite: Punct.Missing<Wrong.wrong(obj),r>) ->
    Replay.Step(String.length(Mark.source(p,Empty.opener(obj),q ++ r)),State.State{Mark.source(p,Empty.opener(obj),q ++ r),o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  match obj:
    case False{}: Arr.opened(p,q,r,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,post,stop,same,opposite)
    case True{}: Obj.opened(p,q,r,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,post,stop,opposite,same)

def opener_eq(obj: Bool) -> {Empty.opener(obj) == Wrong.opening(obj) : U32}:
  match obj:
    case False{}: {==}
    case True{}: {==}

def wrong_entry(+p: String,+q: String,+obj: Bool,+body: String,+r: String,+tail: String,
    prefix: {body == q ++ r : String},close: {r == SCon{Chr{Wrong.wrong(obj)},tail} : String}) ->
    {Mark.source(p,Empty.opener(obj),body) == Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),tail) : String}:
  +a = Empty.opener(obj)
  +b = Wrong.opening(obj)
  +k = Wrong.wrong(obj)
  +m = q ++ r
  +s : String = q ++ SCon{Chr{k},tail}
  +whole = Mark.source(p,a,body)
  +through = Equal.trans(String,body,m,s,prefix,Equal.cong(String,String,x => q ++ x,r,SCon{Chr{k},tail},close))
  Equal.trans(String,whole,Mark.source(p,a,s),Mark.source(p,b,s),Equal.cong(String,String,x => Mark.source(p,a,x),body,s,through),
    Equal.cong(U32,String,x => Mark.source(p,x,s),a,b,opener_eq(obj)))

def after_miss(+obj: Bool,+p: String,+q: String,+s: String,+r: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Mark.source(p,Empty.opener(obj),s),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,Empty.opener(obj),s))),lim),
    +cur: Scan.Cur(Wire.bytes(Mark.source(p,Empty.opener(obj),s)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Mark.source(p,Empty.opener(obj),s)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,Empty.opener(obj),s)))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(p)),+post: Scan.Oks(~J.is_ws,Domain.codes(q)),stop: Suffix.nonspace(r),
    shape: {s == q ++ r : String},miss: Punct.Missing<Empty.closer(obj),r>,view: Opposite<Wrong.wrong(obj),r>) ->
    Replay.Step(String.length(Mark.source(p,Empty.opener(obj),s)),State.State{Mark.source(p,Empty.opener(obj),s),o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  match view:
    case Hit{+tail,form}:
      +src = Mark.source(p,Empty.opener(obj),s)
      +full = Pair.source(p,q,Wrong.opening(obj),Wrong.wrong(obj),tail)
      Shape.apply(src,full,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,wrong_entry(p,q,obj,s,r,tail,shape,form),{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +nd => +nf => +nc => +ns => +np => Reject.reject(obj,p,q,tail,o,i,t,n,lim,g,sf,pf,up,nd,nf,nc,cap,size,room,ns,np,depth,white,post))
    case Miss{opposite}:
      +a = Empty.opener(obj)
      +src = Mark.source(p,a,s)
      +full = Mark.source(p,a,q ++ r)
      +eq = Equal.cong(String,String,x => Mark.source(p,a,x),s,q ++ r,shape)
      Shape.apply(src,full,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,eq,{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +nd => +nf => +nc => +ns => +np => nonempty(obj,p,q,r,o,i,t,n,lim,g,sf,pf,up,nd,nf,nc,cap,size,room,ns,np,depth,white,post,stop,miss,opposite))

def decide(+obj: Bool,+p: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Mark.source(p,Empty.opener(obj),s),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Mark.source(p,Empty.opener(obj),s))),lim),
    +cur: Scan.Cur(Wire.bytes(Mark.source(p,Empty.opener(obj),s)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Mark.source(p,Empty.opener(obj),s)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Mark.source(p,Empty.opener(obj),s)))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(p)),view: Punct.Expect<Empty.closer(obj),s>) ->
    Replay.Step(String.length(Mark.source(p,Empty.opener(obj),s)),State.State{Mark.source(p,Empty.opener(obj),s),o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  match view:
    case Punct.Found{+q,+tail,form,post}:
      +a = Empty.opener(obj)
      +b = Empty.closer(obj)
      +src = Mark.source(p,a,s)
      +full = Pair.source(p,q,a,b,tail)
      +eq = Equal.cong(String,String,x => Mark.source(p,a,x),s,Mark.source(q,b,tail),form)
      +ws = Evidence.white(q,post)
      Shape.apply(src,full,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,eq,{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +nd => +nf => +nc => +ns => +np => Empty.empty(obj,p,q,tail,o,i,t,n,lim,g,sf,pf,up,nd,nf,nc,cap,size,room,ns,np,depth,white,ws))
    case Punct.Unfound{+q,+r,form,post,fence,miss}:
      after_miss(obj,p,q,s,r,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,Evidence.white(q,post),Suffix.stop_data(r,fence),form,miss,other(r,Wrong.wrong(obj)))
