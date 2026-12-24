import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-replay-value-reject-proof.bend as Failed
import ./json-replay-shape-proof.bend as Shape
import ./json-replay-keyword-proof.bend as Accept
import ./json-replay-keyword-cursor-proof.bend as Pos
import ./json-recursive-budget-proof.bend as Budget
import ./json-key-transition-proof.bend as Input
import ./json-keyword-rejection-proof.bend as Bad
import ./json-keyword-proof.bend as Root
import ./json-quote-string-failure-proof.bend as Fail
import ./json-number-string-proof.bend as Number
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-token-proof.bend as Token
import ./json-prefix-proof.bend as Prefix
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../json/parser-proof.bend as K
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def text_reject(+w: String,+lit: K.Literal,+tail: String,+o: U32,white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    miss: {String.starts_with(Bad.headed(lit,tail),K.literal.text(lit)) == False{} : Bool}) ->
    Fail.Failure<P.Step<J.Val,J.Fr>,J.open(P.Cur{w ++ Bad.headed(lit,tail),o,String.length(w ++ Bad.headed(lit,tail))})>:
  +s = Bad.headed(lit,tail)
  +n = String.length(w ++ s)
  +c : P.Cur = P.Cur{w ++ s,o,n}
  +d = Token.advance(w,s,o,n)
  +placed = Number.place(s,d)
  +j = P.off(d)
  +left = P.fuel(d)
  +ws = Equal.trans(P.Res<String>,J.ws(c),P.Ok{w,d},P.Ok{w,placed},Token.scan(~J.is_ws,w,s,o,n,Space.chars_ok(w,white),Bad.white_stop(lit,tail)),
    Equal.cong(P.Cur,P.Res<String>,p => P.Ok{w,p},d,placed,Number.at_tail(w,s,o,n)))
  Fail.Failed{j,Space.eof_want(),Bad.string_dispatch(lit,c,w,tail,j,left,ws,miss)}

def packed_reject(+w: String,+lit: K.Literal,+tail: String,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),valid: Utf8.scalars(Bad.headed(lit,tail)),
    cur: Scan.Cur(Wire.bytes(w ++ Bad.headed(lit,tail)),t,n,i),room: N.le(U32.to_nat(n),g),
    miss: {String.starts_with(Bad.headed(lit,tail),K.literal.text(lit)) == False{} : Bool}) ->
    {Space.run(1n+f,g,t,n,Ref.BValue{i,up},d) == None{} : Maybe<&1,Ref.Val>}:
  +s = Bad.headed(lit,tail)
  +p = Domain.codes(w)
  +xs = Wire.bytes(s)
  +j = Offset.advance(Scan.len(p),i)
  +whole : Scan.Cur(List.append(&2,U32,p,xs),t,n,i) = (%Space.codes(w,s,Space.chars_ok(w,white)) : Scan.Cur(_,t,n,i); cur)
  +rest = Suffix.cursor_after(p,xs,t,n,i,whole)
  +stop : {Ref.is_ws(Scan.first(xs)) == False{} : Bool} =
    (%Equal.sym(U32,Scan.first(xs),K.literal.first(lit),Bad.first(lit,tail)) : {Ref.is_ws(_) == False{} : Bool}; Bad.packed_stop(lit))
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+f,g,t,n,Ref.BValue{i,up},d),Space.run(1n+f,g,t,n,Ref.BValue{j,up},d),None{},
    Space.packed_value(p,xs,t,n,g,f,i,j,up,d,whole,Space.bytes_ok(w,Space.chars_ok(w,white)),
      Suffix.run_room(p,xs,t,n,i,g,whole,room),stop,Scan.cur.len(xs,t,n,j,rest)),
    Bad.packed_fail(lit,tail,t,n,j,f,g,up,d,valid,rest,miss))

def reject(+w: String,+lit: K.Literal,+tail: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(w ++ Bad.headed(lit,tail),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(w ++ Bad.headed(lit,tail))),lim),
    +cur: Scan.Cur(Wire.bytes(w ++ Bad.headed(lit,tail)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(w ++ Bad.headed(lit,tail)),sf),
    +pr: N.le(Budget.budget(Scan.len(Wire.bytes(w ++ Bad.headed(lit,tail)))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+miss: {String.starts_with(Bad.headed(lit,tail),K.literal.text(lit)) == False{} : Bool}) ->
    Replay.Step(String.length(w ++ Bad.headed(lit,tail)),State.State{w ++ Bad.headed(lit,tail),o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},
      Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  +s = Bad.headed(lit,tail)
  +src = w ++ s
  +valid = Suffix.valid_tail(w,s,Replay.domain_scalars(src,lim,dom))
  Failed.from_failure(src,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,
    (text_reject(w,lit,tail,o,white,miss),packed_reject(w,lit,tail,2n+Nat.sub(pf,3n),g,t,n,i,State.depth(up),State.packed_stack(up),white,valid,cur,room,miss)))

def decide(+w: String,+lit: K.Literal,+tail: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(w ++ Bad.headed(lit,tail),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(w ++ Bad.headed(lit,tail))),lim),
    +cur: Scan.Cur(Wire.bytes(w ++ Bad.headed(lit,tail)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(w ++ Bad.headed(lit,tail)),sf),
    +pr: N.le(Budget.budget(Scan.len(Wire.bytes(w ++ Bad.headed(lit,tail)))),pf),+depth: N.le(State.level(up),U32.to_nat(i)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),view: Prefix.Prefix<K.literal.text(lit),Bad.headed(lit,tail)>) ->
    Replay.Step(String.length(w ++ Bad.headed(lit,tail)),State.State{w ++ Bad.headed(lit,tail),o,i,t,n,lim,g,sf,pf,State.Value{},up,{==},
      Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  match view:
    case Prefix.Found{+s,form}:
      +src = w ++ Bad.headed(lit,tail)
      +p = Pos.head(w,lit)
      +wire = Root.source(w,lit,s)
      +eq = Equal.trans(String,src,wire,p ++ s,Equal.cong(String,String,x => w ++ x,Bad.headed(lit,tail),K.literal.text(lit) ++ s,form),
        Equal.sym(String,p ++ s,wire,Pos.split(w,lit,s)))
      Shape.apply(src,p ++ s,String.length(src),State.Value{},up,o,i,t,n,lim,g,sf,pf,eq,{==},dom,fit,cur,cap,size,room,sr,pr,depth,
        +nd => +nf => +nc => +ns => +np => Accept.accept(w,lit,s,o,i,t,n,lim,g,sf,pf,up,nd,nf,nc,cap,size,room,ns,np,depth,white))
    case Prefix.Missing{miss}:
      reject(w,lit,tail,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,white,miss)
