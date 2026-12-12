import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-parser-context-proof.bend as State
import ./json-replay-root-transition-proof.bend as Replay
import ./json-recursive-budget-proof.bend as Budget
import ./json-replay-value-reject-proof.bend as Failed
import ./json-key-transition-proof.bend as Input
import ./json-quote-grammar-copy-proof.bend as Copy
import ./json-quote-derived-agreement-proof.bend as Agreement
import ./json-quote-string-document-reject-proof.bend as StringFail
import ./json-quote-string-reject-proof.bend as BadText
import ./json-quote-string-failure-proof.bend as Failure
import ./json-quote-packed-reject-proof.bend as BadPacked
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-number-minus-document-proof.bend as Minus
import ./json-number-string-proof.bend as Text
import ./json-leaf-proof.bend as Leaf
import ./json-token-proof.bend as Token
import ../encoding/utf8-spec.bend as Utf8
import ../json/hub/value-lead-proof.bend as Lead
import ../json/number-scan-proof.bend as Config
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def as_failure(~A: Data,+r: P.Res<A>,bad: Minus.Failed<A,r>) -> Failure.Failure<A,r>:
  Minus.Failed{+off,+msg,eq} = bad
  Failure.Failed{off,msg,eq}

def text(+w: String,+s: String,+at: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),white: Token.All(~J.is_ws,w),
    fit: N.lt(Nat.add(U32.to_nat(at),String.length(Agreement.source(w,s))),lim),path: Read.BadPath<s>) ->
    Failure.Failure<P.Step<J.Val,J.Fr>,J.open(P.Cur{Agreement.source(w,s),at,String.length(Agreement.source(w,s))})>:
  +raw : String = SCon{Chr{34},s}
  +src = Agreement.source(w,s)
  +n = String.length(src)
  +c : P.Cur = P.Cur{src,at,n}
  +d = Token.advance(w,raw,at,n)
  +o = P.off(d)
  +k = P.fuel(d)
  +placed = Text.place(raw,d)
  +ws = Equal.trans(P.Res<String>,J.ws(c),P.Ok{w,d},P.Ok{w,placed},Token.scan(~J.is_ws,w,raw,at,n,white,{==}),
    Equal.cong(P.Cur,P.Res<String>,p => P.Ok{w,p},d,placed,Text.at_tail(w,raw,at,n)))
  +post = Text.fit_after(w,raw,at,n,lim,cap,fit)
  +j = U32.add(o,1)
  +len = String.length(s)
  +room : N.lt(Nat.add(len,U32.to_nat(j)),lim) = (%N.add_comm(U32.to_nat(j),len) : N.lt(_,lim); Text.tail_room(o,len,lim,cap,post))
  as_failure(~P.Step<J.Val,J.Fr>,J.open(c),Minus.open_at(c,w,placed,o,ws,Leaf.arr_miss(34,s,o,k,{==}),Leaf.obj_miss(34,s,o,k,{==}),
    StringFail.leaf(s,o,k,BadText.quoted(s,o,k,lim,cap,room,path))))

def packed(+w: String,+s: String,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+room: N.le(U32.to_nat(n),g),valid: Utf8.scalars(s),
    cur: Scan.Cur(Wire.bytes(Agreement.source(w,s)),t,n,i),path: Read.BadPath<s>) ->
    {Space.run(1n+f,g,t,n,Ref.BValue{i,up},d) == None{} : Maybe<&1,Ref.Val>}:
  +raw : String = SCon{Chr{34},s}
  +p = Domain.codes(w)
  +xs = Wire.bytes(s)
  +wire : List<&2,U32> = 34 <> xs
  +j = Offset.advance(Scan.len(p),i)
  +k = U32.add(j,1)
  -init = Ref.w.new()
  +whole : Scan.Cur(List.append(&2,U32,p,wire),t,n,i) = (%Space.codes(w,raw,Space.chars_ok(w,white)) : Scan.Cur(_,t,n,i); cur)
  +rest = Suffix.cursor_after(p,wire,t,n,i,whole)
  +inside = Scan.cur.next(34,xs,t,n,j,rest)
  -a = Space.run(1n+f,g,t,n,Ref.BValue{i,up},d)
  -b = Space.run(1n+f,g,t,n,Ref.BValue{j,up},d)
  -c = Space.run(f,g,t,n,Ref.BEsc{k,init,False{},up},d)
  +start_eq = Space.packed_value(p,wire,t,n,g,f,i,j,up,d,whole,Space.bytes_ok(w,Space.chars_ok(w,white)),
    Suffix.run_room(p,wire,t,n,i,g,whole,room),{==},Scan.cur.len(wire,t,n,j,rest))
  +open_eq = Lead.value.step(Config.Loose{},f,g,t,n,j,wire,up,d,Ref.BEsc{k,init,False{},up},rest,{==},{==})
  +reject = BadPacked.replay(1n+String.length(s),s,path,f,Nil{},g,t,n,k,init,False{},up,d,inside,Unit{},room,valid,N.lt_succ_self(String.length(s)))
  Equal.trans(Maybe<&1,Ref.Val>,a,b,None{},start_eq,Equal.trans(Maybe<&1,Ref.Val>,b,c,None{},open_eq,reject))

def reject(+w: String,+s: String,+o: U32,+i: U32,+t: Tree.Tree<U32>,+n: U32,+lim: Nat,+g: Nat,+sf: Nat,+pf: Nat,+up: State.Frames,
    +dom: Domain.Text(Agreement.source(w,s),lim),+fit: N.lt(Nat.add(U32.to_nat(o),String.length(Agreement.source(w,s))),lim),
    +cur: Scan.Cur(Wire.bytes(Agreement.source(w,s)),t,n,i),+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),
    +room: N.le(U32.to_nat(n),g),+sr: N.le(1n+String.length(Agreement.source(w,s)),sf),+pr: N.le(Budget.budget(Scan.len(Wire.bytes(Agreement.source(w,s)))),pf),
    +depth: N.le(State.level(up),U32.to_nat(i)),+white: Scan.Oks(~J.is_ws,Domain.codes(w)),paths: Copy.Dup(Read.BadPath<s>)) ->
    Replay.Step(String.length(Agreement.source(w,s)),State.State{Agreement.source(w,s),o,i,t,n,lim,g,sf,pf,State.Value{},up,
      {==},Input.SourceAt{dom,fit,cur},cap,size,room,sr,pr,depth}):
  (str,bytes) = paths
  +raw : String = SCon{Chr{34},s}
  +src = Agreement.source(w,s)
  +scalar = Wire.scalar_tail(34,s,Suffix.valid_tail(w,raw,Replay.domain_scalars(src,lim,dom)))
  Failed.from_failure(src,o,i,t,n,lim,g,sf,pf,up,dom,fit,cur,cap,size,room,sr,pr,depth,
    (text(w,s,o,lim,cap,Space.chars_ok(w,white),fit,str),
      packed(w,s,2n+Nat.sub(pf,3n),g,t,n,i,State.depth(up),State.packed_stack(up),white,room,scalar,cur,bytes)))
