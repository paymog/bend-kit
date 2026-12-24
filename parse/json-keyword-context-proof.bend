import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-keyword-proof.bend as Root
import ./json-container-proof.bend as Cur
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-quoted-prefix-proof.bend as Bound
import ../json/parser-proof.bend as K
import ../json/hub/parser-proof.bend as HK
import ../json/value-scan-proof.bend as Model
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def finish(lit: K.Literal,+s: String) -> {Nat.sub(String.length(K.literal.text(lit) ++ s),String.length(K.literal.text(lit))) == String.length(s) : Nat}:
  match lit:
    case K.NullWord{}: N.sub_zero(String.length(s))
    case K.TrueWord{}: N.sub_zero(String.length(s))
    case K.FalseWord{}: N.sub_zero(String.length(s))

def text_at(+p: String,+lit: K.Literal,+s: String,+o: U32) -> P.Cur:
  Cur.at(p,K.literal.text(lit) ++ s,o,String.length(Root.source(p,lit,s)))

def text_end(+p: String,+lit: K.Literal,+s: String,+o: U32) -> P.Cur:
  P.Cur{s,U32.add(P.off(text_at(p,lit,s,o)),K.literal.size(lit)),String.length(s)}

def string(+p: String,+lit: K.Literal,+s: String,+o: U32,white: Scan.Oks(~J.is_ws,Domain.codes(p))) ->
    {J.open(P.Cur{Root.source(p,lit,s),o,String.length(Root.source(p,lit,s))}) ==
      P.Ok{P.Leaf{Project.value(HK.literal.value(lit))},text_end(p,lit,s,o)} : P.Res<P.Step<J.Val,J.Fr>>}:
  +src = Root.source(p,lit,s)
  +n = String.length(src)
  +pat = K.literal.text(lit)
  +c : P.Cur = P.Cur{src,o,n}
  +mid = text_at(p,lit,s,o)
  +i = P.off(mid)
  +j = U32.add(i,K.literal.size(lit))
  +left = P.fuel(mid)
  +k = String.length(pat)
  +v = Project.value(HK.literal.value(lit))
  +ws = Cur.space_run(p,pat ++ s,o,n,Space.chars_ok(p,white),Root.keyword_stop(lit,s))
  +remain : {left == String.length(pat ++ s) : Nat} = Bound.remaining(p,pat ++ s,o)
  +tail : {Nat.sub(left,k) == String.length(s) : Nat} = (%Equal.sym(Nat,left,String.length(pat ++ s),remain) : {Nat.sub(_,k) == String.length(s) : Nat}; finish(lit,s))
  Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(c),P.Ok{P.Leaf{v},P.Cur{s,j,Nat.sub(left,k)}},P.Ok{P.Leaf{v},text_end(p,lit,s,o)},
    Root.string_open(lit,c,p,s,i,left,ws),Equal.cong(Nat,P.Res<P.Step<J.Val,J.Fr>>,x => P.Ok{P.Leaf{v},P.Cur{s,j,x}},Nat.sub(left,k),String.length(s),tail))

def byte_end(+p: String,+lit: K.Literal,+i: U32) -> U32:
  Offset.advance(Scan.len(Model.lit.bytes(lit)),Offset.advance(Scan.len(Domain.codes(p)),i))

def packed(+p: String,+lit: K.Literal,+s: String,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),cap: N.le(U32.to_nat(n),g),cur: Scan.Cur(Wire.bytes(Root.source(p,lit,s)),t,n,i)) ->
    {Space.run(1n+f,g,t,n,Ref.BValue{i,up},d) == Space.run(f,g,t,n,Ref.BAfter{HK.literal.value(lit),byte_end(p,lit,i),up},d) : Maybe<&1,Ref.Val>}
      & Scan.Cur(Wire.bytes(s),t,n,byte_end(p,lit,i)):
  +pre = Domain.codes(p)
  +word = Model.lit.bytes(lit)
  +tail = Wire.bytes(s)
  +r = List.append(&2,U32,word,tail)
  +j = Offset.advance(Scan.len(pre),i)
  +k = byte_end(p,lit,i)
  +start : Scan.Cur(List.append(&2,U32,pre,r),t,n,i) = (%Root.wire_source(p,lit,s,Space.chars_ok(p,white)) : Scan.Cur(_,t,n,i); cur)
  +mid = Suffix.cursor_after(pre,r,t,n,i,start)
  +end = Suffix.cursor_after(word,tail,t,n,j,mid)
  (Root.packed_replay(pre,lit,tail,t,n,g,f,i,j,k,up,d,start,Space.bytes_ok(p,Space.chars_ok(p,white)),
    Suffix.run_room(pre,r,t,n,i,g,start,cap),Scan.cur.len(r,t,n,j,mid),Scan.cur.len(tail,t,n,k,end)),end)
