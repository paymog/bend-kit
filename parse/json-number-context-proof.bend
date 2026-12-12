import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-token-proof.bend as Token
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-number-input-proof.bend as Syntax
import ./json-number-replay-proof.bend as Replay
import ./json-number-boundary-proof.bend as Boundary
import ./json-number-grammar-proof.bend as G
import ./json-number-string-proof.bend as Text
import ./json-number-document-proof.bend as Doc
import ./json-number-packed-proof.bend as Packed
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../json/hub/number-scan-proof.bend as Hub
import ../json/hub/value-scan-proof.bend as Value
import ../json/number-scan-proof.bend as Config
import ../json/scan-proof.bend as Scan
import ../json/value-model.bend as Model
import ../encoding/utf8-spec.bend as Utf8
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def source(+w: String,+neg: Bool,+z: G.Integer,+f: G.Fraction,+e: G.Exponent,+s: String) -> String:
  w ++ (Text.number_text(neg,z,f,e) ++ s)

def text_end(+w: String,+neg: Bool,+z: G.Integer,+f: G.Fraction,+e: G.Exponent,+s: String,+o: U32) -> P.Cur:
  +p = Text.number_text(neg,z,f,e)
  +text = p ++ s
  Token.advance(p,s,P.off(Token.advance(w,text,o,String.length(w ++ text))),P.fuel(Token.advance(w,text,o,String.length(w ++ text))))

def text_start(+w: String,+word: String,+s: String,+o: U32) -> P.Cur:
  Text.place(word ++ s,Token.advance(w,word ++ s,o,String.length(w ++ (word ++ s))))

def open_leaf(+w: String,+neg: Bool,+z: G.Integer,+f: G.Fraction,+e: G.Exponent,+s: String,+o: U32,
    white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    read: {J.num(text_start(w,Text.number_text(neg,z,f,e),s,o)) == P.Ok{Text.number_text(neg,z,f,e),text_end(w,neg,z,f,e,s,o)} : P.Res<String>}) ->
    {J.open(P.Cur{source(w,neg,z,f,e,s),o,String.length(source(w,neg,z,f,e,s))}) ==
      P.Ok{P.Leaf{J.Num{Text.number_text(neg,z,f,e)}},text_end(w,neg,z,f,e,s,o)} : P.Res<P.Step<J.Val,J.Fr>>}:
  +word = Text.number_text(neg,z,f,e)
  +text = word ++ s
  +src = w ++ text
  +n = String.length(src)
  +c : P.Cur = P.Cur{src,o,n}
  +mid = Token.advance(w,text,o,n)
  +j = P.off(mid)
  +k = P.fuel(mid)
  +a : P.Cur = P.Cur{text,j,k}
  +mark = text_end(w,neg,z,f,e,s,o)
  +want : P.Res<P.Step<J.Val,J.Fr>> = P.Ok{P.Leaf{J.Num{word}},mark}
  +stop = Doc.number_stop(neg,z,f,e,s)
  +bare = Doc.open_number(neg,z,f,e,s,j,k,word,mark,read)
  +one = Space.string_open(w,text,o,n,Space.chars_ok(w,white),Suffix.string_stop(text,stop))
  +two = Space.string_open(SNil{},text,j,k,Unit{},Suffix.string_stop(text,stop))
  +place = Text.at_tail(w,text,o,n)
  Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(c),Space.string_body(mid),want,one,
    Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,Space.string_body(mid),Space.string_body(a),want,
      Equal.cong(P.Cur,P.Res<P.Step<J.Val,J.Fr>>,x => Space.string_body(x),mid,a,place),
      Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,Space.string_body(a),J.open(a),want,
        Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.open(a),Space.string_body(a),two),bare)))

def string(+w: String,+neg: Bool,+z: G.Integer,+f: G.Fraction,+e: G.Exponent,+s: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),fit: N.lt(Nat.add(U32.to_nat(o),String.length(source(w,neg,z,f,e,s))),lim),
    si: Syntax.int_stop(z,Text.fraction_text(f) ++ (Text.exponent_text(e) ++ s)),sf: Syntax.frac_stop(f,Text.exponent_text(e) ++ s),se: Syntax.exp_stop(e,s)) ->
    {J.open(P.Cur{source(w,neg,z,f,e,s),o,String.length(source(w,neg,z,f,e,s))}) ==
      P.Ok{P.Leaf{J.Num{Text.number_text(neg,z,f,e)}},text_end(w,neg,z,f,e,s,o)} : P.Res<P.Step<J.Val,J.Fr>>}:
  +p = Text.number_text(neg,z,f,e)
  +word = p ++ s
  +n = String.length(w ++ word)
  +mid = text_start(w,p,s,o)
  open_leaf(w,neg,z,f,e,s,o,white,Replay.good(neg,z,f,e,s,P.off(mid),P.fuel(mid),lim,cap,Text.fit_after(w,word,o,n,lim,cap,fit),si,sf,se))

def byte_end(+w: List<&2,U32>,+p: List<&2,U32>,+i: U32) -> U32:
  Offset.advance(Scan.len(p),Offset.advance(Scan.len(w),i))

def packed(+w: String,+neg: Bool,+z: G.Integer,+fr: G.Fraction,+ex: G.Exponent,+s: String,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,
    +i: U32,+d: U32,-up: List<&1,Ref.Open>,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+size: N.lt(Nat.add(U32.to_nat(n),3n),lim),+room: N.le(U32.to_nat(n),g),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+valid: Utf8.scalars(source(w,neg,z,fr,ex,s)),cur: Scan.Cur(Wire.bytes(source(w,neg,z,fr,ex,s)),t,n,i),
    si: Syntax.int_stop(z,Text.fraction_text(fr) ++ (Text.exponent_text(ex) ++ s)),sf: Syntax.frac_stop(fr,Text.exponent_text(ex) ++ s),se: Syntax.exp_stop(ex,s)) ->
    {Space.run(1n+Nat.add(Hub.steps(G.render(G.Number{neg,z,fr,ex}),0),f),g,t,n,Ref.BValue{i,up},d) ==
      Space.run(f,g,t,n,Ref.BAfter{Ref.Num{Model.pack(G.render(G.Number{neg,z,fr,ex}))},byte_end(Domain.codes(w),G.render(G.Number{neg,z,fr,ex}),i),up},d) : Maybe<&1,Ref.Val>}:
  +num : G.Number = G.Number{neg,z,fr,ex}
  +p = G.render(num)
  +pre = Domain.codes(w)
  +word = Text.number_text(neg,z,fr,ex)
  +next = word ++ s
  +tail = Wire.bytes(s)
  +raw = List.append(&2,U32,p,tail)
  +seq = List.append(&2,U32,pre,raw)
  +spelling = Text.same_text(neg,z,fr,ex)
  +ascii = G.ascii_number(num)
  +j = Offset.advance(Scan.len(pre),i)
  +k = byte_end(pre,p,i)
  +before = Nat.add(Hub.steps(p,0),f)
  +good = Suffix.valid_tail(w,next,valid)
  +rest = Suffix.valid_tail(word,s,good)
  +eq : {Wire.bytes(source(w,neg,z,fr,ex,s)) == seq : List<&2,U32>} =
    (%spelling : {Wire.bytes(w ++ (_ ++ s)) == seq : List<&2,U32>}; Doc.spell(w,p,s,white,ascii))
  +all : Scan.Cur(seq,t,n,i) = (%eq : Scan.Cur(_,t,n,i); cur)
  +mid = Suffix.cursor_after(pre,raw,t,n,i,all)
  +end = Suffix.cursor_after(p,tail,t,n,j,mid)
  +not_ws : {Ref.is_ws(Scan.first(raw)) == False{} : Bool} =
    (%Doc.ascii_prefix(p,s,ascii) : {Ref.is_ws(Scan.first(_)) == False{} : Bool}
     %Equal.sym(String,Model.byte.text(p),word,spelling) : {Ref.is_ws(Scan.first(Wire.bytes(_ ++ s))) == False{} : Bool}
     Suffix.wire_stop(next,Suffix.string_stop(next,Doc.number_stop(neg,z,fr,ex,s)),good))
  -start = Space.run(1n+before,g,t,n,Ref.BValue{i,up},d)
  -m = Space.run(1n+before,g,t,n,Ref.BValue{j,up},d)
  -out = Space.run(f,g,t,n,Ref.BAfter{Ref.Num{Model.pack(p)},k,up},d)
  Equal.trans(Maybe<&1,Ref.Val>,start,m,out,
    Space.packed_value(pre,raw,t,n,g,before,i,j,up,d,all,Space.bytes_ok(w,Space.chars_ok(w,white)),Suffix.run_room(pre,raw,t,n,i,g,all,room),not_ws,Scan.cur.len(raw,t,n,j,mid)),
    Value.num.leaf(Config.Loose{},p,tail,f,g,t,n,j,k,up,d,lim,cap,size,room,mid,Scan.cur.len(tail,t,n,k,end),G.valid(num),Packed.octets(p,ascii),
      Boundary.actual(ex,neg,z,fr,s,rest,si,sf,se)))
