import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-root-proof.bend as Root
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-number-document-proof.bend as Document
import ./json-payload-proof.bend as Payload
import ./json-input-cursor-proof.bend as Input
import ./json-quoted-agreement-proof.bend as Quote
import ./json-quoted-prefix-proof.bend as StringSide
import ./json-packed-quoted-prefix-proof.bend as Packed
import ./json-packed-escape-grammar-proof.bend as Grammar
import ./json-packed-string-trace-proof.bend as Trace
import ./json-string-grammar-proof.bend as TextGrammar
import ../regex/utf8-input-proof.bend as Enc
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/encoding.bend as E
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as ListFacts

def cat(+a: List<&2,U32>,+b: List<&2,U32>) -> List<&2,U32>:
  List.append(&2,U32,a,b)

def ass(+p: List<&2,U32>,+q: List<&2,U32>,+r: List<&2,U32>) -> {cat(cat(p,q),r) == cat(p,cat(q,r)) : List<&2,U32>}:
  ListFacts.append_assoc(&2,U32,p,q,r)

def next_wire(+p: List<&2,U32>,+c: U32,+w: List<&2,U32>,+a: List<&2,U32>,+b: List<&2,U32>,+t: List<&2,U32>,
    e: {cat(a,t) == b : List<&2,U32>}) -> {cat(cat(p,c <> cat(w,a)),t) == cat(p,c <> cat(w,b)) : List<&2,U32>}:
  +inner : List<&2,U32> = c <> cat(w,a)
  %Equal.sym(List<&2,U32>,cat(cat(p,inner),t),cat(p,cat(inner,t)),ass(p,inner,t)) : {_ == cat(p,c <> cat(w,b)) : List<&2,U32>}
  %Equal.sym(List<&2,U32>,cat(cat(w,a),t),cat(w,cat(a,t)),ass(w,a,t)) : {cat(p,c <> _) == cat(p,c <> cat(w,b)) : List<&2,U32>}
  Equal.cong(List<&2,U32>,List<&2,U32>,x => cat(p,c <> cat(w,x)),cat(a,t),b,e)

def suffix(rs: List<&2,Trace.Run>,+plain: List<&2,U32>,+t: List<&2,U32>) ->
    {cat(Trace.wire(rs,plain,Nil{}),t) == Trace.wire(rs,plain,t) : List<&2,U32>}:
  match rs:
    case Nil{}: ass(plain,34 <> Nil{},t)
    case Con{Trace.Run{+p,+c,+w,v},+more}: next_wire(p,c,w,Trace.wire(more,plain,Nil{}),Trace.wire(more,plain,t),t,suffix(more,plain,t))

def codes(+xs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,+t: String,wire: Quote.WireParts(xs),ascii: Quote.RawAscii(xs,plain)) ->
    {Domain.codes(Utf8.encode(Quote.spelling(xs,plain) ++ t)) == 34 <> Trace.wire(Grammar.runs(xs),plain,Domain.codes(Utf8.encode(t))) : List<&2,U32>}:
  +p = Quote.spelling(xs,plain)
  +r = Domain.codes(Utf8.encode(t))
  +rs = Grammar.runs(xs)
  +wire0 = Trace.wire(rs,plain,Nil{})
  %Equal.sym(String,Utf8.encode(p ++ t),Utf8.encode(p) ++ Utf8.encode(t),Enc.encode.append(p,t)) :
    {Domain.codes(_) == 34 <> Trace.wire(rs,plain,r) : List<&2,U32>}
  %Equal.sym(List<&2,U32>,Domain.codes(Utf8.encode(p) ++ Utf8.encode(t)),cat(Domain.codes(Utf8.encode(p)),r),Quote.code_append(Utf8.encode(p),Utf8.encode(t))) :
    {_ == 34 <> Trace.wire(rs,plain,r) : List<&2,U32>}
  %Equal.sym(List<&2,U32>,Domain.codes(Utf8.encode(p)),34 <> wire0,Quote.input_codes(xs,plain,wire,ascii)) :
    {cat(_,r) == 34 <> Trace.wire(rs,plain,r) : List<&2,U32>}
  Equal.cong(List<&2,U32>,List<&2,U32>,q => 34 <> q,cat(wire0,r),Trace.wire(rs,plain,r),suffix(rs,plain,r))

def payload(+xs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    ascii: Quote.RawAscii(xs,plain),dom: Domain.Text(Quote.text(xs,plain),lim)) ->
    {Project.value(Packed.value(xs,plain)) == J.Str{Quote.text(xs,plain)} : J.Val}:
  +out = Quote.text(xs,plain)
  -acc = Ref.w.new()
  %Quote.writer(xs,plain,acc,ascii) : {J.Str{E.utf8.decode(Ref.w.done(_))} == J.Str{out} : J.Val}
  Equal.cong(String,J.Val,s => J.Str{s},E.utf8.decode(Ref.utf8(out)),out,Payload.readback(out,lim,cap,dom))

def document(+w: String,+xs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+input: Domain.Text(w ++ (Quote.spelling(xs,plain) ++ s),lim),
    output: Domain.Text(Quote.text(xs,plain),lim),wire: Quote.WireParts(xs),+ascii: Quote.RawAscii(xs,plain),
    chars_ok: TextGrammar.valid(Quote.pieces(xs,plain),SCon{Chr{34},s}),bytes_ok: Grammar.valid(xs,plain,Domain.codes(Utf8.encode(s)))) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(w ++ (Quote.spelling(xs,plain) ++ s)))) ==
      J.parse(w ++ (Quote.spelling(xs,plain) ++ s)) : Maybe<&2,J.Val>}:
  (+valid,+bound) = input
  +p = Quote.spelling(xs,plain)
  +r = p ++ s
  +src = w ++ r
  +wbytes = Domain.codes(w)
  +tail = Domain.codes(Utf8.encode(s))
  +runs = Grammar.runs(xs)
  +rest : List<&2,U32> = 34 <> Trace.wire(runs,plain,tail)
  +t = Input.tree(src)
  +n = Input.count(src)
  +i = Offset.advance(Scan.len(wbytes),0)
  +j = U32.add(i,1)
  +end = Trace.advance(runs,plain,j)
  +e = Equal.trans(List<&2,U32>,Domain.codes(Utf8.encode(src)),cat(wbytes,Domain.codes(Utf8.encode(r))),cat(wbytes,rest),
    Space.codes(w,r,Space.chars_ok(w,white)),Equal.cong(List<&2,U32>,List<&2,U32>,q => cat(wbytes,q),Domain.codes(Utf8.encode(r)),rest,codes(xs,plain,s,wire,ascii)))
  +cur : Scan.Cur(cat(wbytes,rest),t,n,0) = (%e : Scan.Cur(_,t,n,0); Input.cursor(src,lim,cap,input))
  +mid = Suffix.cursor_after(wbytes,rest,t,n,0,cur)
  +inside = Scan.cur.next(34,Trace.wire(runs,plain,tail),t,n,i,mid)
  +finished = Trace.finish_cursor(runs,plain,tail,t,n,j,inside)
  +left = StringSide.end(w,Quote.pieces(xs,plain),s)
  Document.join_document(src,s,P.off(left),P.fuel(left),Packed.reserve(runs,n),Space.fuel(n),t,n,end,Packed.value(xs,plain),J.Str{Quote.text(xs,plain)},
    finished,Space.enough(U32.to_nat(n)),Suffix.valid_tail(p,s,Suffix.valid_tail(w,r,valid)),Bytes.Bytes{n,Tree.reify(U32,t)},Input.bytes(src,lim,cap,input),
    Packed.replay(wbytes,xs,plain,tail,t,n,Space.bytes_ok(w,Space.chars_ok(w,white)),cur,bytes_ok),payload(xs,plain,lim,cap,ascii,output),
    StringSide.replay(w,Quote.pieces(xs,plain),s,lim,cap,Space.chars_ok(w,white),Root.char_fits(src,lim,bound),chars_ok))
