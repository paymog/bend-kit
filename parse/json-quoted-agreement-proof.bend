import Base
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-payload-proof.bend as Payload
import ./json-input-cursor-proof.bend as Input
import ./json-string-spans-proof.bend as Spans
import ./json-string-grammar-proof.bend as StringGrammar
import ./json-string-quoted-proof.bend as StringQuoted
import ./json-packed-escape-grammar-proof.bend as PackedGrammar
import ./json-packed-quoted-proof.bend as PackedQuoted
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-raw-proof.bend as Raw
import ../regex/utf8-input-proof.bend as Utf8Input
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../json/scan-proof.bend as Scan
import ../json/hub/writer-proof.bend as Writer
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/encoding.bend as E
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def raw(p: List<&2,U32>,+later: List<&2,StringGrammar.ScalarPiece>) -> List<&2,StringGrammar.ScalarPiece>:
  match p:
    case Nil{}: later
    case Con{c,t}: StringGrammar.Direct{c} <> raw(t,later)

def pieces(xs: List<&2,PackedGrammar.EscapeRun>,+plain: List<&2,U32>) -> List<&2,StringGrammar.ScalarPiece>:
  match xs:
    case Nil{}: raw(plain,Nil{})
    case Con{PackedGrammar.EscapeRun{p,x},t}: raw(p,x <> pieces(t,plain))

def spelling(+xs: List<&2,PackedGrammar.EscapeRun>,+plain: List<&2,U32>) -> String:
  SCon{Chr{34},Spans.spelling(StringGrammar.glyphs(pieces(xs,plain)),"\"")}

def text(+xs: List<&2,PackedGrammar.EscapeRun>,+plain: List<&2,U32>) -> String:
  J.chars(Spans.codes(StringGrammar.glyphs(pieces(xs,plain))))

def Ascii(s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{c},t}: {U32.is_lt(c,128) == True{} : Bool} & Ascii(t)

def ascii_encode(s: String,good: Ascii(s)) -> {Utf8.encode(s) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      (yes,rest) = good
      %Equal.sym(Bool,U32.is_lt(c,128),True{},yes) : {Utf8.point(_,c,Utf8.encode(t)) == SCon{Chr{c},t} : String}
      Equal.cong(String,String,x => SCon{Chr{c},x},Utf8.encode(t),t,ascii_encode(t,rest))

def code_append(a: String,+b: String) -> {Domain.codes(a ++ b) == List.append(&2,U32,Domain.codes(a),Domain.codes(b)) : List<&2,U32>}:
  match a:
    case SNil{}: {==}
    case SCon{Chr{+c},t}:
      Equal.cong(List<&2,U32>,List<&2,U32>,x => c <> x,Domain.codes(t ++ b),List.append(&2,U32,Domain.codes(t),Domain.codes(b)),code_append(t,b))

def RawAscii(xs: List<&2,PackedGrammar.EscapeRun>,+plain: List<&2,U32>) -> Data:
  match xs:
    case Nil{}: Scan.Oks(~(b => U32.is_lt(b,128)),plain)
    case Con{PackedGrammar.EscapeRun{p,x},t}: Sigma<&2,&2,Scan.Oks(~(b => U32.is_lt(b,128)),p),_ => RawAscii(t,plain)>

def raw_codes(p: List<&2,U32>,+ps: List<&2,StringGrammar.ScalarPiece>,+tail: String,small: Scan.Oks(~(b => U32.is_lt(b,128)),p)) ->
    {Domain.codes(Utf8.encode(Spans.spelling(StringGrammar.glyphs(raw(p,ps)),tail))) ==
      List.append(&2,U32,p,Domain.codes(Utf8.encode(Spans.spelling(StringGrammar.glyphs(ps),tail)))) : List<&2,U32>}:
  match p:
    case Nil{}: {==}
    case Con{+c,+t}:
      (yes,more) = small
      +r = Utf8.encode(Spans.spelling(StringGrammar.glyphs(raw(t,ps)),tail))
      +s = Utf8.encode(Spans.spelling(StringGrammar.glyphs(ps),tail))
      %Equal.sym(Bool,U32.is_lt(c,128),True{},yes) : {Domain.codes(Utf8.point(_,c,r)) == c <> List.append(&2,U32,t,Domain.codes(s)) : List<&2,U32>}
      Equal.cong(List<&2,U32>,List<&2,U32>,x => c <> x,Domain.codes(r),List.append(&2,U32,t,Domain.codes(s)),raw_codes(t,ps,tail,more))

def Part(p: StringGrammar.ScalarPiece) -> Type:
  match p:
    case StringGrammar.Direct{c}: {U32.is_lt(c,128) == False{} : Bool}
    case _: Ascii(Raw.source(StringGrammar.glyph(p)))

def WireParts(xs: List<&2,PackedGrammar.EscapeRun>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{PackedGrammar.EscapeRun{p,x},t}: Part(x) & WireParts(t)

def same_ascii(+s: String,h: Ascii(s)) -> {s == Utf8.encode(s) : String}:
  Equal.sym(String,Utf8.encode(s),s,ascii_encode(s,h))

def encoded_part(p: StringGrammar.ScalarPiece,h: Part(p)) ->
    {Raw.source(PackedGrammar.glyph(p)) == Utf8.encode(Raw.source(StringGrammar.glyph(p))) : String}:
  match p:
    case StringGrammar.Direct{c}: Raw.spelling(c,h)
    case StringGrammar.ShortForm{e}: same_ascii(Raw.source(StringGrammar.glyph(StringGrammar.ShortForm{e})),h)
    case StringGrammar.HexScalar{q}: same_ascii(Raw.source(StringGrammar.glyph(StringGrammar.HexScalar{q})),h)
    case StringGrammar.LoneLow{q}: same_ascii(Raw.source(StringGrammar.glyph(StringGrammar.LoneLow{q})),h)
    case StringGrammar.LoneHigh{q}: same_ascii(Raw.source(StringGrammar.glyph(StringGrammar.LoneHigh{q})),h)
    case StringGrammar.SurrogatePair{q,r}: same_ascii(Raw.source(StringGrammar.glyph(StringGrammar.SurrogatePair{q,r})),h)

def spell_cons(g: Spans.Glyph,+ps: List<&2,Spans.Glyph>,+suffix: String) ->
    {Spans.spelling(g <> ps,suffix) == Raw.source(g) ++ Spans.spelling(ps,suffix) : String}:
  Spans.Glyph{c,w,v} = g
  {==}

def input_codes_of(g: Spans.Glyph,+s: String,+r: List<&2,U32>,h: {Domain.codes(s) == r : List<&2,U32>}) ->
    {Domain.codes(Raw.source(g) ++ s) == Raw.input(g,r) : List<&2,U32>}:
  Spans.Glyph{+c,+w,v} = g
  %Equal.sym(List<&2,U32>,Domain.codes(w ++ s),List.append(&2,U32,Domain.codes(w),Domain.codes(s)),code_append(w,s)) :
    {c <> _ == c <> List.append(&2,U32,Domain.codes(w),r) : List<&2,U32>}
  Equal.cong(List<&2,U32>,List<&2,U32>,x => c <> List.append(&2,U32,Domain.codes(w),x),Domain.codes(s),r,h)

def code_piece(+p: StringGrammar.ScalarPiece,+ps: List<&2,Spans.Glyph>,+suffix: String,+r: List<&2,U32>,
    h: Part(p),rest: {Domain.codes(Utf8.encode(Spans.spelling(ps,suffix))) == r : List<&2,U32>}) ->
    {Domain.codes(Utf8.encode(Spans.spelling(StringGrammar.glyph(p) <> ps,suffix))) == Raw.input(PackedGrammar.glyph(p),r) : List<&2,U32>}:
  +l = Raw.source(StringGrammar.glyph(p))
  +t = Spans.spelling(ps,suffix)
  +g = PackedGrammar.glyph(p)
  +e = Utf8.encode(t)
  %Equal.sym(String,Spans.spelling(StringGrammar.glyph(p) <> ps,suffix),l ++ t,spell_cons(StringGrammar.glyph(p),ps,suffix)) :
    {Domain.codes(Utf8.encode(_)) == Raw.input(g,r) : List<&2,U32>}
  %Equal.sym(String,Utf8.encode(l ++ t),Utf8.encode(l) ++ e,Utf8Input.encode.append(l,t)) :
    {Domain.codes(_) == Raw.input(g,r) : List<&2,U32>}
  %encoded_part(p,h) : {Domain.codes(_ ++ e) == Raw.input(g,r) : List<&2,U32>}
  input_codes_of(g,e,r,rest)

def wire(xs: List<&2,PackedGrammar.EscapeRun>,+plain: List<&2,U32>,good: WireParts(xs),small: RawAscii(xs,plain)) ->
    {Domain.codes(Utf8.encode(Spans.spelling(StringGrammar.glyphs(pieces(xs,plain)),"\""))) == Trace.wire(PackedGrammar.runs(xs),plain,Nil{}) : List<&2,U32>}:
  match xs:
    case Nil{}: raw_codes(plain,Nil{},"\"",small)
    case Con{PackedGrammar.EscapeRun{+p,+x},+t}:
      (at,rest) = good
      (ascii,more) = small
      +ps = pieces(t,plain)
      +g = PackedGrammar.glyph(x)
      +rs = PackedGrammar.runs(t)
      +r = Trace.wire(rs,plain,Nil{})
      +that = Domain.codes(Utf8.encode(Spans.spelling(StringGrammar.glyphs(x <> ps),"\"")))
      +whole = Trace.wire(PackedGrammar.run(g,p) <> rs,plain,Nil{})
      %Equal.sym(List<&2,U32>,Domain.codes(Utf8.encode(Spans.spelling(StringGrammar.glyphs(raw(p,x <> ps)),"\""))),
        List.append(&2,U32,p,that),raw_codes(p,x <> ps,"\"",ascii)) : {_ == whole : List<&2,U32>}
      %Equal.sym(List<&2,U32>,whole,List.append(&2,U32,p,Raw.input(g,r)),PackedGrammar.wire_cons(g,p,rs,plain,Nil{})) :
        {List.append(&2,U32,p,that) == _ : List<&2,U32>}
      Equal.cong(List<&2,U32>,List<&2,U32>,w => List.append(&2,U32,p,w),that,Raw.input(g,r),
        code_piece(x,StringGrammar.glyphs(ps),"\"",r,at,wire(t,plain,rest,more)))

def raw_writer(p: List<&2,U32>,+ps: List<&2,StringGrammar.ScalarPiece>,-w: Ref.W,small: Scan.Oks(~(b => U32.is_lt(b,128)),p)) ->
    {Ref.w.text(J.chars(Spans.codes(StringGrammar.glyphs(raw(p,ps)))),w) ==
      Ref.w.text(J.chars(Spans.codes(StringGrammar.glyphs(ps))),Writer.feed(p,w)) : Ref.W}:
  match p:
    case Nil{}: {==}
    case Con{+c,+t}:
      (yes,rest) = small
      +lead = J.chars(Spans.codes(StringGrammar.glyphs(raw(t,ps))))
      +tail = J.chars(Spans.codes(StringGrammar.glyphs(ps)))
      %Equal.sym(Bool,U32.is_lt(c,128),True{},yes) :
        {Ref.w.text(lead,Ref.w.cp.of(Bool.pick(U32,_,1,Bool.pick(U32,U32.is_lt(c,2048),2,Bool.pick(U32,U32.is_lt(c,65536),3,4))),c,w)) ==
          Ref.w.text(tail,Writer.feed(t,Ref.w.put(w,c))) : Ref.W}
      raw_writer(t,ps,Ref.w.put(w,c),rest)

def emit(g: Spans.Glyph,+ps: List<&2,Spans.Glyph>,-w: Ref.W) ->
    {Ref.w.text(J.chars(Spans.codes(g <> ps)),w) == Ref.w.text(J.chars(Spans.codes(ps)),Raw.writer(g,w)) : Ref.W}:
  Spans.Glyph{c,v,x} = g
  {==}

def writer_piece(p: StringGrammar.ScalarPiece,-w: Ref.W) ->
    {Raw.writer(StringGrammar.glyph(p),w) == Raw.writer(PackedGrammar.glyph(p),w) : Ref.W}:
  match p:
    case StringGrammar.Direct{+c}: Equal.sym(Ref.W,Raw.writer(Raw.glyph(c),w),Ref.w.cp(c,w),Raw.writer2(U32.is_lt(c,2048),c,w))
    case StringGrammar.ShortForm{e}: {==}
    case StringGrammar.HexScalar{q}: {==}
    case StringGrammar.LoneLow{q}: {==}
    case StringGrammar.LoneHigh{q}: {==}
    case StringGrammar.SurrogatePair{q,r}: {==}

def append_run(g: Spans.Glyph,+p: List<&2,U32>,+rs: List<&2,Trace.Run>,+plain: List<&2,U32>,-w: Ref.W) ->
    {Trace.append(PackedGrammar.run(g,p) <> rs,plain,w) == Trace.append(rs,plain,Raw.writer(g,Writer.feed(p,w))) : Ref.W}:
  Spans.Glyph{c,x,v} = g
  {==}

def writer(xs: List<&2,PackedGrammar.EscapeRun>,+plain: List<&2,U32>,-w: Ref.W,small: RawAscii(xs,plain)) ->
    {Ref.w.text(text(xs,plain),w) == Trace.append(PackedGrammar.runs(xs),plain,w) : Ref.W}:
  match xs:
    case Nil{}: raw_writer(plain,Nil{},w,small)
    case Con{PackedGrammar.EscapeRun{+p,+x},+t}:
      (raw_good,more) = small
      +ps = pieces(t,plain)
      +g = StringGrammar.glyph(x)
      +b = PackedGrammar.glyph(x)
      -pre = Writer.feed(p,w)
      -after = Raw.writer(b,pre)
      -goal = Trace.append(PackedGrammar.run(b,p) <> PackedGrammar.runs(t),plain,w)
      %Equal.sym(Ref.W,Ref.w.text(J.chars(Spans.codes(StringGrammar.glyphs(raw(p,x <> ps)))),w),
        Ref.w.text(J.chars(Spans.codes(StringGrammar.glyphs(x <> ps))),pre),raw_writer(p,x <> ps,w,raw_good)) : {_ == goal : Ref.W}
      %Equal.sym(Ref.W,Ref.w.text(J.chars(Spans.codes(g <> StringGrammar.glyphs(ps))),pre),
        Ref.w.text(text(t,plain),Raw.writer(g,pre)),emit(g,StringGrammar.glyphs(ps),pre)) : {_ == goal : Ref.W}
      %Equal.sym(Ref.W,Raw.writer(g,pre),after,writer_piece(x,pre)) : {Ref.w.text(text(t,plain),_) == goal : Ref.W}
      %Equal.sym(Ref.W,goal,Trace.append(PackedGrammar.runs(t),plain,after),append_run(b,p,PackedGrammar.runs(t),plain,w)) :
        {Ref.w.text(text(t,plain),after) == _ : Ref.W}
      writer(t,plain,after,more)

def input_codes(+xs: List<&2,PackedGrammar.EscapeRun>,+plain: List<&2,U32>,good: WireParts(xs),small: RawAscii(xs,plain)) ->
    {Domain.codes(Utf8.encode(spelling(xs,plain))) == 34 <> Trace.wire(PackedGrammar.runs(xs),plain,Nil{}) : List<&2,U32>}:
  +b = Utf8.encode(Spans.spelling(StringGrammar.glyphs(pieces(xs,plain)),"\""))
  Equal.cong(List<&2,U32>,List<&2,U32>,w => 34 <> w,Domain.codes(b),Trace.wire(PackedGrammar.runs(xs),plain,Nil{}),wire(xs,plain,good,small))

def agrees(+xs: List<&2,PackedGrammar.EscapeRun>,+plain: List<&2,U32>,+lim: Nat,+fit: N.le(lim,L.pow2(32n)),
    +domain: Domain.Text(spelling(xs,plain),lim),output: Domain.Text(text(xs,plain),lim),
    bound: N.lt(String.length(spelling(xs,plain)),lim),
    wire_ok: WireParts(xs),+small: RawAscii(xs,plain),
    string_ok: StringGrammar.valid(pieces(xs,plain),"\""),packed_ok: PackedGrammar.valid(xs,plain,Nil{})) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(spelling(xs,plain)))) == J.parse(spelling(xs,plain)) : Maybe<&2,J.Val>}:
  +s = spelling(xs,plain)
  +out = text(xs,plain)
  +t = Input.tree(s)
  +n = Input.count(s)
  +bs : List<&2,U32> = 34 <> Trace.wire(PackedGrammar.runs(xs),plain,Nil{})
  +cur : Scan.Cur(bs,t,n,0) = (%input_codes(xs,plain,wire_ok,small) : Scan.Cur(_,t,n,0); Input.cursor(s,lim,fit,domain))
  %Equal.sym(Bytes.Bytes,Ref.utf8(s),Bytes.Bytes{n,Tree.reify(U32,t)},Input.bytes(s,lim,fit,domain)) :
    {Project.result(Ref.parse.bytes(_)) == J.parse(s) : Maybe<&2,J.Val>}
  %Equal.sym(Maybe<&1,Ref.Val>,Ref.parse.bytes(Bytes.Bytes{n,Tree.reify(U32,t)}),PackedQuoted.parsed(xs,plain),
    PackedQuoted.quoted(xs,plain,t,n,cur,packed_ok)) :
    {Project.result(_) == J.parse(s) : Maybe<&2,J.Val>}
  %Equal.sym(Maybe<&2,J.Val>,J.parse(s),Some{J.Str{out}},StringQuoted.top(pieces(xs,plain),lim,fit,string_ok,bound)) :
    {Project.result(PackedQuoted.parsed(xs,plain)) == _ : Maybe<&2,J.Val>}
  %writer(xs,plain,Ref.w.new(),small) : {Some{J.Str{E.utf8.decode(Ref.w.done(_))}} == Some{J.Str{out}} : Maybe<&2,J.Val>}
  Equal.cong(String,Maybe<&2,J.Val>,w => Some{J.Str{w}},E.utf8.decode(Ref.utf8(out)),out,Payload.readback(out,lim,fit,output))

# A bounded string document decomposed into plain ASCII runs and individual
# raw Unicode or escaped scalars. The witnesses classify spelling, not parser results.
type Document<-s: String> is Type:
  Document{runs: List<&2,PackedGrammar.EscapeRun>,plain: List<&2,U32>,limit: Nat,
    original: {s == spelling(runs,plain) : String},fit: N.le(limit,L.pow2(32n)),
    input: Domain.Text(s,limit),output: Domain.Text(text(runs,plain),limit),
    chars_fit: N.lt(String.length(s),limit),wire_parts: WireParts(runs),ascii_runs: RawAscii(runs,plain),
    chars_ok: StringGrammar.valid(pieces(runs,plain),"\""),bytes_ok: PackedGrammar.valid(runs,plain,Nil{})}

def document(+s: String,proof: Document<s>) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(s))) == J.parse(s) : Maybe<&2,J.Val>}:
  Document{+runs,+plain,+limit,+eq,fit,input,output,chars_fit,wire_parts,ascii_runs,chars_ok,bytes_ok} = proof
  +t = spelling(runs,plain)
  %Equal.sym(String,s,t,eq) : {Project.result(Ref.parse.bytes(Ref.utf8(_))) == J.parse(_) : Maybe<&2,J.Val>}
  agrees(runs,plain,limit,fit,(%eq : Domain.Text(_,limit); input),output,(%eq : N.lt(String.length(_),limit); chars_fit),
    wire_parts,ascii_runs,chars_ok,bytes_ok)
