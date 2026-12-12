import Base
import ./json.bend as J
import ./json-quote-token-proof.bend as Token
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-packed-lookahead-proof.bend as Look
import ./json-quote-packed-piece-proof.bend as Piece
import ./json-valid.bend as Domain
import ./json-quoted-agreement-proof.bend as Quote
import ./json-string-grammar-proof.bend as Text
import ./json-string-spans-proof.bend as Span
import ./json-packed-escape-grammar-proof.bend as Packed
import ./json-packed-raw-proof.bend as Raw
import ./json-packed-string-trace-proof.bend as Trace
import ../encoding/utf8-spec.bend as Utf8
import bend-kit-json@0.7.3.3/json.bend as Ref

type Partition<-ps: List<&2,Text.ScalarPiece>,-tail: String> is Type:
  Partition{runs: List<&2,Packed.EscapeRun>,plain: List<&2,U32>,
    same: {Quote.pieces(runs,plain) == ps : List<&2,Text.ScalarPiece>},
    rank: {Look.bytes(Read.body(ps,tail)) == Trace.wire(Packed.runs(runs),plain,Look.bytes(tail)) : List<&2,U32>},
    wire: Quote.WireParts(runs),ascii: Quote.RawAscii(runs,plain),grammar: Packed.valid(runs,plain,Look.bytes(tail))}

def reshuffle(a: Bool,b: Bool,+d: Bool,h: {Bool.and(a,Bool.and(b,d)) == True{} : Bool}) ->
    {a && True{} && b && d == True{} : Bool}:
  match a b:
    case False{} _: h
    case True{} False{}: h
    case True{} True{}: h

def packed_plain(+c: U32,ascii: {U32.is_lt(c,128) == True{} : Bool},h: {J.is_plain(c) == True{} : Bool}) -> {Ref.plain(c) == True{} : Bool}:
  +a = U32.is_le(32,c)
  +b = U32.is_ne(c,34)
  +d = U32.is_ne(c,92)
  %Equal.sym(Bool,U32.is_lt(c,128),True{},ascii) : {a && _ && b && d == True{} : Bool}
  reshuffle(a,b,d,h)

def ascii_rank(+c: U32,+s: String,+target: List<&2,U32>,ascii: {U32.is_lt(c,128) == True{} : Bool},rank: {Look.bytes(s) == target : List<&2,U32>}) ->
    {Look.bytes(SCon{Chr{c},s}) == c <> target : List<&2,U32>}:
  %Equal.sym(Bool,U32.is_lt(c,128),True{},ascii) : {Domain.codes(Utf8.point(_,c,Utf8.encode(s))) == c <> target : List<&2,U32>}
  Equal.cong(List<&2,U32>,List<&2,U32>,x => c <> x,Look.bytes(s),target,rank)

def prefix_wire(g: Span.Glyph,+c: U32,+p: List<&2,U32>,+rs: List<&2,Trace.Run>,+plain: List<&2,U32>,+tail: List<&2,U32>) ->
    {Trace.wire(Packed.run(g,c <> p) <> rs,plain,tail) == c <> Trace.wire(Packed.run(g,p) <> rs,plain,tail) : List<&2,U32>}:
  match g:
    case Span.Glyph{h,w,v}: {==}

def put_ascii(+c: U32,+ps: List<&2,Text.ScalarPiece>,+tail: String,runs: List<&2,Packed.EscapeRun>,+plain: List<&2,U32>,
    +small: {U32.is_lt(c,128) == True{} : Bool},+okay: {Ref.plain(c) == True{} : Bool},
    same: {Quote.pieces(runs,plain) == ps : List<&2,Text.ScalarPiece>},
    rank: {Look.bytes(Read.body(ps,tail)) == Trace.wire(Packed.runs(runs),plain,Look.bytes(tail)) : List<&2,U32>},
    wire: Quote.WireParts(runs),ascii: Quote.RawAscii(runs,plain),grammar: Packed.valid(runs,plain,Look.bytes(tail))) ->
    Partition<Text.Direct{c} <> ps,tail>:
  match runs:
    case Nil{}:
      Partition{Nil{},c <> plain,Equal.cong(List<&2,Text.ScalarPiece>,List<&2,Text.ScalarPiece>,t => Text.Direct{c} <> t,Quote.raw(plain,Nil{}),ps,same),
        ascii_rank(c,Read.body(ps,tail),Trace.wire(Nil{},plain,Look.bytes(tail)),small,rank),wire,(small,ascii),(okay,grammar)}
    case Con{Packed.EscapeRun{+p,+g},+more}:
      (ap,at) = ascii
      (gp,agree,rest) = grammar
      +rs : List<&2,Packed.EscapeRun> = Packed.EscapeRun{p,g} <> more
      +out : List<&2,Packed.EscapeRun> = Packed.EscapeRun{c <> p,g} <> more
      Partition{out,plain,Equal.cong(List<&2,Text.ScalarPiece>,List<&2,Text.ScalarPiece>,t => Text.Direct{c} <> t,Quote.pieces(rs,plain),ps,same),
        Equal.trans(List<&2,U32>,Look.bytes(Read.body(Text.Direct{c} <> ps,tail)),c <> Trace.wire(Packed.runs(rs),plain,Look.bytes(tail)),
          Trace.wire(Packed.runs(out),plain,Look.bytes(tail)),
          ascii_rank(c,Read.body(ps,tail),Trace.wire(Packed.runs(rs),plain,Look.bytes(tail)),small,rank),
          Equal.sym(List<&2,U32>,Trace.wire(Packed.runs(out),plain,Look.bytes(tail)),c <> Trace.wire(Packed.runs(rs),plain,Look.bytes(tail)),
            prefix_wire(Packed.glyph(g),c,p,Packed.runs(more),plain,Look.bytes(tail)))),wire,((small,ap),at),((okay,gp),agree,rest)}

def add_ascii(+c: U32,+ps: List<&2,Text.ScalarPiece>,+tail: String,+small: {U32.is_lt(c,128) == True{} : Bool},
    okay: {J.is_plain(c) == True{} : Bool},child: Partition<ps,tail>) -> Partition<Text.Direct{c} <> ps,tail>:
  Partition{+rs,+plain,same,rank,w,a,g} = child
  put_ascii(c,ps,tail,rs,plain,small,packed_plain(c,small,okay),same,rank,w,a,g)

def join_ascii(+c: U32,+s: String,+hi: {U32.is_lt(c,128) == True{} : Bool},
    pairs: Quote.Ascii(s) & Quote.Ascii(s)) -> Quote.Ascii(SCon{Chr{c},s}) & Quote.Ascii(SCon{Chr{c},s}):
  (l,r) = pairs
  ((hi,l),(hi,r))

def copy_ascii(s: String,proof: Quote.Ascii(s)) -> Quote.Ascii(s) & Quote.Ascii(s):
  match s:
    case SNil{}: (Unit{},Unit{})
    case SCon{Chr{+c},+t}:
      (h,r) = proof
      join_ascii(c,t,h,copy_ascii(t,r))

def twice(+c: U32,+h: {U32.is_lt(c,128) == False{} : Bool}) -> {U32.is_lt(c,128) == False{} : Bool} & {U32.is_lt(c,128) == False{} : Bool}:
  (h,h)

def part_twice(p: Text.ScalarPiece,part: Quote.Part(p)) -> Quote.Part(p) & Quote.Part(p):
  match p:
    case Text.Direct{+c}: twice(c,part)
    case Text.ShortForm{+e}: copy_ascii(Raw.source(Text.glyph(Text.ShortForm{e})),part)
    case Text.HexScalar{+q}: copy_ascii(Raw.source(Text.glyph(Text.HexScalar{q})),part)
    case Text.LoneLow{+q}: copy_ascii(Raw.source(Text.glyph(Text.LoneLow{q})),part)
    case Text.LoneHigh{+q}: copy_ascii(Raw.source(Text.glyph(Text.LoneHigh{q})),part)
    case Text.SurrogatePair{+q,+r}: copy_ascii(Raw.source(Text.glyph(Text.SurrogatePair{q,r})),part)

def add_special(+p: Text.ScalarPiece,+ps: List<&2,Text.ScalarPiece>,+tail: String,
    parts: Quote.Part(p) & Quote.Part(p),good: Packed.allowed(p,Look.bytes(Read.body(ps,tail))),child: Partition<ps,tail>) ->
    Partition<p <> ps,tail>:
  (for_rank,for_wire) = parts
  Partition{+rs,+plain,same,+rank,wire,ascii,replay} = child
  +out = Trace.wire(Packed.runs(rs),plain,Look.bytes(tail))
  +new : List<&2,Packed.EscapeRun> = Packed.EscapeRun{Nil{},p} <> rs
  +g = Packed.glyph(p)
  +encoded = Look.bytes(Read.body(p <> ps,tail))
  +target = Trace.wire(Packed.runs(new),plain,Look.bytes(tail))
  +exact = Equal.trans(List<&2,U32>,encoded,Raw.input(g,out),target,
    Quote.code_piece(p,Text.glyphs(ps),SCon{Chr{34},tail},out,for_rank,rank),
    Equal.sym(List<&2,U32>,target,Raw.input(g,out),Packed.wire_cons(g,Nil{},Packed.runs(rs),plain,Look.bytes(tail))))
  Partition{new,plain,
    Equal.cong(List<&2,Text.ScalarPiece>,List<&2,Text.ScalarPiece>,t => p <> t,Quote.pieces(rs,plain),ps,same),
    exact,
    (for_wire,wire),(Unit{},ascii),(Unit{},(%rank : Packed.allowed(p,_); good),replay)}

def with_special(+p: Text.ScalarPiece,+ps: List<&2,Text.ScalarPiece>,+tail: String,child: Partition<ps,tail>,
    piece: Piece.Special(p,Read.body(ps,tail))) -> Partition<p <> ps,tail>:
  (part,good) = piece
  add_special(p,ps,tail,part_twice(p,part),good,child)

def head(ps: List<&2,Text.ScalarPiece>,+tail: String) -> Look.WireHead<Read.body(ps,tail)>:
  match ps:
    case Nil{}: Look.WireHead{34,tail,{==}}
    case Con{+p,+t}:
      +g = Text.glyph(p)
      %Read.glyph_spelling(g,Text.glyphs(t),SCon{Chr{34},tail}) : Look.WireHead<_>
      Piece.body_head(Read.body(t,tail),g)

def next(+p: Text.ScalarPiece,+ps: List<&2,Text.ScalarPiece>,+tail: String,side: Piece.DirectType(p),
    all: Utf8.scalars(Read.body(p <> ps,tail)),valid: Utf8.scalars(Read.body(ps,tail)),allowed: Text.allowed(p,Read.body(ps,tail)),
    child: Partition<ps,tail>) -> Partition<p <> ps,tail>:
  +s = Read.body(ps,tail)
  +checked : Utf8.scalars(Token.write(p,s)) =
    (%Equal.sym(String,Token.write(p,s),Read.body(p <> ps,tail),Read.glyph_spelling(Text.glyph(p),Text.glyphs(ps),SCon{Chr{34},tail})) : Utf8.scalars(_); all)
  with_special(p,ps,tail,child,Piece.special(p,s,side,checked,valid,head(ps,tail),allowed))

def direct_case(small: Bool,+c: U32,+ps: List<&2,Text.ScalarPiece>,+tail: String,test: {U32.is_lt(c,128) == small : Bool},
    all: Utf8.scalars(Read.body(Text.Direct{c} <> ps,tail)),valid: Utf8.scalars(Read.body(ps,tail)),
    allowed: Text.allowed(Text.Direct{c},Read.body(ps,tail)),child: Partition<ps,tail>) -> Partition<Text.Direct{c} <> ps,tail>:
  match small:
    case True{}: add_ascii(c,ps,tail,test,allowed,child)
    case False{}: next(Text.Direct{c},ps,tail,test,all,valid,allowed,child)

def add(p: Text.ScalarPiece,+ps: List<&2,Text.ScalarPiece>,+tail: String,all: Utf8.scalars(Read.body(p <> ps,tail)),valid: Utf8.scalars(Read.body(ps,tail)),
    allowed: Text.allowed(p,Read.body(ps,tail)),child: Partition<ps,tail>) -> Partition<p <> ps,tail>:
  match p:
    case Text.Direct{+c}: direct_case(U32.is_lt(c,128),c,ps,tail,{==},all,valid,allowed,child)
    case Text.ShortForm{+e}: next(Text.ShortForm{e},ps,tail,Unit{},all,valid,allowed,child)
    case Text.HexScalar{+q}: next(Text.HexScalar{q},ps,tail,Unit{},all,valid,allowed,child)
    case Text.LoneLow{+q}: next(Text.LoneLow{q},ps,tail,Unit{},all,valid,allowed,child)
    case Text.LoneHigh{+q}: next(Text.LoneHigh{q},ps,tail,Unit{},all,valid,allowed,child)
    case Text.SurrogatePair{+q,+r}: next(Text.SurrogatePair{q,r},ps,tail,Unit{},all,valid,allowed,child)

def drop_scalars(p: String,+s: String,valid: Utf8.scalars(p ++ s)) -> Utf8.scalars(s):
  match p:
    case SNil{}: valid
    case SCon{Chr{+c},+t}: drop_scalars(t,s,Look.scalar_tail(c,t ++ s,valid))

def drop_glyph(g: Span.Glyph,+s: String,valid: Utf8.scalars(Token.write_glyph(g,s))) -> Utf8.scalars(s):
  match g:
    case Span.Glyph{+c,+w,v}: drop_scalars(w,s,Look.scalar_tail(c,w ++ s,valid))

def partition(ps: List<&2,Text.ScalarPiece>,+tail: String,+scalars: Utf8.scalars(Read.body(ps,tail)),
    good: Text.valid(ps,SCon{Chr{34},tail})) -> Partition<ps,tail>:
  match ps:
    case Nil{}: Partition{Nil{},Nil{},{==},{==},Unit{},Unit{},Unit{}}
    case Con{+p,+xs}:
      (allowed,more) = good
      +s = Read.body(xs,tail)
      +g = Text.glyph(p)
      +checked : Utf8.scalars(Token.write_glyph(g,s)) =
        (%Equal.sym(String,Token.write_glyph(g,s),Read.body(p <> xs,tail),Read.glyph_spelling(g,Text.glyphs(xs),SCon{Chr{34},tail})) : Utf8.scalars(_); scalars)
      +rest = drop_glyph(g,s,checked)
      add(p,xs,tail,scalars,rest,allowed,partition(xs,tail,rest,more))
