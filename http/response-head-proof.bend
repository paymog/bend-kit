# The client reads the head facts once and gives the answer of the lookups.
import Base
import ./pure.bend as Http
import ./facts-proof.bend as Facts
import ./head-model.bend as Rules
import ./serve-head-proof.bend as ServeHead
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes

def ends(nobody: Bool, coded: Bool, sized: Bool, +h: Http.Headers,
    te: {Http.has_header(h, "transfer-encoding") == coded : Bool}, cl: {Http.has_header(h, "content-length") == sized : Bool}) ->
    {Http.hs.rb(nobody, coded, sized, Some{Http.header(h, "content-length")}, Http.facts.last(Http.fields(h, "transfer-encoding"), "")) == Rules.rb.of(h, nobody) : Maybe<&2, Http.Rb>}:
  match nobody coded sized:
    case True{} _ _:
      {==}
    case False{} True{} True{}:
      %Equal.sym(Bool, Http.has_header(h, "transfer-encoding"), True{}, te) :
        {None{} == Rules.rb.len(h, _) : Maybe<&2, Http.Rb>}
      %Equal.sym(Bool, Http.has_header(h, "content-length"), True{}, cl) :
        {None{} == Rules.rb.te(h, _) : Maybe<&2, Http.Rb>}
      {==}
    case False{} True{} False{}:
      %Equal.sym(Bool, Http.has_header(h, "transfer-encoding"), True{}, te) :
        {Http.hs.rb(False{}, True{}, False{}, Some{Http.header(h, "content-length")}, Http.facts.last(Http.fields(h, "transfer-encoding"), "")) == Rules.rb.len(h, _) : Maybe<&2, Http.Rb>}
      %Equal.sym(Bool, Http.has_header(h, "content-length"), False{}, cl) :
        {Http.hs.rb(False{}, True{}, False{}, Some{Http.header(h, "content-length")}, Http.facts.last(Http.fields(h, "transfer-encoding"), "")) == Rules.rb.te(h, _) : Maybe<&2, Http.Rb>}
      %Equal.sym(String, Http.facts.last(Http.fields(h, "transfer-encoding"), ""), Http.header.last(h, "transfer-encoding"), ServeHead.last(Http.fields(h, "transfer-encoding"))) :
        {Http.hs.rb(False{}, True{}, False{}, Some{Http.header(h, "content-length")}, _) == Rules.rb.te(h, False{}) : Maybe<&2, Http.Rb>}
      {==}
    case False{} False{} True{}:
      %Equal.sym(Bool, Http.has_header(h, "transfer-encoding"), False{}, te) :
        {Http.rb.cl(Http.parse_u32(Http.header(h, "content-length"))) == Rules.rb.len(h, _) : Maybe<&2, Http.Rb>}
      %Equal.sym(Bool, Http.has_header(h, "content-length"), True{}, cl) :
        {Http.rb.cl(Http.parse_u32(Http.header(h, "content-length"))) ==
          Bool.pick(Maybe<&2, Http.Rb>, _, Http.rb.cl(Http.parse_u32(Http.header(h, "content-length"))), Some{Http.RbClose{}}) : Maybe<&2, Http.Rb>}
      {==}
    case False{} False{} False{}:
      %Equal.sym(Bool, Http.has_header(h, "transfer-encoding"), False{}, te) :
        {Some{Http.RbClose{}} == Rules.rb.len(h, _) : Maybe<&2, Http.Rb>}
      %Equal.sym(Bool, Http.has_header(h, "content-length"), False{}, cl) :
        {Some{Http.RbClose{}} ==
          Bool.pick(Maybe<&2, Http.Rb>, _, Http.rb.cl(Http.parse_u32(Http.header(h, "content-length"))), Some{Http.RbClose{}}) : Maybe<&2, Http.Rb>}
      {==}

def final(interim: Bool, +head: Bool, +k: U32, -rest: Bytes.Bytes, +h: Http.Headers, +status: U32) ->
    {Http.hs.final.of(interim, head, k, status, h, rest, Http.has_header(h, "transfer-encoding"), Http.has_header(h, "content-length"), Some{Http.header(h, "content-length")}, Http.facts.last(Http.fields(h, "transfer-encoding"), "")) ==
      Rules.res.pick(interim, head, k, status, h, rest) : Http.Hs}:
  match interim:
    case True{}:
      {==}
    case False{}:
      +nobody = Http.frame.nobody(status, head)
      Equal.cong(Maybe<&2, Http.Rb>, Http.Hs, m => Http.hs.final(status, h, rest, m),
        Http.hs.rb(nobody, Http.has_header(h, "transfer-encoding"), Http.has_header(h, "content-length"), Some{Http.header(h, "content-length")}, Http.facts.last(Http.fields(h, "transfer-encoding"), "")), Rules.rb.of(h, nobody),
        ends(nobody, Http.has_header(h, "transfer-encoding"), Http.has_header(h, "content-length"), h, {==}, {==}))

def status(code: Maybe<&2, U32>, +head: Bool, +k: U32, -rest: Bytes.Bytes, +h: Http.Headers) ->
    {Http.hs.code(code, head, k, h, rest, Http.has_header(h, "transfer-encoding"), Http.has_header(h, "content-length"), Some{Http.header(h, "content-length")}, Http.facts.last(Http.fields(h, "transfer-encoding"), "")) ==
      Rules.res.parsed(head, k, rest, Http.parse.res.num(code, h, "", False{}, True{})) : Http.Hs}:
  match code:
    case None{}:
      {==}
    case Some{+n}:
      final(Http.frame.interim(n), head, k, rest, h, n)

def Valid(ok: Bool, code: String, +head: Bool, +k: U32, rest: Bytes.Bytes, +h: Http.Headers) -> Http.Hs:
  Http.hs.valid(ok, code, head, k, h, rest, Http.has_header(h, "transfer-encoding"), Http.has_header(h, "content-length"), Some{Http.header(h, "content-length")}, Http.facts.last(Http.fields(h, "transfer-encoding"), ""))

def version(ok: Bool, +code: String, +head: Bool, +k: U32, -rest: Bytes.Bytes, +h: Http.Headers) ->
    {Valid(ok, code, head, k, rest, h) == Rules.res.parsed(head, k, rest, Http.parse.res.ver(code, h, "", False{}, True{}, ok)) : Http.Hs}:
  match ok:
    case False{}:
      {==}
    case True{}:
      status(Http.parse_u32(code), head, k, rest, h)

def Version(+v: String) -> Bool:
  Bool.or(String.eq(v, "HTTP/1.1"), String.eq(v, "HTTP/1.0"))

def once(dup: Bool, +v: String, +code: String, -reason: String, +head: Bool, +k: U32, -rest: Bytes.Bytes, +h: Http.Headers) ->
    {Valid(Bool.and(Bool.not(dup), Version(v)), code, head, k, rest, h) ==
      Rules.res.parsed(head, k, rest, Rules.res.whole(Http.head.checked(dup, Http.Head{v, code, reason, h}))) : Http.Hs}:
  match dup:
    case True{}:
      {==}
    case False{}:
      version(Version(v), code, head, k, rest, h)

def head(d: Http.Head, +is_head: Bool, +k: U32, -rest: Bytes.Bytes) ->
    {Http.hs.head.of(is_head, k, rest, d) == Rules.res.parsed(is_head, k, rest, Rules.res.whole(Http.head.unique(d))) : Http.Hs}:
  match d:
    case Http.HeadBad{}:
      {==}
    case Http.Head{+v, +code, reason, +h}:
      %Equal.sym(Http.Headers & Http.Facts, Http.facts(h), (h, Http.facts.slow(h, ServeHead.none())), Facts.fold(h, ServeHead.none())) :
        {Http.hs.facts(is_head, k, rest, v, code, _) == Rules.res.parsed(is_head, k, rest, Rules.res.whole(Http.head.unique(Http.Head{v, code, reason, h}))) : Http.Hs}
      once(Bool.or(Http.headers.many(h, "host"), Http.headers.many(h, "content-length")), v, code, reason, is_head, k, rest, h)
