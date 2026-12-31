# The server reads the head facts once and gives the answer of the lookups.
import Base
import ./pure.bend as Http
import ./facts-proof.bend as Facts
import ./head-model.bend as Model
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes

def last(xs: List<&2, String>) -> {Http.facts.last(xs, "") == Http.field.last(xs) : String}:
  match xs:
    case Nil{}:
      {==}
    case Con{v, Nil{}}:
      {==}
    case Con{v, Con{w, t}}:
      last(Con{w, t})

def Body(-coded: Bool, -sized: Bool, -max: Nat, -v11: Bool, -rest: Bytes.Bytes, -m: String, -p: String, -h: Http.Headers) -> Type:
  {Http.sv.body.of(coded, sized, max, v11, rest, Http.Req{m, p, h, Bytes.from_string("")}, Some{Http.header(h, "content-length")}, Http.facts.last(Http.fields(h, "transfer-encoding"), ""), Some{Http.header(h, "expect")}) ==
    Model.parsed(max, v11, rest, Http.parse.finish(m, p, h, Http.parse.body.te(h, "", coded))) : Http.Turn}

def chunked(ok: Bool, +max: Nat, +v11: Bool, -rest: Bytes.Bytes, +m: String, +p: String, +h: Http.Headers, te: {Http.has_header(h, "transfer-encoding") == True{} : Bool}) ->
    {Http.sv.chunked(ok, max, v11, rest, Http.Req{m, p, h, Bytes.from_string("")}, Some{Http.header(h, "expect")}) ==
      Model.parsed(max, v11, rest, Http.parse.finish(m, p, h, Http.parse.body.chunked.eq("", ok))) : Http.Turn}:
  match ok:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool, Http.has_header(h, "transfer-encoding"), True{}, te) :
        {Http.sv.chunked(True{}, max, v11, rest, Http.Req{m, p, h, Bytes.from_string("")}, Some{Http.header(h, "expect")}) ==
          Http.sv.cont(Model.expects(v11, h), Model.frame(max, Http.Req{m, p, h, Bytes.new(0)}, v11, rest, _)) : Http.Turn}
      {==}

def sized(more: Bool, +max: Nat, +v11: Bool, -rest: Bytes.Bytes, +m: String, +p: String, +h: Http.Headers, +k: U32, te: {Http.has_header(h, "transfer-encoding") == False{} : Bool}, cl: {Http.parse_u32(Http.header(h, "content-length")) == Some{k} : Maybe<&2, U32>}) ->
    {Http.sv.sized(more, max, v11, rest, Http.Req{m, p, h, Bytes.from_string("")}, k, Some{Http.header(h, "expect")}) ==
      Model.parsed(max, v11, rest, Http.parse.finish(m, p, h, Http.parse.res.cl.have("", U32.to_nat(k), more))) : Http.Turn}:
  match more:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool, Http.has_header(h, "transfer-encoding"), False{}, te) :
        {Http.sv.sized(True{}, max, v11, rest, Http.Req{m, p, h, Bytes.from_string("")}, k, Some{Http.header(h, "expect")}) ==
          Http.sv.cont(Model.expects(v11, h), Model.frame(max, Http.Req{m, p, h, Bytes.new(0)}, v11, rest, _)) : Http.Turn}
      %Equal.sym(Maybe<&2, U32>, Http.parse_u32(Http.header(h, "content-length")), Some{k}, cl) :
        {Http.sv.sized(True{}, max, v11, rest, Http.Req{m, p, h, Bytes.from_string("")}, k, Some{Http.header(h, "expect")}) ==
          Http.sv.cont(Model.expects(v11, h), Http.sv.cl(max, Http.Req{m, p, h, Bytes.new(0)}, v11, rest, _)) : Http.Turn}
      {==}

def length(c: Maybe<&2, U32>, +max: Nat, +v11: Bool, -rest: Bytes.Bytes, +m: String, +p: String, +h: Http.Headers, te: {Http.has_header(h, "transfer-encoding") == False{} : Bool}, cl: {Http.parse_u32(Http.header(h, "content-length")) == c : Maybe<&2, U32>}) ->
    {Http.sv.length(c, max, v11, rest, Http.Req{m, p, h, Bytes.from_string("")}, Some{Http.header(h, "expect")}) ==
      Model.parsed(max, v11, rest, Http.parse.finish(m, p, h, Http.parse.res.cl.n("", c))) : Http.Turn}:
  match c:
    case None{}:
      {==}
    case Some{+k}:
      sized(Nat.is_lt(0n, U32.to_nat(k)), max, v11, rest, m, p, h, k, te, cl)

def body(coded: Bool, sized: Bool, +max: Nat, +v11: Bool, -rest: Bytes.Bytes, +m: String, +p: String, +h: Http.Headers, te: {Http.has_header(h, "transfer-encoding") == coded : Bool}, cl: {Http.has_header(h, "content-length") == sized : Bool}) ->
    Body(coded, sized, max, v11, rest, m, p, h):
  match coded sized:
    case True{} True{}:
      %Equal.sym(Bool, Http.has_header(h, "content-length"), True{}, cl) :
        {Http.TurnFail{400} == Model.parsed(max, v11, rest, Http.parse.finish(m, p, h, Http.parse.body.chunked(h, "", _))) : Http.Turn}
      {==}
    case True{} False{}:
      %Equal.sym(Bool, Http.has_header(h, "content-length"), False{}, cl) :
        {Http.sv.body.of(True{}, False{}, max, v11, rest, Http.Req{m, p, h, Bytes.from_string("")}, Some{Http.header(h, "content-length")}, Http.facts.last(Http.fields(h, "transfer-encoding"), ""), Some{Http.header(h, "expect")}) ==
          Model.parsed(max, v11, rest, Http.parse.finish(m, p, h, Http.parse.body.chunked(h, "", _))) : Http.Turn}
      %Equal.sym(String, Http.facts.last(Http.fields(h, "transfer-encoding"), ""), Http.header.last(h, "transfer-encoding"), last(Http.fields(h, "transfer-encoding"))) :
        {Http.sv.chunked(String.eq(String.to_lower(_), "chunked"), max, v11, rest, Http.Req{m, p, h, Bytes.from_string("")}, Some{Http.header(h, "expect")}) ==
          Model.parsed(max, v11, rest, Http.parse.finish(m, p, h, Http.parse.body.chunked(h, "", False{}))) : Http.Turn}
      chunked(String.eq(String.to_lower(Http.header.last(h, "transfer-encoding")), "chunked"), max, v11, rest, m, p, h, te)
    case False{} True{}:
      %Equal.sym(Bool, Http.has_header(h, "content-length"), True{}, cl) :
        {Http.sv.length(Http.parse_u32(Http.header(h, "content-length")), max, v11, rest, Http.Req{m, p, h, Bytes.from_string("")}, Some{Http.header(h, "expect")}) ==
          Model.parsed(max, v11, rest, Http.parse.finish(m, p, h, Http.parse.body.cl(h, "", _))) : Http.Turn}
      length(Http.parse_u32(Http.header(h, "content-length")), max, v11, rest, m, p, h, te, {==})
    case False{} False{}:
      %Equal.sym(Bool, Http.has_header(h, "content-length"), False{}, cl) :
        {Http.TurnReq{Http.Req{m, p, h, Bytes.from_string("")}, rest, v11} == Model.parsed(max, v11, rest, Http.parse.finish(m, p, h, Http.parse.body.cl(h, "", _))) : Http.Turn}
      {==}

def Valid(ok: Bool, +max: Nat, +v11: Bool, rest: Bytes.Bytes, +m: String, +p: String, +h: Http.Headers) -> Http.Turn:
  Http.sv.valid(ok, Http.has_header(h, "transfer-encoding"), Http.has_header(h, "content-length"), max, v11, rest, Http.Req{m, p, h, Bytes.from_string("")}, Some{Http.header(h, "content-length")}, Http.facts.last(Http.fields(h, "transfer-encoding"), ""), Some{Http.header(h, "expect")})

def host(has: Bool, +max: Nat, +v11: Bool, -rest: Bytes.Bytes, +m: String, +p: String, +h: Http.Headers) -> {Valid(has, max, v11, rest, m, p, h) == Model.parsed(max, v11, rest, Http.parse.host(m, p, h, "", has)) : Http.Turn}:
  match has:
    case False{}:
      {==}
    case True{}:
      body(Http.has_header(h, "transfer-encoding"), Http.has_header(h, "content-length"), max, v11, rest, m, p, h, {==}, {==})

def Host(+v11: Bool, +h: Http.Headers) -> Bool:
  Bool.or(Bool.not(v11), Http.has_header(h, "host"))

def target(ok: Bool, +max: Nat, +v11: Bool, -rest: Bytes.Bytes, +m: String, +p: String, +h: Http.Headers) -> {Valid(Bool.and(ok, Host(v11, h)), max, v11, rest, m, p, h) == Model.parsed(max, v11, rest, Http.parse.target(m, p, h, "", v11, ok)) : Http.Turn}:
  match ok:
    case False{}:
      {==}
    case True{}:
      host(Host(v11, h), max, v11, rest, m, p, h)

def V11(v: String) -> Bool:
  String.eq(v, "HTTP/1.1")

def version(ok: Bool, +max: Nat, -rest: Bytes.Bytes, +m: String, +p: String, +v: String, +h: Http.Headers) ->
    {Valid(Bool.and(ok, Bool.and(Http.target_ok(p), Host(V11(v), h))), max, V11(v), rest, m, p, h) ==
      Model.parsed(max, V11(v), rest, Http.parse.ver(m, p, v, h, "", ok)) : Http.Turn}:
  match ok:
    case False{}:
      {==}
    case True{}:
      target(Http.target_ok(p), max, V11(v), rest, m, p, h)

def Version(+v: String) -> Bool:
  Bool.or(V11(v), String.eq(v, "HTTP/1.0"))

def method(empty: Bool, +max: Nat, -rest: Bytes.Bytes, +m: String, +p: String, +v: String, +h: Http.Headers) ->
    {Valid(Bool.and(Bool.not(empty), Bool.and(Version(v), Bool.and(Http.target_ok(p), Host(V11(v), h)))), max, V11(v), rest, m, p, h) ==
      Model.parsed(max, V11(v), rest, Http.parse.empty_method(m, p, v, h, "", empty)) : Http.Turn}:
  match empty:
    case True{}:
      {==}
    case False{}:
      version(Version(v), max, rest, m, p, v, h)

def once(dup: Bool, +max: Nat, -rest: Bytes.Bytes, +m: String, +p: String, +v: String, +h: Http.Headers) ->
    {Valid(Bool.and(Bool.not(dup), Bool.and(Bool.not(String.is_empty(m)), Bool.and(Version(v), Bool.and(Http.target_ok(p), Host(V11(v), h))))), max, V11(v), rest, m, p, h) ==
      Model.parsed(max, Http.req.v11(Http.head.checked(dup, Http.Head{m, p, v, h})), rest, Http.parse.whole(Http.head.checked(dup, Http.Head{m, p, v, h}))) : Http.Turn}:
  match dup:
    case True{}:
      {==}
    case False{}:
      method(String.is_empty(m), max, rest, m, p, v, h)

def none() -> Http.Facts:
  Http.Facts{0, 0, 0, None{}, "", None{}}

def head(d: Http.Head, +max: Nat, -rest: Bytes.Bytes) ->
    {Http.sv.head.of(max, rest, d) == Model.parsed(max, Http.req.v11(Http.head.unique(d)), rest, Http.parse.whole(Http.head.unique(d))) : Http.Turn}:
  match d:
    case Http.HeadBad{}:
      {==}
    case Http.Head{+m, +p, +v, +h}:
      %Equal.sym(Http.Headers & Http.Facts, Http.facts(h), (h, Http.facts.slow(h, none())), Facts.fold(h, none())) :
        {Http.sv.facts(max, rest, m, p, v, _) == Model.parsed(max, Http.req.v11(Http.head.unique(Http.Head{m, p, v, h})), rest,
          Http.parse.whole(Http.head.unique(Http.Head{m, p, v, h}))) : Http.Turn}
      once(Bool.or(Http.headers.many(h, "host"), Http.headers.many(h, "content-length")), max, rest, m, p, v, h)
