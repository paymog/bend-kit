import Base
import ./pure.bend as Http
import ./head-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/bytes.bend as LocalBytes
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Headers() -> Data:
  Map<&2, List<&2, String>>

# This accepts the header syntax separately from any body. In particular, a
# generated length must survive decimal serialization and header parsing.
def number_ok(read: Maybe<&2, U32>, -n: U32) -> Type:
  match read:
    case None{}:
      Empty
    case Some{k}:
      {k == n : U32}

def cl_ok(cl: Bool, h: Headers, -n: U32) -> Type:
  match cl:
    case False{}:
      {0 == n : U32}
    case True{}:
      number_ok(Http.parse_u32(Http.header(h, "content-length")), n)

def length_ok(te: Bool, +h: Headers, -n: U32) -> Type:
  match te:
    case True{}:
      Empty
    case False{}:
      cl_ok(Http.has_header(h, "content-length"), h, n)

def fields_ok(f: Maybe<&2, Headers>, -n: U32) -> Type:
  match f:
    case None{}:
      Empty
    case Some{+h}:
      {Http.has_header(h, "host") == True{} : Bool} &
      length_ok(Http.has_header(h, "transfer-encoding"), h, n)

def line_parts_ok(+m: String, pv: String & String, headers: String, -n: U32) -> Type:
  (+p, +v) = pv
  {String.is_empty(m) == False{} : Bool} &
  {String.eq(v, "HTTP/1.1") == True{} : Bool} &
  {Http.target_ok(p) == True{} : Bool} & fields_ok(Http.parse.headers.raw(headers), n)

def line_ok(mpv: String & String & String, headers: String, -n: U32) -> Type:
  (m, pv) = mpv
  line_parts_ok(m, pv, headers, n)

def pieces_ok(pieces: String & String, -n: U32) -> Type:
  (line, headers) = pieces
  line_ok(Http.start_line(line), headers, n)

def header_ok(head: String, -n: U32) -> Type:
  pieces_ok(Http.parse.first(head, ""), n)

def not_lt_self(+n: Nat) -> {Nat.is_lt(n, n) == False{} : Bool}:
  %MNat.not_is_le(n, n) : {_ == False{} : Bool}
  %Equal.sym(Bool, Nat.is_le(n, n), True{}, MNat.le_refl(n)) : {Bool.not(_) == False{} : Bool}
  {==}

def take_all(+s: String) -> {String.take(s, String.length(s)) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      Equal.cong(String, String, s2 => SCon{h, s2}, String.take(t, String.length(t)), t, take_all(t))

def zero_body(+s: String, len: {0n == String.length(s) : Nat}) -> {Http.HoldBody{""} == Http.HoldBody{s} : Http.Hold}:
  %Head.take.zero(s) : {Http.HoldBody{_} == Http.HoldBody{s} : Http.Hold}
  %Equal.sym(Nat, 0n, String.length(s), len) : {Http.HoldBody{String.take(s, _)} == Http.HoldBody{s} : Http.Hold}
  Equal.cong(String, Http.Hold, x => Http.HoldBody{x}, String.take(s, String.length(s)), s, take_all(s))

def exact_cl(+s: String, +k: U32, e: {U32.to_nat(k) == String.length(s) : Nat}) ->
    {Http.parse.res.cl.k(s, U32.to_nat(k)) == Http.HoldBody{s} : Http.Hold}:
  %Equal.sym(Nat, U32.to_nat(k), String.length(s), e) : {Http.parse.res.cl.k(s, _) == Http.HoldBody{s} : Http.Hold}
  %Equal.sym(Bool, Nat.is_lt(String.length(s), String.length(s)), False{}, not_lt_self(String.length(s))) :
    {Http.parse.res.cl.have(s, String.length(s), _) == Http.HoldBody{s} : Http.Hold}
  Equal.cong(String, Http.Hold, x => Http.HoldBody{x}, String.take(s, String.length(s)), s, take_all(s))

def exact_number(+read: Maybe<&2, U32>, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat}, ok: number_ok(read, n)) ->
    {Http.parse.res.cl.n(s, read) == Http.HoldBody{s} : Http.Hold}:
  match read:
    case None{}:
      Head.absurd({Http.HoldBad{} == Http.HoldBody{s} : Http.Hold}, ok)
    case Some{k}:
      exact_cl(s, k, Equal.trans(Nat, U32.to_nat(k), U32.to_nat(n), String.length(s),
        Equal.cong(U32, Nat, U32.to_nat, k, n, ok), len))

def exact_cl_header(cl: Bool, +h: Headers, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat}, ok: cl_ok(cl, h, n)) ->
    {Http.parse.body.cl(h, s, cl) == Http.HoldBody{s} : Http.Hold}:
  match cl:
    case False{}:
      zero_body(s, Equal.trans(Nat, 0n, U32.to_nat(n), String.length(s),
        Equal.cong(U32, Nat, U32.to_nat, 0, n, ok), len))
    case True{}:
      exact_number(Http.parse_u32(Http.header(h, "content-length")), s, n, len, ok)

def exact_te(te: Bool, +h: Headers, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat}, ok: length_ok(te, h, n)) ->
    {Http.parse.body.te(h, s, te) == Http.HoldBody{s} : Http.Hold}:
  match te:
    case True{}:
      Head.absurd({Http.parse.body.te(h, s, True{}) == Http.HoldBody{s} : Http.Hold}, ok)
    case False{}:
      exact_cl_header(Http.has_header(h, "content-length"), h, s, n, len, ok)

# Observe success separately from an empty request body.
def body_of(m: Maybe<&1, Http.Req>) -> Maybe<&1, Bytes.Bytes>:
  match m:
    case None{}:
      None{}
    case Some{Http.Req{method, path, headers, body}}:
      Some{body}

def parsed_body(g: Http.Got) -> Maybe<&1, Bytes.Bytes>:
  body_of(Http.parse.req(g))

def exact_fields(+f: Maybe<&2, Headers>, +m: String, +p: String, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat}, ok: fields_ok(f, n)) ->
    {parsed_body(Http.parse.fields(m, p, s, True{}, f)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  match f:
    case None{}:
      Head.absurd({None{} == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}, ok)
    case Some{+h}:
      (host, framing) = ok
      %Equal.sym(Bool, Http.has_header(h, "host"), True{}, host) :
        {parsed_body(Http.parse.host(m, p, h, s, Bool.or(False{}, _))) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
      Equal.cong(Http.Hold, Maybe<&1, Bytes.Bytes>, x => parsed_body(Http.parse.finish(m, p, h, x)), Http.parse.body(h, s), Http.HoldBody{s},
        exact_te(Http.has_header(h, "transfer-encoding"), h, s, n, len, framing))

def exact.start(+m: String, +p: String, +v: String, +headers: String, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat},
    em: {String.is_empty(m) == False{} : Bool},
    +ev: {String.eq(v, "HTTP/1.1") == True{} : Bool},
    ep: {Http.target_ok(p) == True{} : Bool},
    ef: fields_ok(Http.parse.headers.raw(headers), n)) ->
    {parsed_body(Http.parse.empty_method(m, p, v, headers, s, String.is_empty(m))) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  %Equal.sym(Bool, String.is_empty(m), False{}, em) :
    {parsed_body(Http.parse.empty_method(m, p, v, headers, s, _)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Bool, String.eq(v, "HTTP/1.1"), True{}, ev) :
    {parsed_body(Http.parse.ver(m, p, v, headers, s, Bool.or(_, String.eq(v, "HTTP/1.0")))) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Bool, String.eq(v, "HTTP/1.1"), True{}, ev) :
    {parsed_body(Http.parse.target(m, p, headers, s, _, Http.target_ok(p))) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Bool, Http.target_ok(p), True{}, ep) :
    {parsed_body(Http.parse.target(m, p, headers, s, True{}, _)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  exact_fields(Http.parse.headers.raw(headers), m, p, s, n, len, ef)

def exact.target(+m: String, +p: String, +v: String, +headers: String, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat},
    em: {String.is_empty(m) == False{} : Bool},
    ev: {String.eq(v, "HTTP/1.1") == True{} : Bool},
    ok: {Http.target_ok(p) == True{} : Bool} & fields_ok(Http.parse.headers.raw(headers), n)) ->
    {parsed_body(Http.parse.start3((m, p, v), headers, s)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  (ep, ef) = ok
  exact.start(m, p, v, headers, s, n, len, em, ev, ep, ef)

def exact.version(+m: String, +p: String, +v: String, +headers: String, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat},
    em: {String.is_empty(m) == False{} : Bool},
    ok: {String.eq(v, "HTTP/1.1") == True{} : Bool} &
      {Http.target_ok(p) == True{} : Bool} & fields_ok(Http.parse.headers.raw(headers), n)) ->
    {parsed_body(Http.parse.start3((m, p, v), headers, s)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  (ev, r) = ok
  exact.target(m, p, v, headers, s, n, len, em, ev, r)

def exact.path(+m: String, pv: String & String, +headers: String, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat}, ok: line_parts_ok(m, pv, headers, n)) ->
    {parsed_body(Http.parse.start3((m, pv), headers, s)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  (+p, +v) = pv
  (em, r) = ok
  exact.version(m, p, v, headers, s, n, len, em, r)

def exact.line(mpv: String & String & String, +headers: String, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat}, ok: line_ok(mpv, headers, n)) ->
    {parsed_body(Http.parse.start3(mpv, headers, s)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  (m, pv) = mpv
  exact.path(m, pv, headers, s, n, len, ok)

def exact.lines(pieces: String & String, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat}, ok: pieces_ok(pieces, n)) ->
    {parsed_body(Http.parse.lines(pieces, s)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  (line, headers) = pieces
  exact.line(Http.start_line(line), headers, s, n, len, ok)

def exact.wire(+head: String, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat},
    boundary: {Head.ends(head, 0, False{}) == True{} : Bool}, ok: header_ok(head, n)) ->
    {body_of(Http.parse(head ++ s)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  %Equal.sym(String & String & Bool, Http.split_at_blank.flag.go(head ++ s, head ++ s, 0n, 0, False{}),
      (head, s, True{}), Head.split(head, s, boundary)) :
    {parsed_body(Http.parse.of(_)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  exact.lines(Http.parse.first(head, ""), s, n, len, ok)

def wire_head(method: String, target: String, host: String, headers: Headers, body: String) -> String:
  Http.encode_req.head(method, target, host, headers, Bytes.count(body, 0), True{})

def roundtrip(+m: String, +p: String, +host: String, +hs: Headers, +s: String, +limit: Nat,
    +bound: MNat.lt(Nat.add(Nat.add(String.length(wire_head(m, p, host, hs, s)), String.length(s)), 3n), limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)),
    octets: {Packed.mask(s) == s : String},
    frame: {Head.ends(Packed.mask(wire_head(m, p, host, hs, s)), 0, False{}) == True{} : Bool},
    valid: header_ok(Packed.mask(wire_head(m, p, host, hs, s)), Bytes.count(s, 0))) ->
    {body_of(Http.parse(Bytes.to_string(Http.encode_req(m, p, host, hs, Bytes.from_string(s))))) ==
      Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  +hd = wire_head(m, p, host, hs, s)
  +size = String.length(s)
  +sum = Nat.add(String.length(hd), size)
  +bb = MNat.lt_of_le_of_lt(Nat.add(size, 3n), Nat.add(sum, 3n), limit,
    MNat.add_le_add_right(size, sum, 3n, Packed.le_add_left(size, String.length(hd))), bound)
  +len = Equal.trans(Nat, U32.to_nat(Bytes.count(s, 0)), U32.to_nat(LocalBytes.count(s, 0)), size,
    Equal.sym(Nat, U32.to_nat(LocalBytes.count(s, 0)), U32.to_nat(Bytes.count(s, 0)),
      Equal.cong(U32, Nat, U32.to_nat, LocalBytes.count(s, 0), Bytes.count(s, 0), Hub.count(s, 0))),
    Packed.canonical_length(s, limit, bb, fits))
  %Equal.sym(String, Bytes.to_string(Bytes.append(Bytes.from_string(hd), Bytes.from_string(s))),
    Packed.mask(hd) ++ Packed.mask(s), Hub.append.string(hd, s, limit, bound, fits)) :
    {body_of(Http.parse(_)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(String, Packed.mask(s), s, octets) :
    {body_of(Http.parse(Packed.mask(hd) ++ _)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  exact.wire(Packed.mask(hd), s, Bytes.count(s, 0), len, frame, valid)
