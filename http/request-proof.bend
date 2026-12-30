import Base
import ./pure.bend as Http
import ./head-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/bytes.bend as LocalBytes
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Headers() -> Data:
  Http.Headers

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

def fields_ok(+h: Headers, -n: U32) -> Type:
  {Http.has_header(h, "host") == True{} : Bool} &
  length_ok(Http.has_header(h, "transfer-encoding"), h, n)

def head_ok(h: Http.Head, -n: U32) -> Type:
  match h:
    case Http.HeadBad{}:
      Empty
    case Http.Head{m, p, v, +headers}:
      {String.is_empty(m) == False{} : Bool} &
      {String.eq(v, "HTTP/1.1") == True{} : Bool} &
      {Http.target_ok(p) == True{} : Bool} & fields_ok(headers, n)

def header_ok(head: String, -n: U32) -> Type:
  head_ok(Http.head.read(Bytes.from_string(head)), n)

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

def exact_fields(+h: Headers, +m: String, +p: String, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat}, ok: fields_ok(h, n)) ->
    {parsed_body(Http.parse.fields(m, p, s, True{}, h)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  (host, framing) = ok
  %Equal.sym(Bool, Http.has_header(h, "host"), True{}, host) :
    {parsed_body(Http.parse.host(m, p, h, s, Bool.or(False{}, _))) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  Equal.cong(Http.Hold, Maybe<&1, Bytes.Bytes>, x => parsed_body(Http.parse.finish(m, p, h, x)), Http.parse.body(h, s), Http.HoldBody{s},
    exact_te(Http.has_header(h, "transfer-encoding"), h, s, n, len, framing))

def exact.start(+m: String, +p: String, +v: String, +headers: Headers, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat},
    em: {String.is_empty(m) == False{} : Bool},
    +ev: {String.eq(v, "HTTP/1.1") == True{} : Bool},
    ep: {Http.target_ok(p) == True{} : Bool},
    ef: fields_ok(headers, n)) ->
    {parsed_body(Http.parse.empty_method(m, p, v, headers, s, String.is_empty(m))) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  %Equal.sym(Bool, String.is_empty(m), False{}, em) :
    {parsed_body(Http.parse.empty_method(m, p, v, headers, s, _)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Bool, String.eq(v, "HTTP/1.1"), True{}, ev) :
    {parsed_body(Http.parse.ver(m, p, v, headers, s, Bool.or(_, String.eq(v, "HTTP/1.0")))) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Bool, String.eq(v, "HTTP/1.1"), True{}, ev) :
    {parsed_body(Http.parse.target(m, p, headers, s, _, Http.target_ok(p))) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Bool, Http.target_ok(p), True{}, ep) :
    {parsed_body(Http.parse.target(m, p, headers, s, True{}, _)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  exact_fields(headers, m, p, s, n, len, ef)

def exact.lines(h: Http.Head, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat}, ok: head_ok(h, n)) ->
    {parsed_body(Http.parse.lines(h, s)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  match h:
    case Http.HeadBad{}:
      Head.absurd({None{} == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}, ok)
    case Http.Head{+m, +p, +v, +headers}:
      (em, (ev, (ep, ef))) = ok
      exact.start(m, p, v, headers, s, n, len, em, ev, ep, ef)

def exact.wire(+head: String, +s: String, +n: U32,
    len: {U32.to_nat(n) == String.length(s) : Nat},
    +boundary: {Head.ends(head, 0, False{}) == True{} : Bool}, ok: header_ok(head, n)) ->
    {body_of(Http.parse(head ++ s)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  +size = Bytes.count(head, 0)
  %Equal.sym(U32 & String & Bool, Http.cut.head(head ++ s, False{}, 0, 0, 0, False{}),
      (size, s, True{}), Head.split(head, s, boundary)) :
    {parsed_body(Http.parse.of(head ++ s, _)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Bytes.Bytes, Http.packed.head(head ++ s, size), Bytes.from_string(head), Head.pack(head, s, boundary)) :
    {parsed_body(Http.parse.lines(Http.head.read(_), s)) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
  exact.lines(Http.head.read(Bytes.from_string(head)), s, n, len, ok)

def wire_head(method: String, target: String, host: String, headers: Headers, body: String) -> String:
  Http.encode_req.head(method, target, host, headers, Bytes.count(body, 0), True{})

# Counting and writing fragments agree with packing their sanitized text.
def count.step(+drop: Bool, +c: U32, +s: String, +n: U32) ->
    {Bytes.count(s, Bool.pick(U32, drop, n, (n + 1 : U32))) == Bytes.count(Http.sanitize.cons(Chr{c}, s, drop), n) : U32}:
  match drop:
    case True{}:
      {==}
    case False{}:
      {==}

def count.part(+s: String, +field: Bool, +tail: String, +n: U32) ->
    {Bytes.count(tail, Http.part.count(s, field, n)) == Bytes.count(Http.part.text(s, field, tail), n) : U32}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +d = Http.part.drop(field, c)
      +next = Bool.pick(U32, d, n, (n + 1 : U32))
      Equal.trans(U32, Bytes.count(tail, Http.part.count(t, field, next)), Bytes.count(Http.part.text(t, field, tail), next),
        Bytes.count(Http.part.text(s, field, tail), n), count.part(t, field, tail, next), count.step(d, c, Http.part.text(t, field, tail), n))

def count.parts(+xs: Http.Parts, +n: U32) ->
    {Http.parts.count(xs, n) == Bytes.count(Http.parts.text(xs), n) : U32}:
  match xs:
    case Http.EndParts{}:
      {==}
    case Http.Part{+s, +field, +t}:
      +next = Http.part.count(s, field, n)
      Equal.trans(U32, Http.parts.count(t, next), Bytes.count(Http.parts.text(t), next), Bytes.count(Http.parts.text(xs), n),
        count.parts(t, next), count.part(s, field, Http.parts.text(t), n))

def finish(r: Http.Packer, s: String) -> Array<U32>:
  Http.Packer{a, i, w} = r
  Bytes.from.go(s, a, i, w)

def write.step(+drop: Bool, -a: Array<U32>, +i: U32, +w: U32, +c: U32, +s: String) ->
    {finish(Http.part.step(drop, Http.Packer{a, i, w}, c), s) == finish(Http.Packer{a, i, w}, Http.sanitize.cons(Chr{c}, s, drop)) : Array<U32>}:
  match drop:
    case True{}:
      {==}
    case False{}:
      {==}

# Pass the tail proof forward so only one step consumes the affine buffer.
def write.part(+s: String, +field: Bool, +xs: Http.Parts, r: Http.Packer,
    ih: @q:Http.Packer -> {Http.parts.write(xs, q) == finish(q, Http.parts.text(xs)) : Array<U32>}) ->
    {Http.parts.write(xs, Http.part.write(s, field, r)) == finish(r, Http.part.text(s, field, Http.parts.text(xs))) : Array<U32>}:
  match s:
    case SNil{}:
      ih(r)
    case SCon{Chr{+c}, +t}:
      Http.Packer{a, +i, +w} = r
      +d = Http.part.drop(field, c)
      +tail = Http.parts.text(xs)
      Equal.trans(Array<U32>, Http.parts.write(xs, Http.part.write(s, field, Http.Packer{a, i, w})),
        finish(Http.part.step(d, Http.Packer{a, i, w}, c), Http.part.text(t, field, tail)), finish(Http.Packer{a, i, w}, Http.part.text(s, field, tail)),
        write.part(t, field, xs, Http.part.step(d, Http.Packer{a, i, w}, c), ih), write.step(d, a, i, w, c, Http.part.text(t, field, tail)))

def write.parts(+xs: Http.Parts, r: Http.Packer) ->
    {Http.parts.write(xs, r) == finish(r, Http.parts.text(xs)) : Array<U32>}:
  match xs:
    case Http.EndParts{}:
      Http.Packer{a, i, w} = r
      {==}
    case Http.Part{s, field, +t}:
      write.part(s, field, t, r, q => write.parts(t, q))

def write.bytes(+xs: Http.Parts) -> {Http.parts.bytes(xs) == Bytes.from_string(Http.parts.text(xs)) : Bytes.Bytes}:
  +n = Http.parts.count(xs, 0)
  %count.parts(xs, 0) : {Http.parts.bytes(xs) == Bytes.Bytes{_, Bytes.from.go(Http.parts.text(xs), Bytes.alloc(_), 0, 0)} : Bytes.Bytes}
  Equal.cong(Array<U32>, Bytes.Bytes, a => Bytes.Bytes{n, a}, Http.parts.write(xs, Http.Packer{Bytes.alloc(n), 0, 0}),
    Bytes.from.go(Http.parts.text(xs), Bytes.alloc(n), 0, 0), write.parts(xs, Http.Packer{Bytes.alloc(n), 0, 0}))

def roundtrip(+m: String, +p: String, +host: String, +hs: Headers, +s: String, +limit: Nat,
    +bound: MNat.lt(Nat.add(Nat.add(String.length(wire_head(m, p, host, hs, s)), String.length(s)), 3n), limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)),
    octets: {Packed.mask(s) == s : String},
    frame: {Head.ends(Packed.mask(wire_head(m, p, host, hs, s)), 0, False{}) == True{} : Bool},
    valid: header_ok(Packed.mask(wire_head(m, p, host, hs, s)), Bytes.count(s, 0))) ->
    {body_of(Http.parse(Bytes.to_string(Http.encode_req(m, p, host, hs, Bytes.from_string(s))))) ==
      Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}:
  +hd = wire_head(m, p, host, hs, s)
  +parts = Http.encode_req.parts(m, p, host, hs, Bytes.count(s, 0), True{})
  %Equal.sym(Bytes.Bytes, Http.parts.bytes(parts), Bytes.from_string(hd), write.bytes(parts)) :
    {body_of(Http.parse(Bytes.to_string(Bytes.append(_, Bytes.from_string(s))))) == Some{Bytes.from_string(s)} : Maybe<&1, Bytes.Bytes>}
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
