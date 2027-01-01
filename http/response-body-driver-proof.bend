import Base
import ./pure.bend as Http
import ./head-model.bend as Rules
import ./close-driver-proof.bend as Close
import ./chunk-response-run-proof.bend as Chunk
import ./chunk-proof.bend as Text
import ./serve-body-driver-proof.bend as Read
import ./fixed-response-proof.bend as Fixed
import ./response-len-proof.bend as Len
import ./packed-input-proof.bend as Input
import ./head-resume-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as Tree
import ../bytes/canonical-proof.bend as Canon
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Fields() -> Data:
  Http.Headers

def BodySplit(+reads: List<&2, String>, +s: String, +closed: Bool, +head: Bool, +status: U32, +fields: Fields(), +rb: Http.Rb, +m: Maybe<&2, U32>) -> Type:
  {Len.observe(reads, closed, head, Http.rv.body(m, Http.Res{status, fields, Bytes.new(0)}, rb, Bytes.from_string(s))) ==
    Len.observe(Nil{}, closed, head, Http.rv.body(m, Http.Res{status, fields, Bytes.new(0)}, rb, Bytes.from_string(s ++ Close.flatten(reads)))) : Http.Frame}

def done(+reads: List<&2, String>, +s: String, +closed: Bool, +head: Bool, +status: U32, +fields: Fields()) ->
    BodySplit(reads, s, closed, head, status, fields, Http.RbDone{}, None{}):
  match reads closed:
    case Nil{} False{}:
      {==}
    case Nil{} True{}:
      {==}
    case Con{x, rest} False{}:
      {==}
    case Con{x, rest} True{}:
      {==}

def bad(+reads: List<&2, String>, +s: String, +closed: Bool, +head: Bool, +status: U32, +fields: Fields()) ->
    BodySplit(reads, s, closed, head, status, fields, Http.RbBad{}, None{}):
  match reads closed:
    case Nil{} False{}:
      {==}
    case Nil{} True{}:
      {==}
    case Con{x, rest} False{}:
      {==}
    case Con{x, rest} True{}:
      {==}

def close_start(res: Http.Res) -> Http.Rt:
  Http.RtMore{Http.RvBody{res, Http.RbClose{}, Nil{}}}

def open_result(+head: Bool, -res: Http.Res, +reads: List<&2, String>, +s: String) ->
    {Len.observe(Con{s, reads}, False{}, head, close_start(res)) ==
      Len.observe(Con{s ++ Close.flatten(reads), Nil{}}, False{}, head, close_start(res)) : Http.Frame}:
  -a = Len.observe(Con{s, reads}, False{}, head, close_start(res))
  -b = Len.observe(Con{s ++ Close.flatten(reads), Nil{}}, False{}, head, close_start(res))
  Equal.trans(Http.Frame, a, Http.FrameMore{}, b, Close.close_reads(Con{s, reads}, False{}, head, res, Nil{}),
    Equal.sym(Http.Frame, b, Http.FrameMore{}, Close.close_reads(Con{s ++ Close.flatten(reads), Nil{}}, False{}, head, res, Nil{})))

def close_trim(+wire: String, -res: Http.Res, -b: Http.Frame,
    e: {b == Http.rt.frame(Http.rv.whole(res, Bytes.from_string(wire ++ ""), None{})) : Http.Frame}) ->
    {b == Http.rt.frame(Http.rv.whole(res, Bytes.from_string(wire), None{})) : Http.Frame}:
  %Text.append_nil(wire) : {b == Http.rt.frame(Http.rv.whole(res, Bytes.from_string(_), None{})) : Http.Frame}
  e

def closed_result(+head: Bool, -res: Http.Res, +reads: List<&2, String>, +s: String,
    +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), +size: Input.TextBound(s ++ Close.flatten(reads), limit)) ->
    {Len.observe(Con{s, reads}, True{}, head, close_start(res)) ==
      Len.observe(Con{s ++ Close.flatten(reads), Nil{}}, True{}, head, close_start(res)) : Http.Frame}:
  +wire = s ++ Close.flatten(reads)
  -a = Len.observe(Con{s, reads}, True{}, head, close_start(res))
  -b = Len.observe(Con{wire, Nil{}}, True{}, head, close_start(res))
  -answer = Http.rt.frame(Http.rv.whole(res, Bytes.from_string(wire), None{}))
  Equal.trans(Http.Frame, a, answer, b, Close.closed_reads(Con{s, reads}, head, res, limit, size, fits),
    Equal.sym(Http.Frame, b, answer,
      close_trim(wire, res, b, Close.closed_reads(Con{wire, Nil{}}, head, res, limit, Read.one_bound(wire, limit, size), fits))))

def close(closed: Bool, +reads: List<&2, String>, +s: String, +head: Bool, +status: U32, +fields: Fields(),
    +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), size: Input.TextBound(s ++ Close.flatten(reads), limit)) ->
    BodySplit(reads, s, closed, head, status, fields, Http.RbClose{}, None{}):
  match closed:
    case False{}:
      open_result(head, Http.Res{status, fields, Bytes.new(0)}, reads, s)
    case True{}:
      closed_result(head, Http.Res{status, fields, Bytes.new(0)}, reads, s, limit, fits, size)

def allocated(+reads: List<&2, String>, +s: String, +closed: Bool, +head: Bool, +status: U32, +fields: Fields(),
    +n: U32, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), +size: Input.TextBound(s ++ Close.flatten(reads), limit),
    dest: Head.Bounded(n, limit),
    +bounded: {U32.is_le(n, 4294967292) == True{} : Bool}) ->
    BodySplit(reads, s, closed, head, status, fields, Http.RbLen{n}, Some{n}):
  -res : Http.Res = Http.Res{status, fields, Bytes.new(0)}
  %Hub.alloc.model(n) :
    {Len.observe(reads, closed, head, Http.rl.feed(res, n, Bytes.Bytes{n, _}, Bytes.from_string(s))) ==
      Len.observe(Nil{}, closed, head, Http.rl.feed(res, n, Bytes.Bytes{n, _}, Bytes.from_string(s ++ Close.flatten(reads)))) : Http.Frame}
  Len.reads_from(reads, s, closed, head, status, fields, n, n, Packed.alloc(n), limit,
    (%Equal.sym(Array<U32>, Tree.reify(U32, Packed.alloc(n)), Local.alloc(n), Packed.fresh_bridge(Local.depth(Local.words(n)))) :
      {Local.canonical(Local.Bytes{n, _}) == True{} : Bool}
      Canon.canonical_new(n, bounded)),
    dest, fits, MNat.le_refl(U32.to_nat(n)), size)

# Only a chunk decoder at its initial state can come from the response head.
def initial(rb: Http.Rb) -> Data:
  match rb:
    case Http.RbChunk{st}:
      {st == Http.dc.start() : Http.Dc}
    case _:
      Unit

def classified(m: Maybe<&2, Http.Rb>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{rb}:
      initial(rb)

def content_length.zero(zero: Bool, +n: U32) ->
    classified(Some{Bool.pick(Http.Rb, zero, Http.RbDone{}, Http.RbLen{n})}):
  match zero:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def content_length(+present: Bool, +m: Maybe<&2, U32>) ->
    classified(Bool.pick(Maybe<&2, Http.Rb>, present, Http.rb.cl(m), Some{Http.RbClose{}})):
  match present m:
    case False{} _:
      Unit{}
    case True{} None{}:
      Unit{}
    case True{} Some{k}:
      q = U32.is_zero(k)
      content_length.zero(q, k)

def transfer_encoding(chunk: Bool) ->
    classified(Some{Bool.pick(Http.Rb, chunk, Http.RbChunk{Http.dc.start()}, Http.RbClose{})}):
  match chunk:
    case False{}:
      Unit{}
    case True{}:
      {==}

def transfer(cl: Bool, +fields: Fields()) -> classified(Rules.rb.te(fields, cl)):
  match cl:
    case True{}:
      Unit{}
    case False{}:
      transfer_encoding(String.eq(String.to_lower(Http.header.last(fields, "transfer-encoding")), "chunked"))

def framing(te: Bool, +fields: Fields()) -> classified(Rules.rb.len(fields, te)):
  match te:
    case True{}:
      transfer(Http.has_header(fields, "content-length"), fields)
    case False{}:
      content_length(Http.has_header(fields, "content-length"), Http.parse_u32(Http.header(fields, "content-length")))

def from_head(nobody: Bool, +fields: Fields()) -> classified(Rules.rb.of(fields, nobody)):
  match nobody:
    case True{}:
      Unit{}
    case False{}:
      framing(Http.has_header(fields, "transfer-encoding"), fields)

def narrow(+n: U32, +cap: U32, +top: U32, +limit: Nat, +h: MNat.le(U32.to_nat(n), U32.to_nat(cap)),
    room: Head.Bounded(cap, limit), word: {U32.is_le(cap, top) == True{} : Bool}) ->
    Head.Bounded(n, limit) & {U32.is_le(n, top) == True{} : Bool}:
  +upper = U32.to_nat(top)
  (MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(n), 3n), Nat.add(U32.to_nat(cap), 3n), limit,
     MNat.add_le_add_right(U32.to_nat(n), U32.to_nat(cap), 3n, h), room),
   (%Lemmas.u32_le_nat_sym(n, top) : {_ == True{} : Bool}
    MNat.le_trans(U32.to_nat(n), U32.to_nat(cap), upper, h,
      (%Lemmas.u32_is_le_nat(cap, top) : {_ == True{} : Bool}; word))))

def allocated_with(+reads: List<&2, String>, +s: String, +closed: Bool, +head: Bool, +status: U32, +fields: Fields(),
    +n: U32, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), size: Input.TextBound(s ++ Close.flatten(reads), limit),
    room: Head.Bounded(n, limit) & {U32.is_le(n, 4294967292) == True{} : Bool}) ->
    BodySplit(reads, s, closed, head, status, fields, Http.RbLen{n}, Some{n}):
  (dst, word) = room
  allocated(reads, s, closed, head, status, fields, n, limit, fits, size, dst, word)

def len_body(big: Bool, +reads: List<&2, String>, +s: String, +closed: Bool, +head: Bool, +status: U32, +fields: Fields(),
    +n: U32, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), size: Input.TextBound(s ++ Close.flatten(reads), limit),
    m: {Http.rb.buf(Http.RbLen{n}) == Bool.pick(Maybe<&2, U32>, big, None{}, Some{n}) : Maybe<&2, U32>},
    margin: {big == False{} : Bool} -> Head.Bounded(n, limit) & {U32.is_le(n, 4294967292) == True{} : Bool}) ->
    BodySplit(reads, s, closed, head, status, fields, Http.RbLen{n}, Http.rb.buf(Http.RbLen{n})):
  match big:
    case True{}:
      %Equal.sym(Maybe<&2, U32>, Http.rb.buf(Http.RbLen{n}), None{}, m) :
        BodySplit(reads, s, closed, head, status, fields, Http.RbLen{n}, _)
      Fixed.collapse(reads, s, closed, head, status, fields, n, limit, fits, size)
    case False{}:
      %Equal.sym(Maybe<&2, U32>, Http.rb.buf(Http.RbLen{n}), Some{n}, m) :
        BodySplit(reads, s, closed, head, status, fields, Http.RbLen{n}, _)
      allocated_with(reads, s, closed, head, status, fields, n, limit, fits, size, margin({==}))

def len_choice(+n: U32, big: Bool, e: {U32.is_lt(Http.fetch.max.bytes(), n) == big : Bool}) ->
    {Http.rb.buf(Http.RbLen{n}) == Bool.pick(Maybe<&2, U32>, big, None{}, Some{n}) : Maybe<&2, U32>}:
  %e : {Http.rb.buf(Http.RbLen{n}) == Bool.pick(Maybe<&2, U32>, _, None{}, Some{n}) : Maybe<&2, U32>}
  {==}

def collapse(rb: Http.Rb, +reads: List<&2, String>, +s: String, +closed: Bool, +head: Bool, +status: U32, +fields: Fields(),
    +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), size: Input.TextBound(s ++ Close.flatten(reads), limit),
    active: initial(rb),
    lengths: @n:U32 -> {U32.is_lt(Http.fetch.max.bytes(), n) == False{} : Bool} ->
      Head.Bounded(n, limit) & {U32.is_le(n, 4294967292) == True{} : Bool}) ->
    BodySplit(reads, s, closed, head, status, fields, rb, Http.rb.buf(rb)):
  match rb:
    case Http.RbLen{+n}:
      +big = U32.is_lt(Http.fetch.max.bytes(), n)
      len_body(big, reads, s, closed, head, status, fields, n, limit, fits, size, len_choice(n, big, {==}), lengths(n))
    case Http.RbChunk{+st}:
      %Equal.sym(Http.Dc, st, Http.dc.start(), active) :
        BodySplit(reads, s, closed, head, status, fields, Http.RbChunk{_}, None{})
      Chunk.collapse(reads, s, closed, head, status, fields, limit, fits, size)
    case Http.RbClose{}:
      close(closed, reads, s, head, status, fields, limit, fits, size)
    case Http.RbDone{}:
      done(reads, s, closed, head, status, fields)
    case Http.RbBad{}:
      bad(reads, s, closed, head, status, fields)

def add_margin(+n: U32, +larger: U32, +p: Nat,
    h: MNat.le(U32.to_nat(n), U32.to_nat(U32.sub(larger, 3))),
    +three: MNat.le(U32.to_nat(3), U32.to_nat(larger)), max: MNat.lt(U32.to_nat(larger), p)) -> Head.Bounded(n, p):
  +big = U32.to_nat(larger)
  +small = U32.to_nat(n)
  +minus = U32.to_nat(U32.sub(larger, 3))
  +plain = Nat.sub(big, 3n)
  +cap : {Nat.add(minus, 3n) == big : Nat} =
    (%Equal.sym(Nat, minus, plain, Lemmas.u32_sub_nat(larger, 3, three)) : {Nat.add(_, 3n) == big : Nat}
      MNat.sub_add_cancel(big, 3n, three))
  MNat.lt_of_le_of_lt(Nat.add(small, 3n), big, p,
    (%cap : MNat.le(Nat.add(small, 3n), _)
      MNat.add_le_add_right(small, minus, 3n, h)), max)

def word_le(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) ->
    MNat.le(U32.to_nat(a), U32.to_nat(b)):
  %Lemmas.u32_is_le_nat(a, b) : {_ == True{} : Bool}
  h

def cap_room() -> Head.Bounded(Http.fetch.max.bytes(), Lemmas.pow2(32n)):
  add_margin(Http.fetch.max.bytes(), 33554432, Lemmas.pow2(32n),
    word_le(Http.fetch.max.bytes(), U32.sub(33554432, 3), {==}),
    word_le(3, 33554432, {==}),
    Lemmas.u32_to_nat_lt(33554432))

def length_room(+n: U32, +limit: Nat, cap: Head.Bounded(Http.fetch.max.bytes(), limit),
    small: {U32.is_lt(Http.fetch.max.bytes(), n) == False{} : Bool}) ->
    Head.Bounded(n, limit) & {U32.is_le(n, 4294967292) == True{} : Bool}:
  narrow(n, Http.fetch.max.bytes(), 4294967292, limit,
    MNat.le_of_not_lt(U32.to_nat(Http.fetch.max.bytes()), U32.to_nat(n),
      (%Lemmas.u32_is_lt_nat(Http.fetch.max.bytes(), n) : {_ == False{} : Bool}; small)),
    cap, {==})
