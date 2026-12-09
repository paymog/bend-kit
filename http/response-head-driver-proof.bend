import Base
import ./pure.bend as Http
import ./driver-cut-proof.bend as Cut
import ./head-read-proof.bend as Read
import ./packed-input-proof.bend as Input
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def fresh(+head: Bool, +k: U32, +s: String) -> Http.Hs:
  Http.HsSeek{Input.pack(s), 0, k}

def parse(+s: String, +i: U32) -> Http.Frame:
  Http.parse.res.of(Http.split_at_blank(Read.Text(s, i)), False{}, True{})

def accepted(+head: Bool, +k: U32, +tail: String, frame: Http.Frame) -> Http.Hs:
  Http.hs.parsed(head, k, Bytes.from_string(tail), frame)

def miss(+head: Bool, +k: U32, +s: String,
    e: {Bytes.find.from(Input.pack(s), Http.head.blank(), 0) == (Input.pack(s), None{}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    {Http.hs.step(head, fresh(head, k, s)) == Http.HsWait{Input.pack(s), k} : Http.Hs}:
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Input.pack(s), Http.head.blank(), 0), (Input.pack(s), None{}), e) :
    {Http.hs.seek(head, k, Local.count(s, 0), _) == Http.HsWait{Input.pack(s), k} : Http.Hs}
  {==}

def cut(+s: String, +t: String, +i: U32, +head: Bool, +k: U32, +limit: Nat,
    +size: Input.TextBound(s ++ t, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit), +hit: Read.Hit(s, i)) ->
    {Http.hs.step(head, fresh(head, k, s)) == accepted(head, k, Read.Tail(s, i), parse(s, i)) : Http.Hs} &
    {Http.hs.step(head, fresh(head, k, s ++ t)) == accepted(head, k, Read.Tail(s, i) ++ t, parse(s, i)) : Http.Hs}:
  +a = Local.count(s, 0)
  +x = Packed.from_string(s)
  +b = Local.count(t, 0)
  +y = Packed.from_string(t)
  +sa = Input.prefix_bound(s, t, limit, size)
  +sb = Input.suffix_bound(s, t, limit, size)
  +ca = Input.from_canonical(s, limit, sa, fits)
  +cb = Input.from_canonical(t, limit, sb, fits)
  +rest = Read.Tail(s, i)
  +budget = Read.tail_bound(s, t, i, limit, size, fits)
  -new = Bytes.from_string(rest ++ t)
  -parsed = parse(s, i)
  -app = Bytes.append(Input.pack(s), Input.pack(t))
  (Cut.response_hit(a, x, i, head, k, limit, ca, Input.from_bounded(s, limit, sa, fits), fits, room, hit),
   (%Read.append_pack(s, t, limit, size, fits) :
      {Http.hs.step(head, Http.HsSeek{_, 0, k}) == Http.hs.parsed(head, k, new, parsed) : Http.Hs}
    %Read.visible_suffix(rest, t, limit, budget, fits) :
      {Http.hs.step(head, Http.HsSeek{app, 0, k}) == Http.hs.parsed(head, k, _, parsed) : Http.Hs}
    Cut.response_append(a, x, b, y, i, head, k, limit, ca, cb, Input.sum_words(s, t, limit, size, fits), fits, room, hit)))

def pending(+f: Nat, +head: Bool, -buf: Bytes.Bytes, +k: U32) ->
    {Http.hs.scan(f, head, Http.HsWait{buf, k}) == Http.HsWait{buf, k} : Http.Hs}:
  match f:
    case 0n:
      {==}
    case 1n+t:
      pending(t, head, buf, k)

def rejected(f: Nat, +head: Bool) ->
    {Http.hs.scan(f, head, Http.HsBad{}) == Http.HsBad{} : Http.Hs}:
  match f:
    case 0n:
      {==}
    case 1n+t:
      rejected(t, head)

def final(f: Nat, +head: Bool, -res: Http.Res, +rb: Http.Rb, -rest: Bytes.Bytes) ->
    {Http.hs.scan(f, head, Http.HsRes{res, rb, rest}) == Http.HsRes{res, rb, rest} : Http.Hs}:
  match f:
    case 0n:
      {==}
    case 1n+t:
      final(t, head, res, rb, rest)
