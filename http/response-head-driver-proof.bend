import Base
import ./pure.bend as Http
import ./driver-cut-proof.bend as Cut
import ./head-read-proof.bend as Read
import ./packed-input-proof.bend as Input
import ./head-driver-proof.bend as Driver
import ../bytes/search-proof.bend as Search
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ../bits/field-proof.bend as Field
import bend-mathlib@0.8.0.0/bool.bend as MBool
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

def resume(+s: String, +t: String, +head: Bool, +k: U32, +limit: Nat,
    +size: Input.TextBound(s ++ t, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit),
    miss: {Search.seek(Packed.mask(s), Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.rv.step(False{}, head, Http.RvHead{Input.pack(s), k}, Bytes.from_string(t)) ==
      Http.rv.head(Http.hs.scan(10n, head, fresh(head, k, s ++ t))) : Http.Rt}:
  +sa = Input.prefix_bound(s, t, limit, size)
  +sb = Input.suffix_bound(s, t, limit, size)
  %Equal.sym(Bytes.Bytes, Bytes.from_string(t), Input.pack(t), Input.from_pack(t)) :
    {Http.rv.step(False{}, head, Http.RvHead{Input.pack(s), k}, _) == Http.rv.head(Http.hs.scan(10n, head, fresh(head, k, s ++ t))) : Http.Rt}
  %Read.append_pack(s, t, limit, size, fits) :
    {Http.rv.step(False{}, head, Http.RvHead{Input.pack(s), k}, Input.pack(t)) == Http.rv.head(Http.hs.scan(10n, head, Http.HsSeek{_, 0, k})) : Http.Rt}
  Driver.response_resume(Local.count(s, 0), Packed.from_string(s), Local.count(t, 0), Packed.from_string(t), head, k, limit,
    Input.from_canonical(s, limit, sa, fits), Input.from_canonical(t, limit, sb, fits),
    Input.sum_words(s, t, limit, size, fits), fits, room,
    (%Equal.sym(String, Bytes.to_string(Input.pack(s)), Packed.mask(s), Input.from_octets(s, limit, sa, fits)) :
      {Search.seek(_, Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}; miss))

# The scan can take at most nine more steps minus the interim heads already passed.
def Room(+f: Nat, +k: U32) -> Data:
  MNat.le(9n, Nat.add(f, U32.to_nat(k)))

def InterimCount(+k: U32) -> Data:
  MNat.le(U32.to_nat(k), 8n)

def reset_room(+k: U32) -> Room(10n, k):
  MNat.le_trans(9n, 10n, Nat.add(10n, U32.to_nat(k)), {==}, MNat.le_add_right(10n, U32.to_nat(k)))

def no_zero(+k: U32, count: InterimCount(k), room: Room(0n, k)) -> Empty:
  MBool.false_ne_true()(MNat.le_trans(9n, U32.to_nat(k), 8n, room, count))

def inc_word(+k: U32, h: MNat.lt(U32.to_nat(k), 8n)) ->
    {U32.to_nat(U32.add(k, 1)) == 1n+U32.to_nat(k) : Nat}:
  Packed.add_one_nat(k, MNat.lt_of_le_of_lt(1n+U32.to_nat(k), 8n, Lemmas.pow2(32n),
    MNat.succ_le_of_lt(U32.to_nat(k), 8n, h), Field.pow2_lt(3n, 32n, {==})))

def advance(+f: Nat, +k: U32, can_skip: {U32.is_lt(k, 8) == True{} : Bool}, room: Room(1n+f, k)) ->
    InterimCount(U32.add(k, 1)) & Room(f, U32.add(k, 1)):
  +kn = U32.to_nat(k)
  +ok : MNat.lt(kn, 8n) = (%Lemmas.u32_is_lt_nat(k, 8) : {_ == True{} : Bool}; can_skip)
  +inc = inc_word(k, ok)
  (%Equal.sym(Nat, U32.to_nat(U32.add(k, 1)), 1n+kn, inc) : MNat.le(_, 8n)
    MNat.succ_le_of_lt(kn, 8n, ok),
   (%Equal.sym(Nat, U32.to_nat(U32.add(k, 1)), 1n+kn, inc) : MNat.le(9n, Nat.add(f, _))
    %MNat.add_succ_sym(f, kn) : MNat.le(9n, _)
    room))
