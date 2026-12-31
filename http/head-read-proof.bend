import Base
import ./pure.bend as Http
import ./head-model.bend as Rules
import ./driver-cut-proof.bend as Cut
import ./packed-input-proof.bend as Input
import ./serve-body-driver-proof.bend as Body
import ./serve-proof.bend as Serve
import ./close-driver-proof.bend as Close
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as Model
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Tail(+s: String, +i: U32) -> String:
  Cut.tail_text(Local.count(s, 0), Packed.from_string(s), U32.add(i, 4))

def Text(+s: String, +i: U32) -> Http.Head:
  Cut.head_text(Local.count(s, 0), Packed.from_string(s), U32.add(i, 4))

def Hit(+s: String, +i: U32) -> Data:
  {Bytes.find.from(Input.pack(s), Http.head.blank(), 0) == (Input.pack(s), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}

def tail_bound(+s: String, +tail: String, +i: U32, +limit: Nat, +size: Input.TextBound(s ++ tail, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n))) -> Input.TextBound(Tail(s, i) ++ tail, limit):
  +w = U32.to_nat(U32.add(i, 4))
  +src = Bytes.to_string(Input.pack(s))
  +len = String.length(s)
  +rest = String.length(tail)
  +old = Input.prefix_bound(s, tail, limit, size)
  +len_src = Equal.trans(Nat, String.length(src), String.length(Packed.mask(s)), len,
    Equal.cong(String, Nat, String.length, src, Packed.mask(s), Input.from_octets(s, limit, old, fits)), Packed.mask_length(s))
  +len_cut = Equal.trans(Nat, String.length(Tail(s, i)), Nat.sub(String.length(src), w), Nat.sub(len, w),
    Model.length_drop(w, src), Equal.cong(Nat, Nat, x => Nat.sub(x, w), String.length(src), len, len_src))
  %Equal.sym(Nat, String.length(Tail(s, i) ++ tail), Nat.add(String.length(Tail(s, i)), rest), Packed.length_append(Tail(s, i), tail)) : MNat.lt(Nat.add(_, 3n), limit)
  %Equal.sym(Nat, String.length(Tail(s, i)), Nat.sub(len, w), len_cut) : MNat.lt(Nat.add(Nat.add(_, rest), 3n), limit)
  MNat.lt_of_le_of_lt(Nat.add(Nat.add(Nat.sub(len, w), rest), 3n), Nat.add(Nat.add(len, rest), 3n), limit,
    MNat.add_le_add_right(Nat.add(Nat.sub(len, w), rest), Nat.add(len, rest), 3n,
      MNat.add_le_add_right(Nat.sub(len, w), len, rest, MNat.sub_le(len, w))), Input.split_bound(s, tail, limit, size))


def repack_suffix(+a: String, +b: String, +out: String,
    old: {Bytes.append(Bytes.from_string(a), Bytes.from_string(out)) == Bytes.from_string(a ++ out) : Bytes.Bytes},
    new: {Bytes.append(Bytes.from_string(a), Bytes.from_string(b)) == Bytes.from_string(a ++ b) : Bytes.Bytes},
    eq: {Bytes.from_string(out) == Bytes.from_string(b) : Bytes.Bytes}) ->
    {Bytes.from_string(a ++ out) == Bytes.from_string(a ++ b) : Bytes.Bytes}:
  %old : {_ == Bytes.from_string(a ++ b) : Bytes.Bytes}
  %new : {Bytes.append(Bytes.from_string(a), Bytes.from_string(out)) == _ : Bytes.Bytes}
  Equal.cong(Bytes.Bytes, Bytes.Bytes, x => Bytes.append(Bytes.from_string(a), x), Bytes.from_string(out), Bytes.from_string(b), eq)

def visible_suffix(+a: String, +b: String, +limit: Nat, +size: Input.TextBound(a ++ b, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.from_string(a ++ Bytes.to_string(Input.pack(b))) == Bytes.from_string(a ++ b) : Bytes.Bytes}:
  +out = Bytes.to_string(Input.pack(b))
  +sb = Input.suffix_bound(a, b, limit, size)
  +same = Input.from_octets(b, limit, sb, fits)
  +len = Equal.trans(Nat, String.length(out), String.length(Packed.mask(b)), String.length(b),
    Equal.cong(String, Nat, String.length, out, Packed.mask(b), same), Packed.mask_length(b))
  +ob : Input.TextBound(a ++ out, limit) = (
    %Equal.sym(Nat, String.length(a ++ out), Nat.add(String.length(a), String.length(out)), Packed.length_append(a, out)) : MNat.lt(Nat.add(_, 3n), limit)
    %Equal.sym(Nat, String.length(out), String.length(b), len) : MNat.lt(Nat.add(Nat.add(String.length(a), _), 3n), limit)
    Input.split_bound(a, b, limit, size))
  repack_suffix(a, b, out, Input.append(a, out, limit, ob, fits), Input.append(a, b, limit, size, fits),
    Equal.trans(Bytes.Bytes, Bytes.from_string(out), Input.pack(b), Bytes.from_string(b),
      Input.canonical_repack(Local.count(b, 0), Packed.from_string(b), limit, Input.from_canonical(b, limit, sb, fits),
        Input.from_bounded(b, limit, sb, fits), fits),
      Equal.sym(Bytes.Bytes, Bytes.from_string(b), Input.pack(b), Input.from_pack(b))))

def append_pack(+s: String, +t: String, +limit: Nat, bound: Input.TextBound(s ++ t, limit),
    fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.append(Input.pack(s), Input.pack(t)) == Input.pack(s ++ t) : Bytes.Bytes}:
  %Input.from_pack(s) : {Bytes.append(_, Input.pack(t)) == Input.pack(s ++ t) : Bytes.Bytes}
  %Input.from_pack(t) : {Bytes.append(Bytes.from_string(s), _) == Input.pack(s ++ t) : Bytes.Bytes}
  %Input.from_pack(s ++ t) : {Bytes.append(Bytes.from_string(s), Bytes.from_string(t)) == _ : Bytes.Bytes}
  Input.append(s, t, limit, bound, fits)

def request_result(+xs: Serve.Pieces(), +max: Nat, +cap: U32, -a: Http.Turn, -b: Http.Turn, -c: Http.Turn, -d: Http.Turn,
    left: {a == b : Http.Turn}, right: {c == d : Http.Turn},
    eq: {Http.sv.frame.go(xs, max, cap, b) == Http.sv.frame.go(Nil{}, max, cap, d) : Serve.Answer()}) ->
    {Http.sv.frame.go(xs, max, cap, a) == Http.sv.frame.go(Nil{}, max, cap, c) : Serve.Answer()}:
  %Equal.sym(Http.Turn, a, b, left) : {Http.sv.frame.go(xs, max, cap, _) == Http.sv.frame.go(Nil{}, max, cap, c) : Serve.Answer()}
  %Equal.sym(Http.Turn, c, d, right) : {Http.sv.frame.go(xs, max, cap, b) == Http.sv.frame.go(Nil{}, max, cap, _) : Serve.Answer()}
  eq

def request_append_result(+max: Nat, +cap: U32, +v11: Bool, -g: Http.Got, -src: Bytes.Bytes, -app: Bytes.Bytes,
    -orig: Bytes.Bytes, -rest: Bytes.Bytes,
    a: {app == src : Bytes.Bytes},
    cut: {Http.sv.head.at(max, cap, 0, app) == Rules.parsed(max, v11, orig, g) : Http.Turn},
    b: {orig == rest : Bytes.Bytes}) ->
    {Http.sv.head.at(max, cap, 0, src) == Rules.parsed(max, v11, rest, g) : Http.Turn}:
  %a : {Http.sv.head.at(max, cap, 0, _) == Rules.parsed(max, v11, rest, g) : Http.Turn}
  %b : {Http.sv.head.at(max, cap, 0, app) == Rules.parsed(max, v11, _, g) : Http.Turn}
  cut


def request_hit(+s: String, +xs: Serve.Pieces(), +i: U32, +max: Nat, +cap: U32, +limit: Nat,
    +size: Input.TextBound(Body.Join(s, xs), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit), +small: {U32.is_lt(cap, U32.add(i, 4)) == False{} : Bool},
    +hit: Hit(s, i)) ->
    {Http.sv.frame.go(xs, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(s))) ==
      Http.sv.frame.go(Nil{}, max, cap, Http.sv.head.at(max, cap, 0, Input.pack(Body.Join(s, xs)))) : Serve.Answer()}:
  +a = Local.count(s, 0)
  +x = Packed.from_string(s)
  +tail = Close.flatten(xs)
  +b = Local.count(tail, 0)
  +y = Packed.from_string(tail)
  +sa = Input.prefix_bound(s, tail, limit, size)
  +sb = Input.suffix_bound(s, tail, limit, size)
  +ca = Input.from_canonical(s, limit, sa, fits)
  +cb = Input.from_canonical(tail, limit, sb, fits)
  +txt = Text(s, i)
  +suffix = Tail(s, i)
  +budget = tail_bound(s, tail, i, limit, size, fits)
  +v11 = Http.req.v11(txt)
  -got = Http.parse.whole(txt)
  -app = Bytes.append(Input.pack(s), Input.pack(tail))
  -first = Http.sv.head.at(max, cap, 0, Input.pack(s))
  -parsed = Rules.parsed(max, v11, Bytes.from_string(suffix), got)
  -full = Http.sv.head.at(max, cap, 0, Input.pack(Body.Join(s, xs)))
  -final = Rules.parsed(max, v11, Bytes.from_string(suffix ++ tail), got)
  request_result(xs, max, cap, first, parsed, full, final,
    Cut.request_hit(a, x, i, max, cap, limit, ca, Input.from_bounded(s, limit, sa, fits), fits, room, small, hit),
    request_append_result(max, cap, v11, got, Input.pack(Body.Join(s, xs)), app,
      Bytes.from_string(suffix ++ Bytes.to_string(Input.pack(tail))), Bytes.from_string(suffix ++ tail),
      append_pack(s, tail, limit, size, fits),
      Cut.request_append(a, x, b, y, i, max, cap, limit, ca, cb, Input.sum_words(s, tail, limit, size, fits), fits, room, small, hit),
      visible_suffix(suffix, tail, limit, budget, fits)),
    Body.parsed(Http.parse.whole(txt), suffix, xs, max, cap, v11, limit, fits, budget))
