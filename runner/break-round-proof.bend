import Base
import ./model.bend as R
import ./break-proof.bend as B
import ./record-text-proof.bend as Text
import ./utf8-proof.bend as UTF8
import ../encoding/utf8-roundtrip-proof.bend as Unicode
import ../encoding/utf8-spec.bend as Spec
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/lane-proof.bend as Lane
import ../bytes/hub-proof.bend as Hub
import ../bits/array-proof.bend as ArrayProof
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-encoding@0.5.0.3/encoding.bend as Encoding
import bend-kit-retry@0.3.0.0/retry.bend as Retry
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def mask.join(+a: String, +b: String, ea: {Packed.mask(a) == a : String}, eb: {Packed.mask(b) == b : String}) ->
    {Packed.mask(a ++ b) == a ++ b : String}:
  %Equal.sym(String, Packed.mask(a ++ b), Packed.mask(a) ++ Packed.mask(b), Text.mask.concat(a, b)) : {_ == a ++ b : String}
  %Equal.sym(String, Packed.mask(a), a, ea) : {_ ++ Packed.mask(b) == a ++ b : String}
  %Equal.sym(String, Packed.mask(b), b, eb) : {a ++ _ == a ++ b : String}
  {==}

def nats.mask(+xs: List<&2, Nat>) -> {Packed.mask(Text.nats(xs)) == Text.nats(xs) : String}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      mask.join(Text.wide(x), Text.nats(rest), Text.mask.wide(x), nats.mask(rest))

def state.mask(+b: Retry.State) -> {Packed.mask(B.state.text(b)) == B.state.text(b) : String}:
  match b:
    case Retry.CircuitClosed{+xs}:
      mask.join(Text.word(0), Text.word(B.count(xs)) ++ Text.nats(xs), Lane.mask_lanes(4n, 0),
        mask.join(Text.word(B.count(xs)), Text.nats(xs), Lane.mask_lanes(4n, B.count(xs)), nats.mask(xs)))
    case Retry.CircuitOpen{+v}:
      mask.join(Text.word(1), Text.wide(v), Lane.mask_lanes(4n, 1), Text.mask.wide(v))
    case Retry.CircuitHalf{+v}:
      mask.join(Text.word(2), Text.wide(v), Lane.mask_lanes(4n, 2), Text.mask.wide(v))

def key.mask(+key: String, valid: Spec.scalars(key)) -> {Packed.mask(B.key.text(key)) == B.key.text(key) : String}:
  +s = Spec.encode(key)
  +k = Local.count(s, 0)
  mask.join(Text.word(13) ++ Text.word(k), s, mask.join(Text.word(13), Text.word(k), Lane.mask_lanes(4n, 13), Lane.mask_lanes(4n, k)), Unicode.mask(key, valid))

def header.text(+key: String, +b: Retry.State) ->
    {B.wire.text(key, b) == Text.word(13) ++ (Text.word(Local.count(Spec.encode(key), 0)) ++ (Spec.encode(key) ++ B.state.text(b))) : String}:
  +tag = Text.word(13)
  +s = Spec.encode(key)
  +count = Text.word(Local.count(s, 0))
  +body = B.state.text(b)
  Equal.trans(String, B.wire.text(key, b), (tag ++ count) ++ (s ++ body), tag ++ (count ++ (s ++ body)),
    Packed.append_assoc(tag ++ count, s, body), Packed.append_assoc(tag, count, s ++ body))

def state.min(+b: Retry.State) -> N.le(4n, String.length(B.state.text(b))):
  match b:
    case Retry.CircuitClosed{+xs}:
      N.le_add_right(4n, String.length(Text.word(B.count(xs)) ++ Text.nats(xs)))
    case Retry.CircuitOpen{+v}:
      N.le_add_right(4n, String.length(Text.wide(v)))
    case Retry.CircuitHalf{+v}:
      N.le_add_right(4n, String.length(Text.wide(v)))

def wire.min(+key: String, +b: Retry.State) -> N.le(12n, String.length(B.wire.text(key, b))):
  +a = String.length(B.key.text(key))
  +c = String.length(B.state.text(b))
  %Equal.sym(Nat, String.length(B.wire.text(key, b)), Nat.add(a, c), Packed.length_append(B.key.text(key), B.state.text(b))) : N.le(12n, _)
  N.le_trans(12n, Nat.add(8n, c), Nat.add(a, c), N.add_le_add_left(4n, c, 8n, state.min(b)),
    N.add_le_add_right(8n, a, c, N.le_add_right(8n, String.length(Spec.encode(key)))))

def decode.finish(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +n: U32, +t: Tree.Tree<U32>, +at: U32, +k: String, +x: Retry.State,
    ok: N.le(12n, U32.to_nat(n)),
    tag: {Bytes.get.u32le(Bytes.Bytes{n, Tree.reify(U32, t)}, 0) ==
      (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{13}) : Bytes.Bytes & Maybe<&2, U32>},
    key: {R.rd.key()(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, 4}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}, k)} : Maybe<&1, R.Rd & String>},
    brk: {R.rd.brk(U32.to_nat((n / 4 + 1 : U32)))(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, x)} : Maybe<&1, R.Rd & Retry.State>}) ->
    {R.decode(~A, ~pdec, Bytes.Bytes{n, Tree.reify(U32, t)}) == Some{R.Break{k, x}} : Maybe<&2, R.Op<A>>}:
  -b : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  +fuel = U32.to_nat((n / 4 + 1 : U32))
  -out : Maybe<&2, R.Op<A>> = Some{R.Break{k, x}}
  +en : {U32.is_ge(n, 12) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_ge(n, 12), Nat.is_le(12n, U32.to_nat(n)), L.u32_ge_le(n, 12)) : {_ == True{} : Bool}; ok)
  %Equal.sym(Bool, U32.is_ge(n, 12), True{}, en) : {R.decode.len(~A, ~pdec, _, n, b) == out : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get.u32le(b, 0), (b, Some{13}), tag) :
    {R.decode.tag(~A, ~pdec, n, R.get.u32(_)) == out : Maybe<&2, R.Op<A>>}
  %Equal.sym(Maybe<&1, R.Rd & String>, R.rd.key()(R.Rd{b, 4}), Some{(R.Rd{b, at}, k)}, key) :
    {R.rd.done(R.Op<A>, n, R.Dec.next(String, R.Op<A>, _, name => R.Dec.bind(Retry.State, R.Op<A>, R.rd.brk(fuel), s => R.Dec.pure(R.Op<A>, R.Break{name, s})))) == out :
      Maybe<&2, R.Op<A>>}
  %Equal.sym(Maybe<&1, R.Rd & Retry.State>, R.rd.brk(fuel)(R.Rd{b, at}), Some{(R.Rd{b, n}, x)}, brk) :
    {R.rd.done(R.Op<A>, n, R.Dec.next(Retry.State, R.Op<A>, _, s => R.Dec.pure(R.Op<A>, R.Break{k, s}))) == out : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bool, U32.is_eq(n, n), True{}, ArrayProof.u32_eq_refl(n)) : {Bool.pick(Maybe<&2, R.Op<A>>, _, out, None{}) == out : Maybe<&2, R.Op<A>>}
  {==}

def fuel(+n: U32) -> Nat:
  U32.to_nat((n / 4 + 1 : U32))

type Rep<+key: String, +b: Retry.State, +limit: Nat> is Type:
  Rep{scalar: Spec.scalars(key), bound: N.lt(Nat.add(String.length(B.wire.text(key, b)), 3n), limit),
    numeric: B.state.rep(fuel(Local.count(B.wire.text(key, b), 0)), b)}

def decode.packed(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +n: U32, +t: Tree.Tree<U32>, +key: String, +b: Retry.State, +limit: Nat,
    +hk: N.lt(Nat.add(String.length(Spec.encode(key)), 3n), limit), +valid: Spec.scalars(key),
    v: B.View<n, t, limit, B.wire.text(key, b)>, h: B.state.rep(fuel(n), b)) ->
    {R.decode(~A, ~pdec, Bytes.Bytes{n, Tree.reify(U32, t)}) == Some{R.Break{key, b}} : Maybe<&2, R.Op<A>>}:
  B.View{+hu, +hn, +hc, +et, +en} = v
  +whole = B.wire.text(key, b)
  +s = Spec.encode(key)
  +pre = B.key.text(key)
  +body = B.state.text(b)
  +k = Local.count(s, 0)
  +p = Packed.from_string(s)
  +kw = Text.word(k)
  +tag = Text.word(13)
  +kt = Local.to_string(Text.from(s))
  +prefix = kw ++ (s ++ body)
  +nt = U32.to_nat(n)
  +at = U32.add(8, k)
  +ek = Packed.canonical_length(s, limit, hk, hu)
  +bound : N.lt(Nat.add(U32.to_nat(k), 3n), limit) =
    (%Equal.sym(Nat, U32.to_nat(k), String.length(s), ek) : N.lt(Nat.add(_, 3n), limit); hk)
  +ktxt = Equal.trans(String, kt, Packed.mask(s), s, Text.text(s, limit, hk, hu), Unicode.mask(key, valid))
  +et0 = Equal.trans(String, Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}), whole, tag ++ prefix, et, header.text(key, b))
  +et1 : {Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) == tag ++ (kw ++ (kt ++ body)) : String} =
    (%Equal.sym(String, kt, s, ktxt) : {Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) == tag ++ (kw ++ (_ ++ body)) : String}; et0)
  +ok : N.le(12n, nt) = (%Equal.sym(Nat, nt, String.length(whole), en) : N.le(12n, _); wire.min(key, b))
  tag_read = B.read.word(n, t, 0, SNil{}, 13, prefix, limit, hu, hn, hc, et0, {==}, N.le_trans(4n, 12n, nt, {==}, ok))
  +fit : N.le(Nat.add(8n, U32.to_nat(k)), nt) =
    (%Equal.sym(Nat, U32.to_nat(k), String.length(s), ek) : N.le(Nat.add(8n, _), nt)
     B.prefix.fits(nt, pre, body, en))
  +safe = N.lt_of_le_of_lt(Nat.add(8n, U32.to_nat(k)), Nat.add(nt, 3n), limit,
    N.le_trans(Nat.add(8n, U32.to_nat(k)), nt, Nat.add(nt, 3n), fit, N.le_add_right(nt, 3n)), hn)
  +end : {U32.to_nat(at) == String.length(pre) : Nat} =
    (%ek : {U32.to_nat(at) == 8n+_ : Nat}; B.add(8, k, limit, safe, hu))
  +small : N.lt(Nat.add(String.length(s), 0n), limit) =
    (%Equal.sym(Nat, Nat.add(String.length(s), 0n), String.length(s), N.add_zero(String.length(s))) : N.lt(_, limit)
     N.lt_of_le_of_lt(String.length(s), Nat.add(String.length(s), 3n), limit, N.le_add_right(String.length(s), 3n), hk))
  -buf : Bytes.Bytes = Bytes.Bytes{k, Tree.reify(U32, p)}
  +pack = Equal.trans(Bytes.Bytes, buf, Bytes.from_string(s), Encoding.utf8.encode(key),
    Equal.sym(Bytes.Bytes, Bytes.from_string(s), buf, Hub.from_string.tree(s)),
    Equal.sym(Bytes.Bytes, Encoding.utf8.encode(key), Bytes.from_string(s), UTF8.packed(key, limit, hu, small)))
  decode.finish(~A, ~pdec, n, t, at, key, b, ok, tag_read,
    B.key.round(n, t, k, p, key, body, limit, hu, hn, bound, hc, Text.canon(s, limit, hk, hu), fit, et1, pack, hk, valid),
    B.state.read(n, t, at, pre, b, fuel(n), limit, end, B.View{hu, hn, hc, et, en}, h))

def round(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +key: String, +b: Retry.State, +limit: Nat,
    +hu: N.le(limit, L.pow2(32n)), rep: Rep<key, b, limit>) ->
    {R.decode(~A, ~pdec, R.encode(~A, ~penc, R.Break{key, b})) == Some{R.Break{key, b}} : Maybe<&2, R.Op<A>>}:
  Rep{+valid, +h, hr} = rep
  +s = Spec.encode(key)
  +pre = B.key.text(key)
  +body = B.state.text(b)
  +whole = B.wire.text(key, b)
  +n = Local.count(whole, 0)
  +t = Packed.from_string(whole)
  +hk = Text.suffix.bound(Text.word(13) ++ Text.word(Local.count(s, 0)), s, limit, Text.prefix.bound(pre, body, limit, h))
  %Equal.sym(Bytes.Bytes, R.encode(~A, ~penc, R.Break{key, b}), Bytes.from_string(whole), B.encode.text(~A, ~penc, key, b, limit, h, hu)) :
    {R.decode(~A, ~pdec, _) == Some{R.Break{key, b}} : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(whole), Bytes.Bytes{n, Tree.reify(U32, t)}, Hub.from_string.tree(whole)) :
    {R.decode(~A, ~pdec, _) == Some{R.Break{key, b}} : Maybe<&2, R.Op<A>>}
  decode.packed(~A, ~pdec, n, t, key, b, limit, hk, valid,
    B.view(whole, limit, h, hu, mask.join(pre, body, key.mask(key, valid), state.mask(b))), hr)
