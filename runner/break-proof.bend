import Base
import ./model.bend as R
import ./codec-proof.bend as Codec
import ./payload-proof.bend as Payload
import ./enqueue-proof.bend as Enqueue
import ./utf8-proof.bend as UTF8
import ./record-text-proof.bend as Text
import ../bytes/hub-proof.bend as Hub
import ../bytes/bytes.bend as Local
import ../bytes/lane-proof.bend as Lane
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/slice-proof.bend as Slice
import ../encoding/utf8-spec.bend as Spec
import ../lemmas/array.bend as Tree
import bend-kit-encoding@0.5.0.3/encoding.bend as Encoding
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-retry@0.3.0.0/retry.bend as Retry
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Break's numeric fields can begin at any byte offset after the UTF-8 key.
def prev(+i: U32, +p: Nat, +e: {U32.to_nat(i) == 1n+p : Nat}) -> {U32.to_nat(U32.sub(i, 1)) == p : Nat}:
  +bound : N.le(1n, U32.to_nat(i)) = (%Equal.sym(Nat, U32.to_nat(i), 1n+p, e) : N.le(1n, _); N.le_add_right(1n, p))
  %Equal.sym(Nat, U32.to_nat(U32.sub(i, 1)), Nat.sub(U32.to_nat(i), 1n), L.u32_sub_nat(i, 1, bound)) : {_ == p : Nat}
  %Equal.sym(Nat, U32.to_nat(i), 1n+p, e) : {Nat.sub(_, 1n) == p : Nat}
  N.sub_zero(p)

def add(+a: U32, +b: U32, +limit: Nat, h: N.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), limit), hu: N.le(limit, L.pow2(32n))) ->
    {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  L.u32_add_nat(a, b, N.lt_of_lt_of_le(Nat.add(U32.to_nat(a), U32.to_nat(b)), limit, L.pow2(32n), h, hu))

def next.four(+at: U32, +limit: Nat, h: N.lt(Nat.add(U32.to_nat(at), 4n), limit), hu: N.le(limit, L.pow2(32n))) ->
    {U32.to_nat(U32.add(at, 4)) == 4n+U32.to_nat(at) : Nat}:
  %N.add_comm(U32.to_nat(at), 4n) : {U32.to_nat(U32.add(at, 4)) == _ : Nat}
  add(at, 4, limit, h, hu)

def lane.at(+p: String, +w: U32, +tail: String, +i: Nat, h: N.lt(i, 4n)) ->
    {Model.byte_at(p ++ (Lane.lanes(4n, w) ++ tail), Nat.add(i, String.length(p))) == Model.byte_at(Lane.lanes(4n, w), i) : U32}:
  +n = String.length(p)
  +ln = Lane.lanes(4n, w)
  %Equal.sym(U32, Model.byte_at(p ++ (ln ++ tail), Nat.add(i, n)), Model.byte_at(ln ++ tail, Nat.sub(Nat.add(i, n), n)),
    Model.byte_at_right(p, ln ++ tail, Nat.add(i, n), N.le_add_left(n, i))) : {_ == Model.byte_at(ln, i) : U32}
  %Equal.sym(Nat, Nat.sub(Nat.add(i, n), n), i, N.add_sub_cancel(i, n)) : {Model.byte_at(ln ++ tail, _) == Model.byte_at(ln, i) : U32}
  Model.byte_at_left(ln, tail, i, h)

def peek.lane(+n: U32, +t: Tree.Tree<U32>, +i: U32, +j: Nat, +p: String, +w: U32, +tail: String, +limit: Nat,
    hu: N.le(limit, L.pow2(32n)), hn: N.lt(Nat.add(U32.to_nat(n), 3n), limit), hi: N.lt(U32.to_nat(i), U32.to_nat(n)),
    hc: {Local.canonical(Local.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool},
    et: {Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) == p ++ (Lane.lanes(4n, w) ++ tail) : String},
    ei: {U32.to_nat(i) == Nat.add(j, String.length(p)) : Nat}, hj: N.lt(j, 4n)) ->
    {Packed.peek(t, i) == Model.byte_at(Lane.lanes(4n, w), j) : U32}:
  +txt = Local.to_string(Local.Bytes{n, Tree.reify(U32, t)})
  %Equal.sym(U32, Packed.peek(t, i), Model.byte_at(txt, U32.to_nat(i)), Payload.peek.text(n, t, i, limit, hc, hn, hu, hi)) :
    {_ == Model.byte_at(Lane.lanes(4n, w), j) : U32}
  %Equal.sym(String, txt, p ++ (Lane.lanes(4n, w) ++ tail), et) :
    {Model.byte_at(_, U32.to_nat(i)) == Model.byte_at(Lane.lanes(4n, w), j) : U32}
  %Equal.sym(Nat, U32.to_nat(i), Nat.add(j, String.length(p)), ei) :
    {Model.byte_at(p ++ (Lane.lanes(4n, w) ++ tail), _) == Model.byte_at(Lane.lanes(4n, w), j) : U32}
  lane.at(p, w, tail, j, hj)

def before(+i: U32, +p: Nat, +j: Nat, +n: Nat, eq: {U32.to_nat(i) == Nat.add(j, p) : Nat},
    h: N.lt(j, 4n), fit: N.le(Nat.add(4n, p), n)) -> N.lt(U32.to_nat(i), n):
  %Equal.sym(Nat, U32.to_nat(i), Nat.add(j, p), eq) : N.lt(_, n)
  N.lt_of_lt_of_le(Nat.add(j, p), Nat.add(4n, p), n, N.add_lt_add_right(j, 4n, p, h), fit)

def read.word(+n: U32, +t: Tree.Tree<U32>, +at: U32, +p: String, +w: U32, +tail: String, +limit: Nat,
    +hu: N.le(limit, L.pow2(32n)), +hn: N.lt(Nat.add(U32.to_nat(n), 3n), limit),
    +hc: {Local.canonical(Local.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool},
    +et: {Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) == p ++ (Lane.lanes(4n, w) ++ tail) : String},
    +ea: {U32.to_nat(at) == String.length(p) : Nat}, +fit: N.le(Nat.add(4n, String.length(p)), U32.to_nat(n))) ->
    {Bytes.get.u32le(Bytes.Bytes{n, Tree.reify(U32, t)}, at) ==
      (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{w}) : Bytes.Bytes & Maybe<&2, U32>}:
  +k = String.length(p)
  +nk = U32.to_nat(n)
  +next = U32.add(at, 4)
  +d = U32.sub(next, 1)
  +c = U32.sub(d, 1)
  +b = U32.sub(c, 1)
  +a = U32.sub(b, 1)
  +fits : N.le(Nat.add(U32.to_nat(at), 4n), nk) =
    (%Equal.sym(Nat, U32.to_nat(at), k, ea) : N.le(Nat.add(_, 4n), nk)
     %Equal.sym(Nat, Nat.add(k, 4n), Nat.add(4n, k), N.add_comm(k, 4n)) : N.le(_, nk)
     fit)
  +safe = N.lt_of_le_of_lt(Nat.add(U32.to_nat(at), 4n), Nat.add(nk, 3n), limit,
    N.le_trans(Nat.add(U32.to_nat(at), 4n), nk, Nat.add(nk, 3n), fits, N.le_add_right(nk, 3n)), hn)
  +en : {U32.to_nat(next) == 4n+k : Nat} =
    (%ea : {U32.to_nat(next) == 4n+_ : Nat}; next.four(at, limit, safe, hu))
  +ed = prev(next, 3n+k, en)
  +ec = prev(d, 2n+k, ed)
  +eb = prev(c, 1n+k, ec)
  +e0 = prev(b, k, eb)
  Enqueue.read.word(n, t, at, w, Enqueue.fits(n, at, fits),
    peek.lane(n, t, d, 3n, p, w, tail, limit, hu, hn, before(d, k, 3n, nk, ed, {==}, fit), hc, et, ed, {==}),
    peek.lane(n, t, c, 2n, p, w, tail, limit, hu, hn, before(c, k, 2n, nk, ec, {==}, fit), hc, et, ec, {==}),
    peek.lane(n, t, b, 1n, p, w, tail, limit, hu, hn, before(b, k, 1n, nk, eb, {==}, fit), hc, et, eb, {==}),
    peek.lane(n, t, a, 0n, p, w, tail, limit, hu, hn, before(a, k, 0n, nk, e0, {==}, fit), hc, et, e0, {==}))

def rd.u32(+n: U32, +t: Tree.Tree<U32>, +at: U32, +w: U32,
    e: {Bytes.get.u32le(Bytes.Bytes{n, Tree.reify(U32, t)}, at) ==
      (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{w}) : Bytes.Bytes & Maybe<&2, U32>}) ->
    {R.rd.u32()(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(at, 4)}, w)} : Maybe<&1, R.Rd & U32>}:
  -raw : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get.u32le(raw, at), (raw, Some{w}), e) :
    {R.rd.u32.got(at, _) == Some{(R.Rd{raw, U32.add(at, 4)}, w)} : Maybe<&1, R.Rd & U32>}
  {==}

def rd.cut(+n: U32, +t: Tree.Tree<U32>, +at: U32, +k: U32, -p: Bytes.Bytes,
    f: N.le(Nat.add(U32.to_nat(at), U32.to_nat(k)), U32.to_nat(n)),
    e: {Bytes.slice(Bytes.Bytes{n, Tree.reify(U32, t)}, at, k) == (Bytes.Bytes{n, Tree.reify(U32, t)}, p) : Bytes.Bytes & Bytes.Bytes}) ->
    {R.rd.cut(k)(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(at, k)}, p)} : Maybe<&1, R.Rd & Bytes.Bytes>}:
  -raw : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  +ok : {Bytes.fits(n, at, k) == True{} : Bool} =
    (%Equal.sym(Bool, Bytes.fits(n, at, k), Nat.is_le(Nat.add(U32.to_nat(at), U32.to_nat(k)), U32.to_nat(n)), L.u32_fits_nat(n, at, k)) :
      {_ == True{} : Bool}; f)
  %Equal.sym(Bool, Bytes.fits(n, at, k), True{}, ok) :
    {R.rd.cut.if(_, raw, at, k) == Some{(R.Rd{raw, U32.add(at, k)}, p)} : Maybe<&1, R.Rd & Bytes.Bytes>}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(raw, at, k), (raw, p), e) :
    {R.rd.cut.got(at, k, _) == Some{(R.Rd{raw, U32.add(at, k)}, p)} : Maybe<&1, R.Rd & Bytes.Bytes>}
  {==}

def rd.key(+n: U32, +t: Tree.Tree<U32>, +at: U32, +k: U32, +s: String, -p: Bytes.Bytes,
    e1: {Bytes.get.u32le(Bytes.Bytes{n, Tree.reify(U32, t)}, at) ==
      (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{k}) : Bytes.Bytes & Maybe<&2, U32>},
    f: N.le(Nat.add(U32.to_nat(U32.add(at, 4)), U32.to_nat(k)), U32.to_nat(n)),
    e2: {Bytes.slice(Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(at, 4), k) ==
      (Bytes.Bytes{n, Tree.reify(U32, t)}, p) : Bytes.Bytes & Bytes.Bytes},
    e3: {Encoding.utf8.decode(p) == s : String}) ->
    {R.rd.key()(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(U32.add(at, 4), k)}, s)} : Maybe<&1, R.Rd & String>}:
  +j = U32.add(at, 4)
  -raw : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  -ans : Maybe<&1, R.Rd & String> = Some{(R.Rd{raw, U32.add(j, k)}, s)}
  %Equal.sym(Maybe<&1, R.Rd & U32>, R.rd.u32()(R.Rd{raw, at}), Some{(R.Rd{raw, j}, k)}, rd.u32(n, t, at, k, e1)) :
    {R.Dec.next(U32, String, _, m => R.Dec.bind(Bytes.Bytes, String, R.rd.cut(m), octets => R.Dec.pure(String, Encoding.utf8.decode(octets)))) == ans : Maybe<&1, R.Rd & String>}
  %Equal.sym(Maybe<&1, R.Rd & Bytes.Bytes>, R.rd.cut(k)(R.Rd{raw, j}), Some{(R.Rd{raw, U32.add(j, k)}, p)}, rd.cut(n, t, j, k, p, f, e2)) :
    {R.Dec.next(Bytes.Bytes, String, _, octets => R.Dec.pure(String, Encoding.utf8.decode(octets))) == ans : Maybe<&1, R.Rd & String>}
  %e3 : {Some{(R.Rd{raw, U32.add(j, k)}, Encoding.utf8.decode(p))} == Some{(R.Rd{raw, U32.add(j, k)}, _)} : Maybe<&1, R.Rd & String>}
  {==}

def window.text(+pre: String, +key: String, +tail: String) ->
    {String.take(String.drop(pre ++ (key ++ tail), String.length(pre)), String.length(key)) == key : String}:
  +s = pre ++ (key ++ tail)
  +p = String.length(pre)
  +k = String.length(key)
  %Equal.sym(String, String.drop(s, p), Lane.drop_s(p, s), Slice.drop_bridge(s, p)) : {String.take(_, k) == key : String}
  %Equal.sym(String, Lane.drop_s(p, s), key ++ tail, Model.drop_append_len(pre, key ++ tail)) : {String.take(_, k) == key : String}
  %Equal.sym(String, String.take(key ++ tail, k), Model.take_s(k, key ++ tail), Slice.take_bridge(key ++ tail, k)) : {_ == key : String}
  Model.take_append_len(key, tail)

def key.round(+n: U32, +t: Tree.Tree<U32>, +k: U32, +p: Tree.Tree<U32>, +s: String, +tail: String, +limit: Nat,
    +hu: N.le(limit, L.pow2(32n)), +hn: N.lt(Nat.add(U32.to_nat(n), 3n), limit), +hp: N.lt(Nat.add(U32.to_nat(k), 3n), limit),
    +hc: {Local.canonical(Local.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool},
    +hpc: {Local.canonical(Local.Bytes{k, Tree.reify(U32, p)}) == True{} : Bool},
    +fit: N.le(Nat.add(8n, U32.to_nat(k)), U32.to_nat(n)),
    +et: {Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) ==
      Lane.lanes(4n, 13) ++ (Lane.lanes(4n, k) ++ (Local.to_string(Local.Bytes{k, Tree.reify(U32, p)}) ++ tail)) : String},
    ep: {Bytes.Bytes{k, Tree.reify(U32, p)} == Encoding.utf8.encode(s) : Bytes.Bytes},
    hs: N.lt(Nat.add(String.length(Spec.encode(s)), 3n), limit), valid: Spec.scalars(s)) ->
    {R.rd.key()(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, 4}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(8, k)}, s)} : Maybe<&1, R.Rd & String>}:
  +tag = Lane.lanes(4n, 13)
  +kw = Lane.lanes(4n, k)
  +kt = Local.to_string(Local.Bytes{k, Tree.reify(U32, p)})
  +txt = Local.to_string(Local.Bytes{n, Tree.reify(U32, t)})
  -buf : Bytes.Bytes = Bytes.Bytes{k, Tree.reify(U32, p)}
  +hl = N.le_trans(8n, Nat.add(8n, U32.to_nat(k)), U32.to_nat(n), N.le_add_right(8n, U32.to_nat(k)), fit)
  +e1 = read.word(n, t, 4, tag, k, kt ++ tail, limit, hu, hn, hc, et, {==}, hl)
  +w : {String.take(String.drop(txt, 8n), U32.to_nat(k)) == kt : String} =
    (%Equal.sym(String, txt, tag ++ (kw ++ (kt ++ tail)), et) : {String.take(String.drop(_, 8n), U32.to_nat(k)) == kt : String}
     %Packed.append_assoc(tag, kw, kt ++ tail) : {String.take(String.drop(_, 8n), U32.to_nat(k)) == kt : String}
     %Payload.byte.length(k, p, hpc, limit, hp, hu) : {String.take(String.drop((tag ++ kw) ++ (kt ++ tail), 8n), _) == kt : String}
     window.text(tag ++ kw, kt, tail))
  +e2 = Payload.slice.window(n, t, 8, k, p, limit, hn, hp, hu, hc, hpc, fit, w)
  +e3 : {Encoding.utf8.decode(buf) == s : String} =
    (%Equal.sym(Bytes.Bytes, buf, Encoding.utf8.encode(s), ep) : {Encoding.utf8.decode(_) == s : String}
     UTF8.round(s, limit, hu, hs, valid))
  rd.key(n, t, 4, k, s, buf, e1, fit, e2, e3)

def count(+xs: List<&2, Nat>) -> U32:
  U32.from_nat(List.length(&2, Nat, xs))

def state.text(b: Retry.State) -> String:
  match b:
    case Retry.CircuitClosed{+xs}:
      Text.word(0) ++ (Text.word(count(xs)) ++ Text.nats(xs))
    case Retry.CircuitOpen{v}:
      Text.word(1) ++ Text.wide(v)
    case Retry.CircuitHalf{v}:
      Text.word(2) ++ Text.wide(v)

def key.text(+key: String) -> String:
  (Text.word(13) ++ Text.word(Local.count(Spec.encode(key), 0))) ++ Spec.encode(key)

def wire.text(+key: String, b: Retry.State) -> String:
  key.text(key) ++ state.text(b)

def snap.short(+pre: String, +kind: U32, +v: Nat, +limit: Nat,
    +h: N.lt(Nat.add(String.length(pre ++ (Text.word(kind) ++ Text.wide(v))), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {R.snap.u64(R.snap.u32(Bytes.from_string(pre), kind), v) == Bytes.from_string(pre ++ (Text.word(kind) ++ Text.wide(v))) : Bytes.Bytes}:
  +mid = pre ++ Text.word(kind)
  +tail = Text.wide(v)
  +e = Packed.append_assoc(pre, Text.word(kind), tail)
  +bound : N.lt(Nat.add(String.length(mid ++ tail), 3n), limit) =
    (%Equal.sym(String, mid ++ tail, pre ++ (Text.word(kind) ++ tail), e) : N.lt(Nat.add(String.length(_), 3n), limit); h)
  %Equal.sym(Bytes.Bytes, R.snap.u32(Bytes.from_string(pre), kind), Bytes.from_string(mid), Text.snap.word(pre, kind, limit, Text.prefix.bound(mid, tail, limit, bound), hu)) :
    {R.snap.u64(_, v) == Bytes.from_string(pre ++ (Text.word(kind) ++ tail)) : Bytes.Bytes}
  %e : {R.snap.u64(Bytes.from_string(mid), v) == Bytes.from_string(_) : Bytes.Bytes}
  Text.snap.wide(mid, v, limit, bound, hu)

def snap.closed(+pre: String, +xs: List<&2, Nat>, +limit: Nat,
    +h: N.lt(Nat.add(String.length(pre ++ state.text(Retry.CircuitClosed{xs})), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {R.snap.brk(Bytes.from_string(pre), Retry.CircuitClosed{xs}) == Bytes.from_string(pre ++ state.text(Retry.CircuitClosed{xs})) : Bytes.Bytes}:
  +c = count(xs)
  +p0 = pre ++ Text.word(0)
  +p1 = p0 ++ Text.word(c)
  +tail = Text.nats(xs)
  +e0 = Packed.append_assoc(pre, Text.word(0), Text.word(c) ++ tail)
  +e1 = Packed.append_assoc(p0, Text.word(c), tail)
  +bound : N.lt(Nat.add(String.length(p1 ++ tail), 3n), limit) =
    (%Equal.sym(String, p1 ++ tail, p0 ++ (Text.word(c) ++ tail), e1) : N.lt(Nat.add(String.length(_), 3n), limit)
     %Equal.sym(String, p0 ++ (Text.word(c) ++ tail), pre ++ state.text(Retry.CircuitClosed{xs}), e0) : N.lt(Nat.add(String.length(_), 3n), limit)
     h)
  +b1 = Text.prefix.bound(p1, tail, limit, bound)
  +b0 = Text.prefix.bound(p0, Text.word(c), limit, b1)
  %Equal.sym(Bytes.Bytes, R.snap.u32(Bytes.from_string(pre), 0), Bytes.from_string(p0), Text.snap.word(pre, 0, limit, b0, hu)) :
    {R.snap.nats(xs, R.snap.u32(_, c)) == Bytes.from_string(pre ++ state.text(Retry.CircuitClosed{xs})) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, R.snap.u32(Bytes.from_string(p0), c), Bytes.from_string(p1), Text.snap.word(p0, c, limit, b1, hu)) :
    {R.snap.nats(xs, _) == Bytes.from_string(pre ++ state.text(Retry.CircuitClosed{xs})) : Bytes.Bytes}
  %e0 : {R.snap.nats(xs, Bytes.from_string(p1)) == Bytes.from_string(_) : Bytes.Bytes}
  %e1 : {R.snap.nats(xs, Bytes.from_string(p1)) == Bytes.from_string(_) : Bytes.Bytes}
  Text.snap.nats(xs, p1, limit, bound, hu)

def snap.state(+pre: String, +b: Retry.State, +limit: Nat,
    +h: N.lt(Nat.add(String.length(pre ++ state.text(b)), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {R.snap.brk(Bytes.from_string(pre), b) == Bytes.from_string(pre ++ state.text(b)) : Bytes.Bytes}:
  match b:
    case Retry.CircuitClosed{xs}:
      snap.closed(pre, xs, limit, h, hu)
    case Retry.CircuitOpen{v}:
      snap.short(pre, 1, v, limit, h, hu)
    case Retry.CircuitHalf{v}:
      snap.short(pre, 2, v, limit, h, hu)

def snap.key(+key: String, +limit: Nat, +h: N.lt(Nat.add(String.length(key.text(key)), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {R.snap.key(R.snap.u32(Bytes.new(0), 13), key) == Bytes.from_string(key.text(key)) : Bytes.Bytes}:
  +s = Spec.encode(key)
  +len = Local.count(s, 0)
  +tag = Text.word(13)
  +pre = tag ++ Text.word(len)
  +hp = Text.prefix.bound(pre, s, limit, h)
  +hs = Text.suffix.bound(pre, s, limit, h)
  +base : N.lt(Nat.add(String.length(s), 0n), limit) =
    (%Equal.sym(Nat, Nat.add(String.length(s), 0n), String.length(s), N.add_zero(String.length(s))) : N.lt(_, limit)
     N.lt_of_le_of_lt(String.length(s), Nat.add(String.length(s), 3n), limit, N.le_add_right(String.length(s), 3n), hs))
  %Equal.sym(Bytes.Bytes, Encoding.utf8.encode(key), Bytes.from_string(s), UTF8.packed(key, limit, hu, base)) :
    {R.snap.key.bytes(R.snap.u32(Bytes.new(0), 13), _) == Bytes.from_string(key.text(key)) : Bytes.Bytes}
  %Hub.count(s, 0) :
    {Bytes.append(R.snap.u32(R.snap.u32(Bytes.new(0), 13), _), Bytes.from_string(s)) == Bytes.from_string(key.text(key)) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, R.snap.u32(Bytes.new(0), 13), Bytes.from_string(tag), Text.word.pack(13, limit, Text.prefix.bound(tag, Text.word(len), limit, hp), hu)) :
    {Bytes.append(R.snap.u32(_, len), Bytes.from_string(s)) == Bytes.from_string(key.text(key)) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, R.snap.u32(Bytes.from_string(tag), len), Bytes.from_string(pre), Text.snap.word(tag, len, limit, hp, hu)) :
    {Bytes.append(_, Bytes.from_string(s)) == Bytes.from_string(key.text(key)) : Bytes.Bytes}
  Text.append(pre, s, limit, hu, Text.plus.bound(pre, s, limit, h))

def encode.text(~A: Data, ~penc: A -> Bytes.Bytes, +key: String, +b: Retry.State, +limit: Nat,
    +h: N.lt(Nat.add(String.length(wire.text(key, b)), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {R.encode(~A, ~penc, R.Break{key, b}) == Bytes.from_string(wire.text(key, b)) : Bytes.Bytes}:
  +pre = key.text(key)
  %Equal.sym(Bytes.Bytes, R.snap.key(R.snap.u32(Bytes.new(0), 13), key), Bytes.from_string(pre),
    snap.key(key, limit, Text.prefix.bound(pre, state.text(b), limit, h), hu)) :
    {R.snap.brk(_, b) == Bytes.from_string(wire.text(key, b)) : Bytes.Bytes}
  snap.state(pre, b, limit, h, hu)

type View<+n: U32, +t: Tree.Tree<U32>, +limit: Nat, +s: String> is Data:
  View{fit: N.le(limit, L.pow2(32n)), bound: N.lt(Nat.add(U32.to_nat(n), 3n), limit),
    canon: {Local.canonical(Local.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool},
    text: {Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) == s : String},
    len: {U32.to_nat(n) == String.length(s) : Nat}}

def relayout(+n: U32, +t: Tree.Tree<U32>, +limit: Nat, +s: String, +u: String, v: View<n, t, limit, s>, e: {s == u : String}) ->
    View<n, t, limit, u>:
  %e : View<n, t, limit, _>
  v

def view(+s: String, +limit: Nat, +bound: N.lt(Nat.add(String.length(s), 3n), limit),
    +hu: N.le(limit, L.pow2(32n)), h: {Packed.mask(s) == s : String}) ->
    View<Local.count(s, 0), Packed.from_string(s), limit, s>:
  +n = Local.count(s, 0)
  +en = Packed.canonical_length(s, limit, bound, hu)
  View{hu, (%Equal.sym(Nat, U32.to_nat(n), String.length(s), en) : N.lt(Nat.add(_, 3n), limit); bound),
    Text.canon(s, limit, bound, hu),
    Equal.trans(String, Local.to_string(Text.from(s)), Packed.mask(s), s, Text.text(s, limit, bound, hu), h), en}

def word.pos(+p: String, +w: U32) -> {String.length(p ++ Text.word(w)) == 4n+String.length(p) : Nat}:
  %Equal.sym(Nat, String.length(p ++ Text.word(w)), Nat.add(String.length(p), 4n), Packed.length_append(p, Text.word(w))) :
    {_ == 4n+String.length(p) : Nat}
  N.add_comm(String.length(p), 4n)

def prefix.fits(+n: Nat, +p: String, +tail: String, e: {n == String.length(p ++ tail) : Nat}) ->
    N.le(String.length(p), n):
  %Equal.sym(Nat, n, String.length(p ++ tail), e) : N.le(String.length(p), _)
  %Equal.sym(Nat, String.length(p ++ tail), Nat.add(String.length(p), String.length(tail)), Packed.length_append(p, tail)) :
    N.le(String.length(p), _)
  N.le_add_right(String.length(p), String.length(tail))

def word.bounds(+n: Nat, +p: String, +w: U32, +tail: String,
    e: {n == String.length(p ++ (Text.word(w) ++ tail)) : Nat}) -> N.le(4n+String.length(p), n):
  %word.pos(p, w) : N.le(_, n)
  prefix.fits(n, p ++ Text.word(w), tail,
    Equal.trans(Nat, n, String.length(p ++ (Text.word(w) ++ tail)), String.length((p ++ Text.word(w)) ++ tail), e,
      Equal.cong(String, Nat, String.length, p ++ (Text.word(w) ++ tail), (p ++ Text.word(w)) ++ tail,
        Equal.sym(String, (p ++ Text.word(w)) ++ tail, p ++ (Text.word(w) ++ tail), Packed.append_assoc(p, Text.word(w), tail)))))

def word.read(+n: U32, +t: Tree.Tree<U32>, +at: U32, +p: String, +w: U32, +tail: String, +limit: Nat,
    ea: {U32.to_nat(at) == String.length(p) : Nat}, v: View<n, t, limit, p ++ (Text.word(w) ++ tail)>) ->
    {R.rd.u32()(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(at, 4)}, w)} : Maybe<&1, R.Rd & U32>}:
  View{hu, hn, hc, et, en} = v
  rd.u32(n, t, at, w, read.word(n, t, at, p, w, tail, limit, hu, hn, hc, et, ea, word.bounds(U32.to_nat(n), p, w, tail, en)))

def word.next(+n: U32, +t: Tree.Tree<U32>, +at: U32, +p: String, +w: U32, +tail: String, +limit: Nat,
    +ea: {U32.to_nat(at) == String.length(p) : Nat}, v: View<n, t, limit, p ++ (Text.word(w) ++ tail)>) ->
    {U32.to_nat(U32.add(at, 4)) == String.length(p ++ Text.word(w)) : Nat}:
  View{hu, hn, hc, et, en} = v
  +k = U32.to_nat(at)
  +q = U32.to_nat(n)
  +fits : N.le(Nat.add(k, 4n), q) =
    (%Equal.sym(Nat, Nat.add(k, 4n), Nat.add(4n, k), N.add_comm(k, 4n)) : N.le(_, q)
     %Equal.sym(Nat, k, String.length(p), ea) : N.le(4n+_, q)
     word.bounds(q, p, w, tail, en))
  +safe = N.lt_of_le_of_lt(Nat.add(k, 4n), Nat.add(q, 3n), limit,
    N.le_trans(Nat.add(k, 4n), q, Nat.add(q, 3n), fits, N.le_add_right(q, 3n)), hn)
  %Equal.sym(Nat, String.length(p ++ Text.word(w)), 4n+String.length(p), word.pos(p, w)) :
    {U32.to_nat(U32.add(at, 4)) == _ : Nat}
  %ea : {U32.to_nat(U32.add(at, 4)) == 4n+_ : Nat}
  next.four(at, limit, safe, hu)

def rd.nat(+n: U32, +t: Tree.Tree<U32>, +at: U32, +lo: U32, +hi: U32,
    e0: {R.rd.u32()(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(at, 4)}, lo)} : Maybe<&1, R.Rd & U32>},
    e1: {R.rd.u32()(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(at, 4)}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(U32.add(at, 4), 4)}, hi)} : Maybe<&1, R.Rd & U32>}) ->
    {R.rd.u64()(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(U32.add(at, 4), 4)}, Codec.nat.join(R.W(), lo, hi))} : Maybe<&1, R.Rd & Nat>}:
  -b : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  +j = U32.add(at, 4)
  -out : Maybe<&1, R.Rd & Nat> = Some{(R.Rd{b, U32.add(j, 4)}, Codec.nat.join(R.W(), lo, hi))}
  %Equal.sym(Maybe<&1, R.Rd & U32>, R.rd.u32()(R.Rd{b, at}), Some{(R.Rd{b, j}, lo)}, e0) :
    {R.Dec.next(U32, Nat, _, v => R.Dec.bind(U32, Nat, R.rd.u32(), w => R.Dec.pure(Nat, R.rd.u64.of(v, w)))) == out : Maybe<&1, R.Rd & Nat>}
  %Equal.sym(Maybe<&1, R.Rd & U32>, R.rd.u32()(R.Rd{b, j}), Some{(R.Rd{b, U32.add(j, 4)}, hi)}, e1) :
    {R.Dec.next(U32, Nat, _, w => R.Dec.pure(Nat, R.rd.u64.of(lo, w))) == out : Maybe<&1, R.Rd & Nat>}
  {==}

def wide.view(+n: U32, +t: Tree.Tree<U32>, +p: String, +x: Nat, +tail: String, +limit: Nat,
    v: View<n, t, limit, p ++ (Text.wide(x) ++ tail)>) ->
    View<n, t, limit, p ++ (Text.word(Text.lo(x)) ++ (Text.word(Text.hi(x)) ++ tail))>:
  +a = Text.word(Text.lo(x))
  +b = Text.word(Text.hi(x))
  relayout(n, t, limit, p ++ ((a ++ b) ++ tail), p ++ (a ++ (b ++ tail)), v,
    Equal.cong(String, String, s => p ++ s, (a ++ b) ++ tail, a ++ (b ++ tail), Packed.append_assoc(a, b, tail)))

def wide.read(+n: U32, +t: Tree.Tree<U32>, +at: U32, +p: String, +x: Nat, +tail: String, +limit: Nat,
    +ea: {U32.to_nat(at) == String.length(p) : Nat}, +v: View<n, t, limit, p ++ (Text.wide(x) ++ tail)>,
    hx: Codec.nat.representable(R.W(), x)) ->
    {R.rd.u64()(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(U32.add(at, 4), 4)}, x)} : Maybe<&1, R.Rd & Nat>}:
  +w0 = Text.lo(x)
  +w1 = Text.hi(x)
  +p1 = p ++ Text.word(w0)
  +rest = Text.word(w1) ++ tail
  +v0 = wide.view(n, t, p, x, tail, limit, v)
  +v1 = relayout(n, t, limit, p ++ (Text.word(w0) ++ rest), p1 ++ rest, v0,
    Equal.sym(String, p1 ++ rest, p ++ (Text.word(w0) ++ rest), Packed.append_assoc(p, Text.word(w0), rest)))
  %Codec.nat.join.words(R.W(), x, hx) :
    {R.rd.u64()(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(U32.add(at, 4), 4)}, _)} : Maybe<&1, R.Rd & Nat>}
  rd.nat(n, t, at, w0, w1, word.read(n, t, at, p, w0, rest, limit, ea, v0),
    word.read(n, t, U32.add(at, 4), p1, w1, tail, limit, word.next(n, t, at, p, w0, rest, limit, ea, v0), v1))

def wide.next(+n: U32, +t: Tree.Tree<U32>, +at: U32, +p: String, +x: Nat, +tail: String, +limit: Nat,
    +ea: {U32.to_nat(at) == String.length(p) : Nat}, +v: View<n, t, limit, p ++ (Text.wide(x) ++ tail)>) ->
    {U32.to_nat(U32.add(U32.add(at, 4), 4)) == String.length(p ++ Text.wide(x)) : Nat}:
  +w0 = Text.lo(x)
  +w1 = Text.hi(x)
  +p1 = p ++ Text.word(w0)
  +rest = Text.word(w1) ++ tail
  +v0 = wide.view(n, t, p, x, tail, limit, v)
  +v1 = relayout(n, t, limit, p ++ (Text.word(w0) ++ rest), p1 ++ rest, v0,
    Equal.sym(String, p1 ++ rest, p ++ (Text.word(w0) ++ rest), Packed.append_assoc(p, Text.word(w0), rest)))
  %Packed.append_assoc(p, Text.word(w0), Text.word(w1)) :
    {U32.to_nat(U32.add(U32.add(at, 4), 4)) == String.length(_) : Nat}
  word.next(n, t, U32.add(at, 4), p1, w1, tail, limit, word.next(n, t, at, p, w0, rest, limit, ea, v0), v1)

def nats.rep(xs: List<&2, Nat>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Codec.nat.representable(R.W(), x) & nats.rep(rest)

# Keep the u64 bounds folded across the breaker-mode split (bendlang/bend#1071).
type WireNat<+n: Nat> is Type:
  WireNat{within: Codec.nat.representable(R.W(), n)}

def state.fields(b: Retry.State) -> Type:
  match b:
    case Retry.CircuitClosed{xs}:
      nats.rep(xs)
    case Retry.CircuitOpen{v}:
      WireNat<v>
    case Retry.CircuitHalf{v}:
      WireNat<v>

def state.bounds(+fuel: Nat, b: Retry.State) -> Type:
  match b:
    case Retry.CircuitClosed{+xs}:
      N.lt(List.length(&2, Nat, xs), fuel) & N.lt(List.length(&2, Nat, xs), L.pow2(32n))
    case _:
      Unit

def state.rep(+fuel: Nat, +b: Retry.State) -> Type:
  state.fields(b) & state.bounds(fuel, b)

def at.end(+n: U32, +t: Tree.Tree<U32>, +at: U32, +p: String, +limit: Nat,
    ea: {U32.to_nat(at) == String.length(p) : Nat}, v: View<n, t, limit, p>) -> {at == n : U32}:
  View{hu, hn, hc, et, en} = v
  L.u32_to_nat_inj(at, n, Equal.trans(Nat, U32.to_nat(at), String.length(p), U32.to_nat(n), ea,
    Equal.sym(Nat, U32.to_nat(n), String.length(p), en)))

def nats.cons(+n: U32, +t: Tree.Tree<U32>, +at: U32, +f: Nat, +c: U32, +x: Nat, +xs: List<&2, Nat>,
    e: {U32.is_eq(c, 0) == False{} : Bool},
    ex: {R.rd.u64()(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(U32.add(at, 4), 4)}, x)} : Maybe<&1, R.Rd & Nat>},
    er: {R.rd.nats(f, U32.is_eq(U32.sub(c, 1), 0), U32.sub(c, 1))(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(U32.add(at, 4), 4)}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, xs)} : Maybe<&1, R.Rd & List<&2, Nat>>}) ->
    {R.rd.nats(1n+f, U32.is_eq(c, 0), c)(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, Con{x, xs})} : Maybe<&1, R.Rd & List<&2, Nat>>}:
  -b : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  +j = U32.add(U32.add(at, 4), 4)
  +k = U32.sub(c, 1)
  -out : Maybe<&1, R.Rd & List<&2, Nat>> = Some{(R.Rd{b, n}, Con{x, xs})}
  %Equal.sym(Bool, U32.is_eq(c, 0), False{}, e) :
    {R.rd.nats(1n+f, _, c)(R.Rd{b, at}) == out : Maybe<&1, R.Rd & List<&2, Nat>>}
  %Equal.sym(Maybe<&1, R.Rd & Nat>, R.rd.u64()(R.Rd{b, at}), Some{(R.Rd{b, j}, x)}, ex) :
    {R.Dec.next(Nat, List<&2, Nat>, _, y => R.Dec.bind(List<&2, Nat>, List<&2, Nat>, R.rd.nats(f, U32.is_eq(k, 0), k), rest => R.Dec.pure(List<&2, Nat>, Con{y, rest}))) ==
      out : Maybe<&1, R.Rd & List<&2, Nat>>}
  %Equal.sym(Maybe<&1, R.Rd & List<&2, Nat>>, R.rd.nats(f, U32.is_eq(k, 0), k)(R.Rd{b, j}), Some{(R.Rd{b, n}, xs)}, er) :
    {R.Dec.next(List<&2, Nat>, List<&2, Nat>, _, rest => R.Dec.pure(List<&2, Nat>, Con{x, rest})) == out : Maybe<&1, R.Rd & List<&2, Nat>>}
  {==}

def count.positive(+c: U32, +k: Nat, e: {U32.to_nat(c) == 1n+k : Nat}) -> {U32.is_eq(c, 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(c, 0), Nat.is_eq(U32.to_nat(c), 0n), L.u32_is_eq_nat(c, 0)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(c), 1n+k, e) : {Nat.is_eq(_, 0n) == False{} : Bool}
  {==}

def nats.read(+fuel: Nat, +xs: List<&2, Nat>, +n: U32, +t: Tree.Tree<U32>, +at: U32, +p: String, +c: U32, +limit: Nat,
    +ea: {U32.to_nat(at) == String.length(p) : Nat}, +ec: {U32.to_nat(c) == List.length(&2, Nat, xs) : Nat},
    h: N.lt(List.length(&2, Nat, xs), fuel), +v: View<n, t, limit, p ++ Text.nats(xs)>, rep: nats.rep(xs)) ->
    {R.rd.nats(fuel, U32.is_eq(c, 0), c)(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, xs)} : Maybe<&1, R.Rd & List<&2, Nat>>}:
  match fuel xs:
    case 0n ys:
      Empty.absurd({None{} == Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, ys)} : Maybe<&1, R.Rd & List<&2, Nat>>}, N.lt_zero(List.length(&2, Nat, ys))(h))
    case 1n+f Nil{}:
      -b : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
      +zero = L.u32_to_nat_inj(c, 0, ec)
      +ended = at.end(n, t, at, p, limit, ea, relayout(n, t, limit, p ++ SNil{}, p, v, Text.append.nil(p)))
      %Equal.sym(U32, c, 0, zero) :
        {R.rd.nats(1n+f, U32.is_eq(_, 0), _)(R.Rd{b, at}) == Some{(R.Rd{b, n}, Nil{})} : Maybe<&1, R.Rd & List<&2, Nat>>}
      %Equal.sym(U32, at, n, ended) : {Some{(R.Rd{b, _}, Nil{})} == Some{(R.Rd{b, n}, Nil{})} : Maybe<&1, R.Rd & List<&2, Nat>>}
      {==}
    case 1n+f Con{+x, +tail}:
      (hx, ht) = rep
      +mid = p ++ Text.wide(x)
      +text = Text.nats(tail)
      +next = U32.add(U32.add(at, 4), 4)
      nats.cons(n, t, at, f, c, x, tail, count.positive(c, List.length(&2, Nat, tail), ec),
        wide.read(n, t, at, p, x, text, limit, ea, v, hx),
        nats.read(f, tail, n, t, next, mid, U32.sub(c, 1), limit, wide.next(n, t, at, p, x, text, limit, ea, v),
          prev(c, List.length(&2, Nat, tail), ec), h,
          relayout(n, t, limit, p ++ (Text.wide(x) ++ text), mid ++ text, v,
            Equal.sym(String, mid ++ text, p ++ (Text.wide(x) ++ text), Packed.append_assoc(p, Text.wide(x), text))), ht))

def closed.read(+n: U32, +t: Tree.Tree<U32>, +at: U32, +pre: String, +xs: List<&2, Nat>, +fuel: Nat, +limit: Nat,
    +ea: {U32.to_nat(at) == String.length(pre) : Nat},
    +v: View<n, t, limit, pre ++ (Text.word(count(xs)) ++ Text.nats(xs))>,
    hn: nats.rep(xs), hf: N.lt(List.length(&2, Nat, xs), fuel), hc: N.lt(List.length(&2, Nat, xs), L.pow2(32n))) ->
    {R.rd.closed(fuel)(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, Retry.CircuitClosed{xs})} : Maybe<&1, R.Rd & Retry.State>}:
  +c = count(xs)
  +j = U32.add(at, 4)
  +mid = pre ++ Text.word(c)
  +tail = Text.nats(xs)
  -b : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  -out : Maybe<&1, R.Rd & Retry.State> = Some{(R.Rd{b, n}, Retry.CircuitClosed{xs})}
  +e = word.read(n, t, at, pre, c, tail, limit, ea, v)
  +rest = nats.read(fuel, xs, n, t, j, mid, c, limit, word.next(n, t, at, pre, c, tail, limit, ea, v),
    L.u32_to_from_nat(List.length(&2, Nat, xs), hc), hf,
    relayout(n, t, limit, pre ++ (Text.word(c) ++ tail), mid ++ tail, v,
      Equal.sym(String, mid ++ tail, pre ++ (Text.word(c) ++ tail), Packed.append_assoc(pre, Text.word(c), tail))), hn)
  %Equal.sym(Maybe<&1, R.Rd & U32>, R.rd.u32()(R.Rd{b, at}), Some{(R.Rd{b, j}, c)}, e) :
    {R.Dec.next(U32, Retry.State, _, k => R.Dec.bind(List<&2, Nat>, Retry.State, R.rd.nats(fuel, U32.is_eq(k, 0), k), s => R.Dec.pure(Retry.State, Retry.CircuitClosed{s}))) == out :
      Maybe<&1, R.Rd & Retry.State>}
  %Equal.sym(Maybe<&1, R.Rd & List<&2, Nat>>, R.rd.nats(fuel, U32.is_eq(c, 0), c)(R.Rd{b, j}), Some{(R.Rd{b, n}, xs)}, rest) :
    {R.Dec.next(List<&2, Nat>, Retry.State, _, s => R.Dec.pure(Retry.State, Retry.CircuitClosed{s})) == out : Maybe<&1, R.Rd & Retry.State>}
  {==}

def wide.map(~make: Nat -> Retry.State, +n: U32, +t: Tree.Tree<U32>, +at: U32, +pre: String, +x: Nat, +limit: Nat,
    +ea: {U32.to_nat(at) == String.length(pre) : Nat}, +v: View<n, t, limit, pre ++ Text.wide(x)>, hx: Codec.nat.representable(R.W(), x)) ->
    {R.Dec.bind(Nat, Retry.State, R.rd.u64(), k => R.Dec.pure(Retry.State, make(k)))(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, make(x))} : Maybe<&1, R.Rd & Retry.State>}:
  +j = U32.add(U32.add(at, 4), 4)
  -b : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  +p = Text.wide(x)
  +v0 = relayout(n, t, limit, pre ++ p, pre ++ (p ++ SNil{}), v,
    Equal.cong(String, String, s => pre ++ s, p, p ++ SNil{}, Equal.sym(String, p ++ SNil{}, p, Text.append.nil(p))))
  +e = wide.read(n, t, at, pre, x, SNil{}, limit, ea, v0, hx)
  +end = at.end(n, t, j, pre ++ p, limit, wide.next(n, t, at, pre, x, SNil{}, limit, ea, v0), v)
  %Equal.sym(Maybe<&1, R.Rd & Nat>, R.rd.u64()(R.Rd{b, at}), Some{(R.Rd{b, j}, x)}, e) :
    {R.Dec.next(Nat, Retry.State, _, k => R.Dec.pure(Retry.State, make(k))) == Some{(R.Rd{b, n}, make(x))} : Maybe<&1, R.Rd & Retry.State>}
  %Equal.sym(U32, j, n, end) : {Some{(R.Rd{b, _}, make(x))} == Some{(R.Rd{b, n}, make(x))} : Maybe<&1, R.Rd & Retry.State>}
  {==}

def state.tag(+n: U32, +t: Tree.Tree<U32>, +at: U32, +kind: U32, +fuel: Nat, +x: Retry.State,
    e0: {R.rd.u32()(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(at, 4)}, kind)} : Maybe<&1, R.Rd & U32>},
    e1: {R.rd.brk.of(fuel, kind)(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, U32.add(at, 4)}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, x)} : Maybe<&1, R.Rd & Retry.State>}) ->
    {R.rd.brk(fuel)(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, x)} : Maybe<&1, R.Rd & Retry.State>}:
  -b : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  %Equal.sym(Maybe<&1, R.Rd & U32>, R.rd.u32()(R.Rd{b, at}), Some{(R.Rd{b, U32.add(at, 4)}, kind)}, e0) :
    {R.Dec.next(U32, Retry.State, _, k => R.rd.brk.of(fuel, k)) == Some{(R.Rd{b, n}, x)} : Maybe<&1, R.Rd & Retry.State>}
  e1

def short.open(open: Bool, +x: Nat) -> Retry.State:
  match open:
    case True{}:
      Retry.CircuitOpen{x}
    case False{}:
      Retry.CircuitHalf{x}

def short.kind(open: Bool) -> U32:
  match open:
    case True{}:
      1
    case False{}:
      2

def short.brk(open: Bool, +n: U32, +t: Tree.Tree<U32>, +at: U32, +pre: String, +x: Nat, +fuel: Nat, +limit: Nat,
    ea: {U32.to_nat(at) == String.length(pre) : Nat}, v: View<n, t, limit, pre ++ Text.wide(x)>, hx: Codec.nat.representable(R.W(), x)) ->
    {R.rd.brk.of(fuel, short.kind(open))(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, short.open(open, x))} : Maybe<&1, R.Rd & Retry.State>}:
  match open:
    case True{}:
      wide.map(~(k => Retry.CircuitOpen{k}), n, t, at, pre, x, limit, ea, v, hx)
    case False{}:
      wide.map(~(k => Retry.CircuitHalf{k}), n, t, at, pre, x, limit, ea, v, hx)

def state.short(+open: Bool, +n: U32, +t: Tree.Tree<U32>, +at: U32, +pre: String, +x: Nat, +fuel: Nat, +limit: Nat,
    +ea: {U32.to_nat(at) == String.length(pre) : Nat}, +v: View<n, t, limit, pre ++ (Text.word(short.kind(open)) ++ Text.wide(x))>,
    hx: Codec.nat.representable(R.W(), x)) ->
    {R.rd.brk(fuel)(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, short.open(open, x))} : Maybe<&1, R.Rd & Retry.State>}:
  +kind = short.kind(open)
  +mid = pre ++ Text.word(kind)
  +tail = Text.wide(x)
  state.tag(n, t, at, kind, fuel, short.open(open, x), word.read(n, t, at, pre, kind, tail, limit, ea, v),
    short.brk(open, n, t, U32.add(at, 4), mid, x, fuel, limit, word.next(n, t, at, pre, kind, tail, limit, ea, v),
      relayout(n, t, limit, pre ++ (Text.word(kind) ++ tail), mid ++ tail, v,
        Equal.sym(String, mid ++ tail, pre ++ (Text.word(kind) ++ tail), Packed.append_assoc(pre, Text.word(kind), tail))), hx))

def state.closed(+n: U32, +t: Tree.Tree<U32>, +at: U32, +pre: String, +xs: List<&2, Nat>, +fuel: Nat, +limit: Nat,
    +ea: {U32.to_nat(at) == String.length(pre) : Nat},
    +v: View<n, t, limit, pre ++ (Text.word(0) ++ (Text.word(count(xs)) ++ Text.nats(xs)))>,
    rep: nats.rep(xs), h: state.bounds(fuel, Retry.CircuitClosed{xs})) ->
    {R.rd.brk(fuel)(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, Retry.CircuitClosed{xs})} : Maybe<&1, R.Rd & Retry.State>}:
  (hf, hc) = h
  +tail = Text.word(count(xs)) ++ Text.nats(xs)
  +mid = pre ++ Text.word(0)
  state.tag(n, t, at, 0, fuel, Retry.CircuitClosed{xs}, word.read(n, t, at, pre, 0, tail, limit, ea, v),
    closed.read(n, t, U32.add(at, 4), mid, xs, fuel, limit, word.next(n, t, at, pre, 0, tail, limit, ea, v),
      relayout(n, t, limit, pre ++ (Text.word(0) ++ tail), mid ++ tail, v,
        Equal.sym(String, mid ++ tail, pre ++ (Text.word(0) ++ tail), Packed.append_assoc(pre, Text.word(0), tail))), rep, hf, hc))

def state.opened(+n: U32, +t: Tree.Tree<U32>, +at: U32, +pre: String, +x: Nat, +fuel: Nat, +limit: Nat,
    ea: {U32.to_nat(at) == String.length(pre) : Nat}, v: View<n, t, limit, pre ++ state.text(Retry.CircuitOpen{x})>,
    h: WireNat<x>) ->
    {R.rd.brk(fuel)(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, Retry.CircuitOpen{x})} : Maybe<&1, R.Rd & Retry.State>}:
  WireNat{hx} = h
  state.short(True{}, n, t, at, pre, x, fuel, limit, ea, v, hx)

def state.half(+n: U32, +t: Tree.Tree<U32>, +at: U32, +pre: String, +x: Nat, +fuel: Nat, +limit: Nat,
    ea: {U32.to_nat(at) == String.length(pre) : Nat}, v: View<n, t, limit, pre ++ state.text(Retry.CircuitHalf{x})>,
    h: WireNat<x>) ->
    {R.rd.brk(fuel)(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, Retry.CircuitHalf{x})} : Maybe<&1, R.Rd & Retry.State>}:
  WireNat{hx} = h
  state.short(False{}, n, t, at, pre, x, fuel, limit, ea, v, hx)

def state.read.parts(+n: U32, +t: Tree.Tree<U32>, +at: U32, +pre: String, +x: Retry.State, +fuel: Nat, +limit: Nat,
    +ea: {U32.to_nat(at) == String.length(pre) : Nat}, +v: View<n, t, limit, pre ++ state.text(x)>,
    fields: state.fields(x), bounds: state.bounds(fuel, x)) ->
    {R.rd.brk(fuel)(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, x)} : Maybe<&1, R.Rd & Retry.State>}:
  match x:
    case Retry.CircuitClosed{+xs}:
      state.closed(n, t, at, pre, xs, fuel, limit, ea, v, fields, bounds)
    case Retry.CircuitOpen{+value}:
      state.opened(n, t, at, pre, value, fuel, limit, ea, v, fields)
    case Retry.CircuitHalf{+value}:
      state.half(n, t, at, pre, value, fuel, limit, ea, v, fields)

def state.read(+n: U32, +t: Tree.Tree<U32>, +at: U32, +pre: String, +x: Retry.State, +fuel: Nat, +limit: Nat,
    ea: {U32.to_nat(at) == String.length(pre) : Nat}, v: View<n, t, limit, pre ++ state.text(x)>, h: state.rep(fuel, x)) ->
    {R.rd.brk(fuel)(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, at}) ==
      Some{(R.Rd{Bytes.Bytes{n, Tree.reify(U32, t)}, n}, x)} : Maybe<&1, R.Rd & Retry.State>}:
  (fields, bounds) = h
  state.read.parts(n, t, at, pre, x, fuel, limit, ea, v, fields, bounds)
