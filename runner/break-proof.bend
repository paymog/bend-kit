import Base
import ./model.bend as R
import ./payload-proof.bend as Payload
import ./enqueue-proof.bend as Enqueue
import ./utf8-proof.bend as UTF8
import ../bytes/bytes.bend as Local
import ../bytes/lane-proof.bend as Lane
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/slice-proof.bend as Slice
import ../encoding/utf8-spec.bend as Spec
import ../lemmas/array.bend as Tree
import bend-kit-encoding@0.5.0.3/encoding.bend as Encoding
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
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
