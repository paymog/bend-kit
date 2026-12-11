import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../bytes/copy-pad-proof.bend as Pad
import ../bytes/copy-model.bend as Copy
import ../bytes/append-proof.bend as Packed
import ./blob-read-proof.bend as Blob
import ./protobuf.bend as P
import ./cursor-proof.bend as C
import ./wire-cursor-proof.bend as Window
import ./varint-decode-proof.bend as V
import ./varint-consumed-proof.bend as Measure
import ./varint-roundtrip-proof.bend as Varint
import ./varint-wire-write-proof.bend as W

def fit(+n: U32, +p: U32, +size: U32, h: {B.fits(n, p, size) == True{} : Bool}) ->
    N.le(Nat.add(U32.to_nat(p), U32.to_nat(size)), U32.to_nat(n)):
  %L.u32_fits_nat(n, p, size) : {_ == True{} : Bool}
  h

def min_left_pick(small: Bool, +a: U32, +b: U32, e: {U32.is_lt(a, b) == small : Bool}, h: N.le(U32.to_nat(a), U32.to_nat(b))) ->
    {Bool.pick(U32, small, a, b) == a : U32}:
  match small:
    case True{}: {==}
    case False{}:
      +na = U32.to_nat(a)
      +nb = U32.to_nat(b)
      +not : {Nat.is_lt(na, nb) == False{} : Bool} = (%L.u32_is_lt_nat(a, b) : {_ == False{} : Bool}; e)
      L.u32_to_nat_inj(b, a, N.le_antisymm(nb, na, N.le_of_not_lt(na, nb, not), h))

def min_left(+a: U32, +b: U32, h: N.le(U32.to_nat(a), U32.to_nat(b))) -> {U32.min(a, b) == a : U32}:
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), Lane.min_pick(a, b)) : {_ == a : U32}
  min_left_pick(U32.is_lt(a, b), a, b, {==}, h)

def count(+n: U32, +p: U32, +size: U32, +h: N.le(Nat.add(U32.to_nat(p), U32.to_nat(size)), U32.to_nat(n))) ->
    {Slice.slice_count(p, size, n) == size : U32}:
  +a = U32.to_nat(p)
  +b = U32.to_nat(size)
  +c = U32.to_nat(n)
  +hp = N.le_trans(a, Nat.add(a, b), c, N.le_add_right(a, b), h)
  %Equal.sym(U32, U32.min(p, n), p, min_left(p, n, hp)) : {U32.min(size, U32.sub(n, _)) == size : U32}
  min_left(size, U32.sub(n, p),
    (%Equal.sym(Nat, U32.to_nat(U32.sub(n, p)), Nat.sub(c, a), L.u32_sub_nat(n, p, hp)) : N.le(b, _);
      Copy.le_sub_of_add_le(a, b, c, h)))

def plus(+n: U32, +p: U32, +size: U32, h: N.le(Nat.add(U32.to_nat(p), U32.to_nat(size)), U32.to_nat(n))) ->
    {U32.to_nat(U32.add(p, size)) == Nat.add(U32.to_nat(p), U32.to_nat(size)) : Nat}:
  L.u32_add_nat(p, size, N.lt_of_le_of_lt(Nat.add(U32.to_nat(p), U32.to_nat(size)), U32.to_nat(n), L.pow2(32n), h, L.u32_to_nat_lt(n)))

def Budget(+n: U32, +t: Tree.Tree<U32>, +p: U32, r: Blob.BlobRead) -> Type:
  match r:
    case Blob.SliceFail{e}: Unit
    case Blob.SliceRead{end, size, u}:
      &j: U32 -> {end == Window.at(n, t, j) : C.PbWindow} & W.canon(size, u) &
        N.le(U32.to_nat(j), U32.to_nat(n)) &
        N.le(Nat.add(String.length(Varint.wire(P.Word64{0, size}) ++ W.observe(size, u)), U32.to_nat(p)), U32.to_nat(j))

def add_swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(a, c), b) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), N.add_assoc(a, b, c)) :
    {_ == Nat.add(Nat.add(a, c), b) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, c), b), Nat.add(a, Nat.add(c, b)), N.add_assoc(a, c, b)) :
    {Nat.add(a, Nat.add(b, c)) == _ : Nat}
  %N.add_comm(b, c) : {Nat.add(a, Nat.add(b, c)) == Nat.add(a, _) : Nat}
  {==}

def payload_size(+p: U32, +q: U32, +size: U32, +j: U32, +u: Tree.Tree<U32>,
    ej: {U32.to_nat(j) == Nat.add(U32.to_nat(q), U32.to_nat(size)) : Nat},
    prefix: N.le(Nat.add(String.length(Varint.wire(P.Word64{0, size})), U32.to_nat(p)), U32.to_nat(q))) ->
    N.le(Nat.add(String.length(Varint.wire(P.Word64{0, size}) ++ W.observe(size, u)), U32.to_nat(p)), U32.to_nat(j)):
  +a = U32.to_nat(p)
  +b = U32.to_nat(q)
  +c = U32.to_nat(size)
  +tag = Varint.wire(P.Word64{0, size})
  +k = String.length(tag)
  +body = W.observe(size, u)
  %Equal.sym(Nat, U32.to_nat(j), Nat.add(b, c), ej) : N.le(Nat.add(String.length(tag ++ body), a), _)
  %Equal.sym(Nat, String.length(tag ++ body), Nat.add(k, String.length(body)), Packed.length_append(tag, body)) : N.le(Nat.add(_, a), Nat.add(b, c))
  %Equal.sym(Nat, String.length(body), c, W.observed_length(size, u)) : N.le(Nat.add(Nat.add(k, _), a), Nat.add(b, c))
  %Equal.sym(Nat, Nat.add(Nat.add(k, c), a), Nat.add(Nat.add(k, a), c), add_swap(k, c, a)) : N.le(_, Nat.add(b, c))
  N.add_le_add_right(Nat.add(k, a), b, c, prefix)

def payload(+n: U32, +t: Tree.Tree<U32>, +p: U32, +q: U32, +size: U32, +limit: Nat, +hu: N.le(limit, L.pow2(32n)),
    +room: N.lt(Nat.add(U32.to_nat(n), 3n), limit), +fits: N.le(Nat.add(U32.to_nat(q), U32.to_nat(size)), U32.to_nat(n)),
    prefix: N.le(Nat.add(String.length(Varint.wire(P.Word64{0, size})), U32.to_nat(p)), U32.to_nat(q))) ->
    Budget(n, t, p, Blob.fits(True{}, size, Window.at(n, t, q))):
  +a = U32.to_nat(p)
  +b = U32.to_nat(q)
  +c = U32.to_nat(size)
  +nn = U32.to_nat(n)
  +k = Slice.slice_count(q, size, n)
  +u = Slice.slice_tree(q, size, n, t)
  +j = U32.add(q, size)
  +count_eq = count(n, q, size, fits)
  +size_le = N.le_trans(c, Nat.add(b, c), nn, N.le_add_left(c, b), fits)
  +headroom : N.lt(Nat.add(U32.to_nat(k), 3n), limit) =
    %Equal.sym(U32, k, size, count_eq) : N.lt(Nat.add(U32.to_nat(_), 3n), limit)
    N.lt_of_le_of_lt(Nat.add(c, 3n), Nat.add(nn, 3n), limit, N.add_le_add_right(c, nn, 3n, size_le), room)
  +clean = Pad.slice_canonical(n, t, q, size, limit, hu, headroom)
  +ep = plus(n, q, size, fits)
  +inside : N.le(U32.to_nat(j), nn) = (%Equal.sym(Nat, U32.to_nat(j), Nat.add(b, c), ep) : N.le(_, nn); fits)
  +bound : N.le(Nat.add(String.length(Varint.wire(P.Word64{0, k}) ++ W.observe(k, u)), a), U32.to_nat(j)) =
    %Equal.sym(U32, k, size, count_eq) : N.le(Nat.add(String.length(Varint.wire(P.Word64{0, _}) ++ W.observe(_, u)), a), U32.to_nat(j))
    payload_size(p, q, size, j, u, ep, prefix)
  (j, ({==}, (clean, (inside, bound))))

def after_bounds(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +q: U32, +size: U32, +limit: Nat,
    +hu: N.le(limit, L.pow2(32n)), +room: N.lt(Nat.add(U32.to_nat(n), 3n), limit),
    e: {B.fits(n, q, size) == ok : Bool},
    prefix: N.le(Nat.add(String.length(Varint.wire(P.Word64{0, size})), U32.to_nat(p)), U32.to_nat(q))) ->
    Budget(n, t, p, Blob.fits(ok, size, Window.at(n, t, q))):
  match ok:
    case False{}: Unit{}
    case True{}: payload(n, t, p, q, size, limit, hu, room, fit(n, q, size, e), prefix)

def length_word(zero: Bool, small: Bool, +n: U32, +t: Tree.Tree<U32>, +p: U32, +q: U32, +hi: U32, +lo: U32, +limit: Nat,
    +hu: N.le(limit, L.pow2(32n)), +room: N.lt(Nat.add(U32.to_nat(n), 3n), limit),
    ez: {U32.is_zero(hi) == zero : Bool},
    prefix: N.le(Nat.add(String.length(Varint.wire(P.Word64{hi, lo})), U32.to_nat(p)), U32.to_nat(q))) ->
    Budget(n, t, p, Blob.length(Bool.and(zero, small), Window.at(n, t, q), lo)):
  match zero small:
    case False{} _: Unit{}
    case True{} False{}: Unit{}
    case True{} True{}:
      after_bounds(B.fits(n, q, lo), n, t, p, q, lo, limit, hu, room, {==},
        (%Lane.is_eq_true(hi, 0, ez) : N.le(Nat.add(String.length(Varint.wire(P.Word64{_, lo})), U32.to_nat(p)), U32.to_nat(q)); prefix))

def measured(+n: U32, +t: Tree.Tree<U32>, +p: U32, +limit: Nat, +hu: N.le(limit, L.pow2(32n)),
    +room: N.lt(Nat.add(U32.to_nat(n), 3n), limit), r: V.Read, h: Measure.Size(n, t, p, r)) ->
    Budget(n, t, p, Blob.word(r)):
  match r:
    case V.VFail{e}: Unit{}
    case V.VRead{+w, P.Word64{+hi, +lo}}:
      (+q, (at, (progress, (inside, prefix)))) = h
      %Equal.sym(C.PbWindow, w, Window.at(n, t, q), at) :
        Budget(n, t, p, Blob.length(Bool.and(U32.is_zero(hi), U32.is_le(lo, 2147483647)), _, lo))
      length_word(U32.is_zero(hi), U32.is_le(lo, 2147483647), n, t, p, q, hi, lo, limit, hu, room, {==}, prefix)

def budget(+n: U32, +t: Tree.Tree<U32>, +p: U32, +limit: Nat, +hu: N.le(limit, L.pow2(32n)), +room: N.lt(Nat.add(U32.to_nat(n), 3n), limit)) ->
    Budget(n, t, p, Blob.word(Measure.run(5n, n, t, p, 0, 4, 15, P.Word64{0, 0}))):
  measured(n, t, p, limit, hu, room, Measure.run(5n, n, t, p, 0, 4, 15, P.Word64{0, 0}), Measure.size(5n, n, t, p, 4, 15, {==}))
