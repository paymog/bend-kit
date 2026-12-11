import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bytes/bytes.bend as Bytes
import ../bytes/append-proof.bend as Packed
import ../bytes/ops-proof.bend as Ops
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/put-proof.bend as Put
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/copy-model.bend as Copy
import ../bytes/PROOF.bend as BytesProof
import ./varint-wire-write-proof.bend as W
import ./fixed-wire-proof.bend as Read
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ./field-write-proof.bend as Field
import ./protobuf.bend as P
import ./varint-encode-proof.bend as V
import ./varint-wire-capacity-proof.bend as Cap

def fill(k: Nat, +s: String, +j: Nat, +v: U32) -> String:
  match k:
    case 0n: s
    case 1n+p: fill(p, Ops.upd_s(s, j, Chr{Bytes.b8(v)}), 1n+j, U32.shrn(v, 8n))

def put_shape(k: Nat, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +v: U32,
    sh: Bound.shape(d, Packed.as_bits(t))) -> Bound.shape(d, Packed.as_bits(Put.put.go(k, t, i, True{}, v))):
  match k:
    case 0n: sh
    case 1n+ +p:
      put_shape(p, d, Packed.poke(t, i, v), U32.add(i, 1), U32.shrn(v, 8n), Ops.set_shape(True{}, d, t, i, v, sh))

def put_bytes(k: Nat, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +v: U32, +limit: Nat,
    hs: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: N.lt(d, 31n), +wide: N.le(limit, L.pow2(32n)),
    +room: N.lt(Nat.add(k, U32.to_nat(i)), limit), +cap: N.le(Nat.add(k, U32.to_nat(i)), Nat.mul(L.pow2(d), 4n))) ->
    {Model.bytes_of(Put.put.go(k, t, i, True{}, v)) == fill(k, Model.bytes_of(t), U32.to_nat(i), v) : String}:
  match k:
    case 0n: {==}
    case 1n+ +p:
      (here, next) = hs
      +j = U32.to_nat(i)
      +j1 = U32.add(i, 1)
      +d1 = Nat.mul(L.pow2(d), 4n)
      +partial = Packed.poke(t, i, v)
      +v1 = U32.shrn(v, 8n)
      +lo = N.succ_le_succ(j, Nat.add(p, j), N.le_add_left(j, p))
      +inside = N.lt_of_lt_of_le(j, 1n+j, d1, N.lt_succ_self(j), N.le_trans(1n+j, 1n+Nat.add(p, j), d1, lo, cap))
      +ej = Packed.add_one_nat(i, N.lt_of_lt_of_le(1n+j, limit, L.pow2(32n), N.lt_of_le_of_lt(1n+j, 1n+Nat.add(p, j), limit, lo, room), wide))
      +run = Equal.trans(Nat, Nat.add(p, U32.to_nat(j1)), Nat.add(p, 1n+j), 1n+Nat.add(p, j),
        Equal.cong(Nat, Nat, a => Nat.add(p, a), U32.to_nat(j1), 1n+j, ej), N.add_succ(p, j))
      +poke = Ops.poke_bytes(d, t, i, v, Model.triple(d, t, here), hd, inside)
      +part = Ops.upd_s(Model.bytes_of(t), j, Chr{Bytes.b8(v)})
      %ej : {Model.bytes_of(Put.put.go(p, partial, j1, True{}, v1)) == fill(p, part, _, v1) : String}
      %poke : {Model.bytes_of(Put.put.go(p, partial, j1, True{}, v1)) == fill(p, _, U32.to_nat(j1), v1) : String}
      put_bytes(p, d, partial, j1, v1, limit, Bound.shape_copy(d, Packed.as_bits(partial), Ops.set_shape(True{}, d, t, i, v, next)), hd, wide,
        (%Equal.sym(Nat, Nat.add(p, U32.to_nat(j1)), 1n+Nat.add(p, j), run) : N.lt(_, limit); room),
        (%Equal.sym(Nat, Nat.add(p, U32.to_nat(j1)), 1n+Nat.add(p, j), run) : N.le(_, d1); cap))

def update_first(pre: String, +old: Char, +s: String, +c: Char) ->
    {Ops.upd_s(pre ++ SCon{old, s}, String.length(pre), c) == pre ++ SCon{c, s} : String}:
  match pre:
    case SNil{}: {==}
    case SCon{+a, +tail}:
      Equal.cong(String, String, z => SCon{a, z}, Ops.upd_s(tail ++ SCon{old, s}, String.length(tail), c), tail ++ SCon{c, s}, update_first(tail, old, s, c))

def fill_suffix(k: Nat, +pre: String, +old: String, +v: U32, h: N.le(k, String.length(old))) ->
    {fill(k, pre ++ old, String.length(pre), v) == pre ++ (Lane.lanes(k, v) ++ Lane.drop_s(k, old)) : String}:
  match k old:
    case 0n _: {==}
    case 1n+p SNil{}:
      Empty.absurd({fill(1n+p, pre ++ SNil{}, String.length(pre), v) ==
        pre ++ (Lane.lanes(1n+p, v) ++ Lane.drop_s(1n+p, SNil{})) : String}, BoolProof.false_ne_true()(h))
    case 1n+ +p SCon{+c, +tail}:
      +b : Char = Chr{Bytes.b8(v)}
      +v1 = U32.shrn(v, 8n)
      +one : String = SCon{b, SNil{}}
      +pre1 = pre ++ one
      +suffix = Lane.lanes(p, v1) ++ Lane.drop_s(p, tail)
      +here = String.length(pre)
      +e = Equal.trans(Nat, String.length(pre1), Nat.add(here, 1n), 1n+here, Packed.length_append(pre, one), N.add_comm(here, 1n))
      %Equal.sym(String, Ops.upd_s(pre ++ SCon{c, tail}, here, b), pre ++ SCon{b, tail}, update_first(pre, c, tail, b)) :
        {fill(p, _, 1n+here, v1) == pre ++ SCon{b, suffix} : String}
      %Equal.sym(String, pre ++ SCon{b, tail}, pre1 ++ tail, Equal.sym(String, pre1 ++ tail, pre ++ SCon{b, tail}, Packed.append_assoc(pre, one, tail))) :
        {fill(p, _, 1n+here, v1) == pre ++ SCon{b, suffix} : String}
      %e : {fill(p, pre1 ++ tail, _, v1) == pre ++ SCon{b, suffix} : String}
      %Packed.append_assoc(pre, one, suffix) : {fill(p, pre1 ++ tail, String.length(pre1), v1) == _ : String}
      fill_suffix(p, pre1, tail, v1, h)

def put_suffix(+k: Nat, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +v: U32, +limit: Nat,
    +pre: String, +old: String, hs: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
    hd: N.lt(d, 31n), wide: N.le(limit, L.pow2(32n)), room: N.lt(Nat.add(k, U32.to_nat(i)), limit),
    cap: N.le(Nat.add(k, U32.to_nat(i)), Nat.mul(L.pow2(d), 4n)), h: N.le(k, String.length(old)),
    ep: {String.length(pre) == U32.to_nat(i) : Nat}, et: {Model.bytes_of(t) == pre ++ old : String}) ->
    {Model.bytes_of(Put.put.go(k, t, i, True{}, v)) == pre ++ (Lane.lanes(k, v) ++ Lane.drop_s(k, old)) : String}:
  %Equal.sym(String, Model.bytes_of(Put.put.go(k, t, i, True{}, v)), fill(k, Model.bytes_of(t), U32.to_nat(i), v),
    put_bytes(k, d, t, i, v, limit, hs, hd, wide, room, cap)) :
    {_ == pre ++ (Lane.lanes(k, v) ++ Lane.drop_s(k, old)) : String}
  %Equal.sym(String, Model.bytes_of(t), pre ++ old, et) :
    {fill(k, _, U32.to_nat(i), v) == pre ++ (Lane.lanes(k, v) ++ Lane.drop_s(k, old)) : String}
  %ep : {fill(k, pre ++ old, _, v) == pre ++ (Lane.lanes(k, v) ++ Lane.drop_s(k, old)) : String}
  fill_suffix(k, pre, old, v, h)

def Prefix(+d: Nat, +t: Tree.Tree<U32>, +pre: String) -> Type:
  Bound.shape(d, Packed.as_bits(t)) & ({Model.take_s(String.length(pre), Model.bytes_of(t)) == pre : String} &
    Lane.Zero(Lane.drop_s(String.length(pre), Model.bytes_of(t))))

def patch_of(+k: Nat, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +v: U32, +pre: String, +bound: Nat,
    hd: N.lt(d, 31n), wide: N.le(bound, L.pow2(32n)), room: N.lt(Nat.add(k, U32.to_nat(i)), bound),
    +cap: N.le(Nat.add(k, U32.to_nat(i)), Nat.mul(L.pow2(d), 4n)), +ep: {String.length(pre) == U32.to_nat(i) : Nat},
    front: {Model.take_s(String.length(pre), Model.bytes_of(t)) == pre : String},
    zeros: Lane.Zero(Lane.drop_s(String.length(pre), Model.bytes_of(t))), sh: Model.Shape3(d, t)) ->
    Prefix(d, Put.put.go(k, t, i, True{}, v), pre ++ Lane.lanes(k, v)):
  (h0, (h1, h2)) = sh
  +s = Model.bytes_of(t)
  +len = String.length(pre)
  +old = Lane.drop_s(len, s)
  +tail = Lane.drop_s(k, old)
  +wire = Lane.lanes(k, v)
  +out = pre ++ wire
  +r = Put.put.go(k, t, i, True{}, v)
  +join : {s == pre ++ old : String} =
    %front : {s == _ ++ old : String}
    Equal.sym(String, Model.take_s(len, s) ++ old, s, Model.take_drop(len, s))
  +fit : N.le(Nat.add(len, k), String.length(s)) =
    %Equal.sym(Nat, String.length(s), Nat.mul(L.pow2(d), 4n), Model.len_bytes(d, t, h0)) : N.le(Nat.add(len, k), _)
    %Equal.sym(Nat, Nat.add(len, k), Nat.add(k, U32.to_nat(i)),
      Equal.trans(Nat, Nat.add(len, k), Nat.add(U32.to_nat(i), k), Nat.add(k, U32.to_nat(i)),
        Equal.cong(Nat, Nat, x => Nat.add(x, k), len, U32.to_nat(i), ep), N.add_comm(U32.to_nat(i), k))) : N.le(_, Nat.mul(L.pow2(d), 4n))
    cap
  +remain : N.le(k, String.length(old)) =
    %Equal.sym(Nat, String.length(old), Nat.sub(String.length(s), len), Model.length_drop(len, s)) : N.le(k, _)
    Copy.le_sub_of_add_le(len, k, String.length(s), fit)
  +all = Equal.trans(String, Model.bytes_of(r), pre ++ (wire ++ tail), out ++ tail,
    put_suffix(k, d, t, i, v, bound, pre, old, Bound.shape_copy(d, Packed.as_bits(t), h1), hd, wide, room, cap, remain, ep, join),
    Equal.sym(String, out ++ tail, pre ++ (wire ++ tail), Packed.append_assoc(pre, wire, tail)))
  (put_shape(k, d, t, i, v, h2),
    ((%Equal.sym(String, Model.bytes_of(r), out ++ tail, all) : {Model.take_s(String.length(out), _) == out : String}; Model.take_append_len(out, tail)),
     (%Equal.sym(String, Model.bytes_of(r), out ++ tail, all) : Lane.Zero(Lane.drop_s(String.length(out), _));
      %Equal.sym(String, Lane.drop_s(String.length(out), out ++ tail), tail, Model.drop_append_len(out, tail)) : Lane.Zero(_);
      Pad.zero_drop(k, old, zeros))))

def patch(+k: Nat, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +v: U32, +pre: String, +bound: Nat,
    +hd: N.lt(d, 31n), +wide: N.le(bound, L.pow2(32n)), +room: N.lt(Nat.add(k, U32.to_nat(i)), bound),
    +cap: N.le(Nat.add(k, U32.to_nat(i)), Nat.mul(L.pow2(d), 4n)), +ep: {String.length(pre) == U32.to_nat(i) : Nat},
    h: Prefix(d, t, pre)) -> Prefix(d, Put.put.go(k, t, i, True{}, v), pre ++ Lane.lanes(k, v)):
  (sh, (front, zeros)) = h
  patch_of(k, d, t, i, v, pre, bound, hd, wide, room, cap, ep, front, zeros, Model.triple(d, t, sh))

def prefix_from_grow(+i: U32, +t: Tree.Tree<U32>, +n: U32, +bound: Nat,
    h: W.canon(i, t), +room: N.lt(Nat.add(U32.to_nat(i), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    g: Buffer.GrowFacts(i, n, t, Packed.grow(i, t, n))) ->
    Prefix(Bytes.depth(Bytes.words(n)), Packed.grow(i, t, n), W.observe(i, t)):
  ((sh, spare), (content, zero)) = g
  +s = W.observe(i, t)
  +prior = Bytes.depth(Bytes.words(i))
  +c = Model.and_right(U32.is_le(i, 4294967292), Bytes.canonical.go(prior, Tree.reify(U32, t), i), h)
  +old = Ops.str_tree(i, t, Reverse.shape_of_canon(prior, t, i, c), bound, room, wide)
  +el = W.observed_length(i, t)
  (sh,
    ((%Equal.sym(Nat, String.length(s), U32.to_nat(i), el) : {Model.take_s(_, Model.bytes_of(Packed.grow(i, t, n))) == s : String};
      %Equal.sym(String, s, Model.take_s(U32.to_nat(i), Model.bytes_of(t)), old) : {Model.take_s(U32.to_nat(i), Model.bytes_of(Packed.grow(i, t, n))) == _ : String};
      content),
     (%Equal.sym(Nat, String.length(s), U32.to_nat(i), el) : Lane.Zero(Lane.drop_s(_, Model.bytes_of(Packed.grow(i, t, n)))); zero)))

def grow(+i: U32, +t: Tree.Tree<U32>, +n: U32, +bound: Nat,
    +h: W.canon(i, t), +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    +le: N.le(U32.to_nat(i), U32.to_nat(n))) ->
    Prefix(Bytes.depth(Bytes.words(n)), Packed.grow(i, t, n), W.observe(i, t)):
  +start = N.lt_of_le_of_lt(Nat.add(U32.to_nat(i), 3n), Nat.add(U32.to_nat(n), 3n), bound,
    N.add_le_add_right(U32.to_nat(i), U32.to_nat(n), 3n, le), room)
  prefix_from_grow(i, t, n, bound, h, start, wide, Buffer.grow_facts(Bytes.room(i, n), i, t, n, h, bound, room, wide, le, {==}))

def finish_of(+n: U32, +t: Tree.Tree<U32>, +pre: String, +bound: Nat, +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound),
    +wide: N.le(bound, L.pow2(32n)), +e: {String.length(pre) == U32.to_nat(n) : Nat},
    shapes: Bound.shape(Bytes.depth(Bytes.words(n)), Packed.as_bits(t)) & Bound.shape(Bytes.depth(Bytes.words(n)), Packed.as_bits(t)),
    inner: {Model.take_s(String.length(pre), Model.bytes_of(t)) == pre : String} & Lane.Zero(Lane.drop_s(String.length(pre), Model.bytes_of(t)))) ->
    {W.observe(n, t) == pre : String} & W.canon(n, t):
  (sh1, sh2) = shapes
  (first, padding) = inner
  ((%Equal.sym(String, W.observe(n, t), Model.take_s(U32.to_nat(n), Model.bytes_of(t)), Ops.str_tree(n, t, sh1, bound, room, wide)) : {_ == pre : String};
    %e : {Model.take_s(_, Model.bytes_of(t)) == pre : String}; first),
   Reverse.canonical_tree(n, t, bound, room, wide, sh2, (%e : Lane.Zero(Lane.drop_s(_, Model.bytes_of(t))); padding)))

def finish(+n: U32, +t: Tree.Tree<U32>, +pre: String, +bound: Nat, +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound),
    +wide: N.le(bound, L.pow2(32n)), +e: {String.length(pre) == U32.to_nat(n) : Nat},
    p: Prefix(Bytes.depth(Bytes.words(n)), t, pre)) -> {W.observe(n, t) == pre : String} & W.canon(n, t):
  (shape, inner) = p
  finish_of(n, t, pre, bound, room, wide, e, Bound.shape_copy(Bytes.depth(Bytes.words(n)), Packed.as_bits(t), shape), inner)

def fits4(+n: U32, +i: U32, h: N.le(Nat.add(4n, U32.to_nat(i)), U32.to_nat(n))) -> {Bytes.fits(n, i, 4) == True{} : Bool}:
  %Equal.sym(Bool, Bytes.fits(n, i, 4), Nat.is_le(Nat.add(U32.to_nat(i), 4n), U32.to_nat(n)), L.u32_fits_nat(n, i, 4)) : {_ == True{} : Bool}
  %Equal.sym(Nat, Nat.add(U32.to_nat(i), 4n), Nat.add(4n, U32.to_nat(i)), N.add_comm(U32.to_nat(i), 4n)) : N.le(_, U32.to_nat(n))
  h

def step4(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +pre: String, +bound: Nat,
    +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    +fit: N.le(Nat.add(4n, U32.to_nat(i)), U32.to_nat(n)), ep: {String.length(pre) == U32.to_nat(i) : Nat},
    p: Prefix(Bytes.depth(Bytes.words(n)), t, pre)) ->
    Prefix(Bytes.depth(Bytes.words(n)), Field.put32(n, t, i, v), pre ++ Lane.lanes(4n, v)):
  +l = U32.to_nat(n)
  +d = Bytes.depth(Bytes.words(n))
  +last = Nat.add(4n, U32.to_nat(i))
  +within = N.lt_of_le_of_lt(last, Nat.add(l, 3n), bound,
    N.le_trans(last, l, Nat.add(l, 3n), fit, N.le_add_right(l, 3n)), room)
  +enough = N.le_trans(last, l, Nat.mul(L.pow2(d), 4n), fit, Reverse.cap_of(n, bound, room, wide))
  %Equal.sym(Bool, Bytes.fits(n, i, 4), True{}, fits4(n, i, fit)) : Prefix(d, Field.poke32_if(_, t, i, v), pre ++ Lane.lanes(4n, v))
  patch(4n, d, t, i, v, pre, bound, Reverse.depth_of(n, bound, room, wide), wide, within, enough, ep, p)

def written_index(+i: U32, +m: U32, +bound: Nat, +room: N.lt(Nat.add(Nat.add(U32.to_nat(i), U32.to_nat(m)), 3n), bound), wide: N.le(bound, L.pow2(32n))) ->
    {U32.to_nat(U32.add(i, m)) == Nat.add(U32.to_nat(i), U32.to_nat(m)) : Nat}:
  +q = Nat.add(U32.to_nat(i), U32.to_nat(m))
  L.u32_add_nat(i, m, N.lt_of_lt_of_le(q, bound, L.pow2(32n),
    N.lt_of_le_of_lt(q, Nat.add(q, 3n), bound, N.le_add_right(q, 3n), room), wide))

def content32(+i: U32, +t: Tree.Tree<U32>, +v: U32, +n: U32, +bound: Nat,
    h: W.canon(i, t), +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    +fit: N.le(Nat.add(4n, U32.to_nat(i)), U32.to_nat(n)), end: {String.length(W.observe(i, t) ++ Lane.lanes(4n, v)) == U32.to_nat(n) : Nat}) ->
    {W.observe(n, Field.put32(n, Packed.grow(i, t, n), i, v)) == W.observe(i, t) ++ Lane.lanes(4n, v) : String} &
    W.canon(n, Field.put32(n, Packed.grow(i, t, n), i, v)):
  +s = W.observe(i, t)
  +a = Packed.grow(i, t, n)
  +l = U32.to_nat(i)
  +le = N.le_trans(l, Nat.add(4n, l), U32.to_nat(n), N.le_add_left(l, 4n), fit)
  finish(n, Field.put32(n, a, i, v), s ++ Lane.lanes(4n, v), bound, room, wide, end,
    step4(n, a, i, v, s, bound, room, wide, fit, W.observed_length(i, t), grow(i, t, n, bound, h, room, wide, le)))

def write32_exact(+i: U32, +t: Tree.Tree<U32>, +v: U32, +cap: U32,
    ok: {Bool.and(U32.is_le(i, U32.min(cap, 2147483647)), U32.is_le(4, U32.sub(U32.min(cap, 2147483647), i))) == True{} : Bool}) ->
    {P.write_fixed32(v, V.bytes(i, t), cap) == V.view(Field.fixed32(True{}, i, t, v)) : Result<&2, &1, P.Error, B.Bytes>}:
  %Equal.sym(Bool, Bool.and(U32.is_le(i, U32.min(cap, 2147483647)), U32.is_le(4, U32.sub(U32.min(cap, 2147483647), i))), True{}, ok) :
    {P.write_fixed32.limit(_, i, Tree.reify(U32, t), v) == V.view(Field.fixed32(True{}, i, t, v)) : Result<&2, &1, P.Error, B.Bytes>}
  Field.fixed32_exact(True{}, i, t, v)

def write32(+i: U32, +t: Tree.Tree<U32>, +v: U32, +cap: U32, +bound: Nat,
    h: W.canon(i, t), fit: N.le(Nat.add(U32.to_nat(i), 4n), Cap.cap_at(cap)),
    +room: N.lt(Nat.add(Nat.add(U32.to_nat(i), 4n), 3n), bound), +wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.write_fixed32(v, V.bytes(i, t), cap), W.observe(i, t) ++ Lane.lanes(4n, v)):
  +n = U32.add(i, 4)
  +u = U32.to_nat(i)
  +text = W.observe(i, t) ++ Lane.lanes(4n, v)
  +a = Field.put32(n, Packed.grow(i, t, n), i, v)
  +en = written_index(i, 4, bound, room, wide)
  +need : N.le(Nat.add(4n, u), U32.to_nat(n)) =
    %Equal.sym(Nat, U32.to_nat(n), Nat.add(u, 4n), en) : N.le(Nat.add(4n, u), _)
    %Equal.sym(Nat, Nat.add(4n, u), Nat.add(u, 4n), N.add_comm(4n, u)) : N.le(_, Nat.add(u, 4n))
    N.le_refl(Nat.add(u, 4n))
  +rn : N.lt(Nat.add(U32.to_nat(n), 3n), bound) =
    %Equal.sym(Nat, U32.to_nat(n), Nat.add(u, 4n), en) : N.lt(Nat.add(_, 3n), bound)
    room
  %Equal.sym(Result<&2, &1, P.Error, B.Bytes>, P.write_fixed32(v, V.bytes(i, t), cap), V.view(V.Wrote{n, a}),
    write32_exact(i, t, v, cap, Cap.write_fits(i, 4, cap, fit))) : Cap.Encoded(_, text)
  Cap.observed(V.Wrote{n, a}, text,
    (n, (a, ({==}, content32(i, t, v, n, bound, h, rn, wide, need,
      Equal.sym(Nat, U32.to_nat(n), String.length(text), Read.end4(i, n, v, W.observe(i, t), Equal.sym(Nat, String.length(W.observe(i, t)), u, W.observed_length(i, t)), need)))))))

def prefix64(+i: U32, +j: U32, +n: U32, +t: Tree.Tree<U32>, +l: U32, +h: U32, +bound: Nat,
    clean: W.canon(i, t), +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    +low: N.le(Nat.add(4n, U32.to_nat(i)), U32.to_nat(n)), high: N.le(Nat.add(4n, U32.to_nat(j)), U32.to_nat(n)),
    at_high: {String.length(W.observe(i, t) ++ Lane.lanes(4n, l)) == U32.to_nat(j) : Nat}) ->
    Prefix(Bytes.depth(Bytes.words(n)), Field.put32(n, Field.put32(n, Packed.grow(i, t, n), i, l), j, h),
      (W.observe(i, t) ++ Lane.lanes(4n, l)) ++ Lane.lanes(4n, h)):
  +text = W.observe(i, t)
  +a = Packed.grow(i, t, n)
  +b = Field.put32(n, a, i, l)
  +u = U32.to_nat(i)
  +le = N.le_trans(u, Nat.add(4n, u), U32.to_nat(n), N.le_add_left(u, 4n), low)
  step4(n, b, j, h, text ++ Lane.lanes(4n, l), bound, room, wide, high, at_high,
    step4(n, a, i, l, text, bound, room, wide, low, W.observed_length(i, t), grow(i, t, n, bound, clean, room, wide, le)))

def write64_exact(+i: U32, +t: Tree.Tree<U32>, +v: P.Word64, +cap: U32,
    ok: {Bool.and(U32.is_le(i, U32.min(cap, 2147483647)), U32.is_le(8, U32.sub(U32.min(cap, 2147483647), i))) == True{} : Bool}) ->
    {P.write_fixed64(v, V.bytes(i, t), cap) == V.view(Field.fixed64(True{}, i, t, v)) : Result<&2, &1, P.Error, B.Bytes>}:
  %Equal.sym(Bool, Bool.and(U32.is_le(i, U32.min(cap, 2147483647)), U32.is_le(8, U32.sub(U32.min(cap, 2147483647), i))), True{}, ok) :
    {P.write_fixed64.limit(_, i, Tree.reify(U32, t), v) == V.view(Field.fixed64(True{}, i, t, v)) : Result<&2, &1, P.Error, B.Bytes>}
  Field.fixed64_exact(True{}, i, t, v)

def write64(+i: U32, +t: Tree.Tree<U32>, +h: U32, +l: U32, +cap: U32, +bound: Nat,
    clean: W.canon(i, t), fit: N.le(Nat.add(U32.to_nat(i), 8n), Cap.cap_at(cap)),
    +room: N.lt(Nat.add(Nat.add(U32.to_nat(i), 8n), 3n), bound), +wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.write_fixed64(P.Word64{h, l}, V.bytes(i, t), cap), W.observe(i, t) ++ (Lane.lanes(4n, l) ++ Lane.lanes(4n, h))):
  +v : P.Word64 = P.Word64{h, l}
  +n = U32.add(i, 8)
  +j = U32.add(i, 4)
  +u = U32.to_nat(i)
  +x = W.observe(i, t)
  +lo = Lane.lanes(4n, l)
  +hi = Lane.lanes(4n, h)
  +a = Field.put32(n, Field.put32(n, Packed.grow(i, t, n), i, l), j, h)
  +en = written_index(i, 8, bound, room, wide)
  +sum = Nat.add(u, 8n)
  +le = N.add_le_add_left(4n, 8n, u, {==})
  +low : N.le(Nat.add(4n, u), U32.to_nat(n)) =
    %Equal.sym(Nat, U32.to_nat(n), sum, en) : N.le(Nat.add(4n, u), _)
    %Equal.sym(Nat, Nat.add(4n, u), Nat.add(u, 4n), N.add_comm(4n, u)) : N.le(_, sum)
    le
  +ej = Read.add_inside(i, 4, n, low)
  +sum8 : {Nat.add(4n, Nat.add(u, 4n)) == sum : Nat} =
    Equal.trans(Nat, Nat.add(4n, Nat.add(u, 4n)), Nat.add(Nat.add(4n, u), 4n), sum,
      Equal.sym(Nat, Nat.add(Nat.add(4n, u), 4n), Nat.add(4n, Nat.add(u, 4n)), N.add_assoc(4n, u, 4n)),
      (%Equal.sym(Nat, Nat.add(4n, u), Nat.add(u, 4n), N.add_comm(4n, u)) : {Nat.add(_, 4n) == sum : Nat}; N.add_assoc(u, 4n, 4n)))
  +high : N.le(Nat.add(4n, U32.to_nat(j)), U32.to_nat(n)) =
    %Equal.sym(Nat, U32.to_nat(j), Nat.add(u, 4n), ej) : N.le(Nat.add(4n, _), U32.to_nat(n))
    %Equal.sym(Nat, Nat.add(4n, Nat.add(u, 4n)), sum, sum8) : N.le(_, U32.to_nat(n))
    %Equal.sym(Nat, U32.to_nat(n), sum, en) : N.le(sum, _)
    N.le_refl(sum)
  +rn : N.lt(Nat.add(U32.to_nat(n), 3n), bound) =
    %Equal.sym(Nat, U32.to_nat(n), sum, en) : N.lt(Nat.add(_, 3n), bound)
    room
  +p1 = Read.end4(i, n, l, x, Equal.sym(Nat, String.length(x), u, W.observed_length(i, t)), low)
  +p2 = Read.end4(j, n, h, x ++ lo, p1, high)
  +ee : {U32.to_nat(U32.add(j, 4)) == U32.to_nat(n) : Nat} =
    %Equal.sym(Nat, U32.to_nat(n), sum, en) : {U32.to_nat(U32.add(j, 4)) == _ : Nat}
    %Equal.sym(Nat, U32.to_nat(U32.add(j, 4)), Nat.add(U32.to_nat(j), 4n), Read.add_inside(j, 4, n, high)) : {_ == sum : Nat}
    %Equal.sym(Nat, U32.to_nat(j), Nat.add(u, 4n), ej) : {Nat.add(_, 4n) == sum : Nat}
    N.add_assoc(u, 4n, 4n)
  +end = Equal.trans(Nat, String.length((x ++ lo) ++ hi), U32.to_nat(U32.add(j, 4)), U32.to_nat(n),
    Equal.sym(Nat, U32.to_nat(U32.add(j, 4)), String.length((x ++ lo) ++ hi), p2), ee)
  %Equal.sym(Result<&2, &1, P.Error, B.Bytes>, P.write_fixed64(v, V.bytes(i, t), cap), V.view(V.Wrote{n, a}),
    write64_exact(i, t, v, cap, Cap.write_fits(i, 8, cap, fit))) : Cap.Encoded(_, x ++ (lo ++ hi))
  %Packed.append_assoc(x, lo, hi) : Cap.Encoded(V.view(V.Wrote{n, a}), _)
  Cap.observed(V.Wrote{n, a}, (x ++ lo) ++ hi, (n, (a, ({==},
    finish(n, a, (x ++ lo) ++ hi, bound, rn, wide, end,
      prefix64(i, j, n, t, l, h, bound, clean, rn, wide, low, high, Equal.sym(Nat, U32.to_nat(j), String.length(x ++ lo), p1)))))))
