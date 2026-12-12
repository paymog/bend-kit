import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as Tree
import ./bits.bend as B
import ./huff-assign-proof.bend as A
import ./huff-assignment-bounds-proof.bend as Bounds
import ./huff-assignment-frame-proof.bend as Frame
import ./huff-fill-proof.bend as Fill
import ./huff-root-preservation-proof.bend as Root
import ./huff-root-visit-proof.bend as Visit
import ./huff-short-index-proof.bend as Short
import ./huff-stride-proof.bend as S

def plan_hit(msb: Bool, +root: U32, +len: U32, +code: U32, +w: U32,
    +fits: N.le(U32.to_nat(len), U32.to_nat(root)), wide: N.le(U32.to_nat(root), 32n),
    len_fit: N.lt(U32.to_nat(len), 32n), gap: N.lt(U32.to_nat(U32.sub(root, len)), 32n),
    read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}) ->
    S.Hit<A.repetitions(root, len), U32.to_nat(A.short_position(msb, root, len, code)), U32.to_nat(A.step_size(msb, len)), U32.to_nat(B.field(msb, root, w))>:
  match msb:
    case True{}: Short.msb_hit(w, root, len, code, wide, fits, gap, read)
    case False{}: Short.lsb_hit(w, root, len, code, fits, len_fit, gap, read)

def hit_of(+msb: Bool, +root: U32, +len: U32, +code: U32, +sym: U32, +w: U32, +limit: Nat,
    bounds: Bounds.Bounds(U32.to_nat(root), A.repetitions(root, len), A.short_position(msb, root, len, code), A.step_size(msb, len), limit),
    rank: S.Hit<A.repetitions(root, len), U32.to_nat(A.short_position(msb, root, len, code)), U32.to_nat(A.step_size(msb, len)), U32.to_nat(B.field(msb, root, w))>) ->
    Frame.Hit(True{}, Frame.patch(False{}, msb, root, 0, B.Encoding{sym, len, code}, Tree.Leaf{0}), U32.to_nat(root), B.field(msb, root, w), limit):
  (fits, room) = bounds
  (fits, (room, rank))

def hit(+msb: Bool, +root: U32, +len: U32, +code: U32, +sym: U32, +w: U32, +limit: Nat, +word: {L.pow2(32n) == limit : Nat},
    +fits: N.le(U32.to_nat(len), U32.to_nat(root)), +wide: N.lt(U32.to_nat(root), 32n),
    +len_fit: N.lt(U32.to_nat(len), 32n), +gap: N.lt(U32.to_nat(U32.sub(root, len)), 32n),
    valid: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len))), twice: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit),
    read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}) ->
    Frame.Hit(True{}, Frame.patch(False{}, msb, root, 0, B.Encoding{sym, len, code}, Tree.Leaf{0}), U32.to_nat(root), B.field(msb, root, w), limit):
  hit_of(msb, root, len, code, sym, w, limit, Bounds.short(msb, root, len, code, limit, word, fits, wide, len_fit, gap, valid, twice),
    plan_hit(msb, root, len, code, w, fits, N.le_of_lt(U32.to_nat(root), 32n, wide), len_fit, gap, read))

def miss_of(+msb: Bool, +root: U32, +len: U32, +code: U32, +sym: U32, +w: U32, +limit: Nat, word: {L.pow2(32n) == limit : Nat},
    bounds: Bounds.Bounds(U32.to_nat(root), A.repetitions(root, len), A.short_position(msb, root, len, code), A.step_size(msb, len), limit),
    exclude: S.Hit<A.repetitions(root, len), U32.to_nat(A.short_position(msb, root, len, code)), U32.to_nat(A.step_size(msb, len)), U32.to_nat(B.field(msb, root, w))> -> Empty) ->
    Frame.Miss(True{}, Frame.patch(False{}, msb, root, 0, B.Encoding{sym, len, code}, Tree.Leaf{0}), U32.to_nat(root), B.field(msb, root, w)):
  (safe, room) = bounds
  +n = A.repetitions(root, len)
  +i = A.short_position(msb, root, len, code)
  +s = A.step_size(msb, len)
  +q = B.field(msb, root, w)
  (safe, Root.no_visit(Fill.visited(n, i, s, q), n, i, s, q, limit, word, room, {==}, exclude))

def miss(+msb: Bool, +root: U32, +len: U32, +code: U32, +sym: U32, +w: U32, +limit: Nat, +word: {L.pow2(32n) == limit : Nat},
    +fits: N.le(U32.to_nat(len), U32.to_nat(root)), +wide: N.lt(U32.to_nat(root), 32n),
    +len_fit: N.lt(U32.to_nat(len), 32n), +gap: N.lt(U32.to_nat(U32.sub(root, len)), 32n),
    +valid: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len))), twice: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit),
    absent: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32} -> Empty) ->
    Frame.Miss(True{}, Frame.patch(False{}, msb, root, 0, B.Encoding{sym, len, code}, Tree.Leaf{0}), U32.to_nat(root), B.field(msb, root, w)):
  miss_of(msb, root, len, code, sym, w, limit, word, Bounds.short(msb, root, len, code, limit, word, fits, wide, len_fit, gap, valid, twice),
    before => absent(Visit.read(msb, root, len, code, w, fits, wide, len_fit, gap, valid, before)))
