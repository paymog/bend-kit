import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as Tree
import ./bits.bend as B
import ./huff-assign-proof.bend as A
import ./huff-assignment-frame-proof.bend as Frame
import ./huff-assignment-live-proof.bend as Live
import ./huff-block-exclusion-proof.bend as Exclude
import ./huff-block-slots-proof.bend as Block
import ./huff-count-proof.bend as Count
import ./huff-long-index-proof.bend as Long
import ./huff-physical-stride-proof.bend as P
import ./huff-reserve-fresh-proof.bend as Fresh
import ./huff-secondary-bounds-proof.bend as Bounds
import ./huff-secondary-exclusion-proof.bend as Geometry
import ./huff-secondary-slot-proof.bend as Slot
import ./huff-short-index-proof.bend as Short

def avoid(same: Bool, +msb: Bool, +root: U32, +max: U32, +len: U32, +code: U32, +w: U32, +target: U32, +table: Tree.Tree,
    +q: U32, +used: U32, +d: Nat, +limit: Nat,
    same_at: {U32.is_eq(target, B.prefix(msb, root, len, code)) == same : Bool}, field: {B.field(msb, root, w) == target : U32},
    one: Block.Live<Tree.get(table, target), used, Live.width(root, max), d, limit>,
    two: Block.Live<Tree.get(table, B.prefix(msb, root, len, code)), used, Live.width(root, max), d, limit>,
    a: N.le(U32.to_nat(root), U32.to_nat(len)), b: N.le(U32.to_nat(len), U32.to_nat(max)), wide: N.lt(U32.to_nat(max), 32n),
    apart: {U32.is_eq(target, B.prefix(msb, root, len, code)) == False{} : Bool} -> Fresh.Apart(Tree.get(table, target), Tree.get(table, B.prefix(msb, root, len, code))),
    absent: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32} -> Empty,
    small: N.lt(U32.to_nat(Long.local_offset(msb, w, root, max)), Live.width(root, max)),
    address: {Nat.add(U32.to_nat(Slot.base(Tree.get(table, target))), U32.to_nat(Long.local_offset(msb, w, root, max))) == U32.to_nat(q) : Nat},
    hit: P.At<A.repetitions(max, len), U32.to_nat(Slot.base(Tree.get(table, B.prefix(msb, root, len, code)))), U32.to_nat(Long.local_start(msb, root, len, max, code)),
      U32.to_nat(A.step_size(msb, U32.sub(len, root))), U32.to_nat(q), Live.width(root, max)>) -> Empty:
  match same:
    case True{}:
      +prefix = B.prefix(msb, root, len, code)
      +e = Tree.get(table, prefix)
      +offset = U32.to_nat(Long.local_offset(msb, w, root, max))
      +key = Count.same_index(target, prefix, same_at)
      nth : {B.field(msb, root, w) == prefix : U32} = Equal.trans(U32, B.field(msb, root, w), target, prefix, field, key)
      same_addr : {Nat.add(U32.to_nat(Slot.base(e)), offset) == U32.to_nat(q) : Nat} =
        (%key : {Nat.add(U32.to_nat(Slot.base(Tree.get(table, _))), offset) == U32.to_nat(q) : Nat}; address)
      absent(Geometry.same_block(msb, root, max, len, code, w, e, q, a, b, wide, nth, same_addr, hit))
    case False{}:
      Exclude.collision(Tree.get(table, target), Tree.get(table, B.prefix(msb, root, len, code)), used, Live.width(root, max), d, limit,
        A.repetitions(max, len), U32.to_nat(Long.local_start(msb, root, len, max, code)), U32.to_nat(A.step_size(msb, U32.sub(len, root))),
        U32.to_nat(Long.local_offset(msb, w, root, max)), U32.to_nat(q), one, two, hit, apart(same_at), small, address)

def avoid_live(+msb: Bool, +root: U32, +max: U32, +len: U32, +code: U32, +sym: U32, +w: U32, +target: U32, +table: Tree.Tree, +live: Tree.Tree,
    +q: U32, +used: U32, +d: Nat, +limit: Nat, +word: {L.pow2(32n) == limit : Nat}, field: {B.field(msb, root, w) == target : U32},
    +one: Block.Live<Tree.get(table, target), used, Live.width(root, max), d, limit>,
    +two: Block.Live<Tree.get(table, B.prefix(msb, root, len, code)), used, Live.width(root, max), d, limit>,
    +a: N.le(U32.to_nat(root), U32.to_nat(len)), +b: N.le(U32.to_nat(len), U32.to_nat(max)), +wide: N.lt(U32.to_nat(max), 32n),
    apart: {U32.is_eq(target, B.prefix(msb, root, len, code)) == False{} : Bool} -> Fresh.Apart(Tree.get(table, target), Tree.get(table, B.prefix(msb, root, len, code))),
    absent: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32} -> Empty,
    small: N.lt(U32.to_nat(Long.local_offset(msb, w, root, max)), Live.width(root, max)),
    address: {Nat.add(U32.to_nat(Slot.base(Tree.get(table, target))), U32.to_nat(Long.local_offset(msb, w, root, max))) == U32.to_nat(q) : Nat},
    fixed: {Tree.get(live, B.prefix(msb, root, len, code)) == Tree.get(table, B.prefix(msb, root, len, code)) : U32}) ->
    Frame.Miss(True{}, Frame.patch(True{}, msb, root, max, B.Encoding{sym, len, code}, live), d, q):
  Block.Live{rank, index, packed, at, base_at, depth_fit, range} = two
  +key = B.prefix(msb, root, len, code)
  +e = Tree.get(table, key)
  +n = A.repetitions(max, len)
  +step = A.step_size(msb, U32.sub(len, root))
  %Equal.sym(U32, Tree.get(live, key), e, fixed) : Frame.Miss(True{}, Frame.Write{n, A.sub_position(msb, root, max, len, code, _), step, A.pack(sym, len)}, d, q)
  Slot.miss(msb, root, len, max, code, e, d, q, limit, word, a, b, wide, range, Bounds.local(msb, root, len, max, code, a, b, wide),
    hit => avoid(U32.is_eq(target, key), msb, root, max, len, code, w, target, table, q, used, d, limit, {==}, field, one, two, a, b, wide,
      apart, absent, small, address, hit))
