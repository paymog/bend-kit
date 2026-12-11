import Base
import ./mask-lanes-proof.bend as Lane
import ./mask-word-proof.bend as Mask
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/u32.bend as MU32
import bend-mathlib@0.8.0.0/bool.bend as MBool

def slot_inside(+i: U32, +size: Nat, h: MNat.lt(U32.to_nat(i), Nat.mul(size, 4n))) -> MNat.lt(U32.to_nat(Lane.slot(i)), size):
  +q = U32.to_nat(Lane.slot(i))
  MNat.lt_of_mul_lt_mul_right(q, size, 4n,
    MNat.lt_of_le_of_lt(Nat.mul(q, 4n), U32.to_nat(i), Nat.mul(size, 4n),
      (%Packed.index_nat(i) : MNat.le(Nat.mul(q, 4n), _); MNat.le_add_right(Nat.mul(q, 4n), U32.to_nat(U32.and(i, 3)))), h))

def slot_le(+i: U32, +len: U32, h: MNat.le(U32.to_nat(i), U32.to_nat(len))) -> MNat.le(U32.to_nat(Lane.slot(i)), U32.to_nat(Lane.slot(len))):
  %Equal.sym(Nat, U32.to_nat(Lane.slot(i)), Nat.div(U32.to_nat(i), 4n), Field.shrn_nat(i, 2n)) : MNat.le(_, U32.to_nat(Lane.slot(len)))
  %Equal.sym(Nat, U32.to_nat(Lane.slot(len)), Nat.div(U32.to_nat(len), 4n), Field.shrn_nat(len, 2n)) : MNat.le(Nat.div(U32.to_nat(i), 4n), _)
  MNat.div_le_div(U32.to_nat(i), U32.to_nat(len), 3n, h)

def same_lane_prefix(+i: U32, +len: U32, es: {Lane.slot(i) == Lane.slot(len) : U32}, h: MNat.lt(U32.to_nat(i), U32.to_nat(len))) ->
    MNat.lt(U32.to_nat(U32.and(i, 3)), U32.to_nat(U32.and(len, 3))):
  +q = U32.to_nat(Lane.slot(len))
  +a = U32.to_nat(U32.and(i, 3))
  +b = U32.to_nat(U32.and(len, 3))
  MNat.lt_of_add_lt_add_left(Nat.mul(q, 4n), a, b,
    (%es : MNat.lt(Nat.add(Nat.mul(U32.to_nat(_), 4n), a), Nat.add(Nat.mul(q, 4n), b))
     %Equal.sym(Nat, Nat.add(Nat.mul(U32.to_nat(Lane.slot(i)), 4n), a), U32.to_nat(i), Packed.index_nat(i)) : MNat.lt(_, Nat.add(Nat.mul(q, 4n), b))
     %Equal.sym(Nat, Nat.add(Nat.mul(q, 4n), b), U32.to_nat(len), Packed.index_nat(len)) : MNat.lt(U32.to_nat(i), _)
     h))

def byte_prefix(+i: U32, +len: U32, h: MNat.lt(U32.to_nat(U32.and(i, 3)), U32.to_nat(U32.and(len, 3))), fi: Packed.Lane(i), fn: Packed.Lane(len)) ->
    MNat.le(Nat.add(Lane.offset(i), 8n), Lane.offset(len)):
  (ei, xi) = fi
  (en, xn) = fn
  +a = U32.to_nat(U32.and(i, 3))
  +b = U32.to_nat(U32.and(len, 3))
  %ei : MNat.le(Nat.add(_, 8n), Lane.offset(len))
  %en : MNat.le(Nat.add(Nat.mul(a, 8n), 8n), _)
  %MNat.succ_mul(a, 8n) : MNat.le(_, Nat.mul(b, 8n))
  MNat.mul_le_mul_right(1n+a, b, 8n, MNat.succ_le_of_lt(a, b, h))

def partial_slot(stage: Nat, +len: U32, +cap: Nat, es: {U32.to_nat(U32.and(len, 3)) == stage : Nat},
    nz: {U32.is_eq(U32.and(len, 3), 0) == False{} : Bool}, h: MNat.le(U32.to_nat(len), Nat.mul(cap, 4n))) -> MNat.lt(U32.to_nat(Lane.slot(len)), cap):
  match stage:
    case 0n:
      +e = Lemmas.u32_to_nat_inj(U32.and(len, 3), 0, es)
      +bad : {True{} == False{} : Bool} = (%e : {U32.is_eq(_, 0) == False{} : Bool}; nz)
      Empty.absurd(MNat.lt(U32.to_nat(Lane.slot(len)), cap), MBool.true_ne_false()(bad))
    case 1n+p:
      Packed.partial_word_bound(len, cap, p, es, h)

def trim.before(+len: U32, +i: U32, +t: Tree.Tree<U32>, +depth: Nat, +hd: MNat.lt(depth, 32n),
    sh: Bound.shape(depth, Packed.as_bits(t)), past: MNat.le(U32.to_nat(len), Nat.mul(Lemmas.pow2(depth), 4n)),
    +before: MNat.lt(U32.to_nat(Lane.slot(i)), U32.to_nat(Lane.slot(len))), nz: {U32.is_eq(U32.and(len, 3), 0) == False{} : Bool}) ->
    {Packed.peek(Mask.trim_tree.if(False{}, t, Lane.slot(len), U32.mul(U32.and(len, 3), 8)), i) == Packed.peek(t, i) : U32}:
  +q = U32.to_nat(Lane.slot(len))
  +r = U32.to_nat(U32.and(len, 3))
  +j = U32.to_nat(Lane.slot(i))
  +cap = Lemmas.pow2(depth)
  +end_in = partial_slot(r, len, cap, {==}, nz, past)
  +in = MNat.lt_trans(j, q, cap, before, end_in)
  Lane.trim.other(False{}, t, Lane.slot(len), U32.mul(U32.and(len, 3), 8), i,
    Packed.apart_bounded(depth, t, Lane.slot(len), Lane.slot(i), sh, hd, end_in, in, Packed.u32_eq_false_gt(Lane.slot(i), Lane.slot(len), before)))

def trim.slot(same: Bool, +len: U32, +i: U32, +t: Tree.Tree<U32>, +depth: Nat, +hd: MNat.lt(depth, 32n), sh: Bound.shape(depth, Packed.as_bits(t)),
    past: MNat.le(U32.to_nat(len), Nat.mul(Lemmas.pow2(depth), 4n)), +inside: MNat.lt(U32.to_nat(i), U32.to_nat(len)),
    nz: {U32.is_eq(U32.and(len, 3), 0) == False{} : Bool}, e: {Nat.is_lt(U32.to_nat(Lane.slot(i)), U32.to_nat(Lane.slot(len))) == same : Bool}) ->
    {Packed.peek(Mask.trim_tree.if(False{}, t, Lane.slot(len), U32.mul(U32.and(len, 3), 8)), i) == Packed.peek(t, i) : U32}:
  match same:
    case True{}:
      trim.before(len, i, t, depth, hd, sh, past, e, nz)
    case False{}:
      +a = U32.to_nat(Lane.slot(i))
      +b = U32.to_nat(Lane.slot(len))
      +el = Lemmas.u32_to_nat_inj(Lane.slot(i), Lane.slot(len),
        MNat.le_antisymm(a, b, slot_le(i, len, MNat.le_of_lt(U32.to_nat(i), U32.to_nat(len), inside)), MNat.le_of_not_lt(a, b, e)))
      +room = byte_prefix(i, len, same_lane_prefix(i, len, el, inside), Packed.lane_facts(i), Packed.lane_facts(len))
      %el : {Packed.peek(Mask.trim_tree.if(False{}, t, _, U32.mul(U32.and(len, 3), 8)), i) == Packed.peek(t, i) : U32}
      Lane.trim.same(False{}, t, U32.mul(U32.and(len, 3), 8), i, room)

def trim.if(whole: Bool, +len: U32, +i: U32, +t: Tree.Tree<U32>, +depth: Nat, +hd: MNat.lt(depth, 32n), sh: Bound.shape(depth, Packed.as_bits(t)),
    past: MNat.le(U32.to_nat(len), Nat.mul(Lemmas.pow2(depth), 4n)), inside: MNat.lt(U32.to_nat(i), U32.to_nat(len)),
    e: {U32.is_eq(U32.and(len, 3), 0) == whole : Bool}) ->
    {Packed.peek(Mask.trim_tree.if(whole, t, Lane.slot(len), U32.mul(U32.and(len, 3), 8)), i) == Packed.peek(t, i) : U32}:
  match whole:
    case True{}:
      {==}
    case False{}:
      trim.slot(Nat.is_lt(U32.to_nat(Lane.slot(i)), U32.to_nat(Lane.slot(len))), len, i, t, depth, hd, sh, past, inside, e, {==})

def trim(+len: U32, +i: U32, +t: Tree.Tree<U32>, +depth: Nat, +hd: MNat.lt(depth, 32n), sh: Bound.shape(depth, Packed.as_bits(t)),
    past: MNat.le(U32.to_nat(len), Nat.mul(Lemmas.pow2(depth), 4n)), inside: MNat.lt(U32.to_nat(i), U32.to_nat(len))) ->
    {Packed.peek(Mask.trim_tree(len, t), i) == Packed.peek(t, i) : U32}:
  trim.if(U32.is_eq(U32.and(len, 3), 0), len, i, t, depth, hd, sh, past, inside, {==})