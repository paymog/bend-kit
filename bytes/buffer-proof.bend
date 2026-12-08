# slice, append and concat on canonical buffers, through the copy model.
import Base
import ./bytes.bend as Bytes
import ./lane-proof.bend as Lane
import ./append-proof.bend as Packed
import ./canonical-model.bend as Model
import ./from-pad-proof.bend as Pad
import ./ops-proof.bend as Ops
import ./reverse-proof.bend as Reverse
import ./copy-model.bend as Copy
import ./LAWS.bend as Laws
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool
import ./slice-proof.bend as Slice

def slice_model.tree(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Laws.right(Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n)) == String.take(String.drop(Laws.str(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)) : String}:
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n), (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{Slice.slice_count(start, n, len), Tree.reify(U32, Slice.slice_tree(start, n, len, t))}), Slice.slice_bridge(len, t, start, n)) : {Laws.right(_) == String.take(String.drop(Laws.str(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)) : String}
  Slice.slice_str.tree(len, t, start, n, h, limit, hn, hu)

def slice_canonical.tree2(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Laws.rightb(Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n))) == True{} : Bool}:
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n), (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{Slice.slice_count(start, n, len), Tree.reify(U32, Slice.slice_tree(start, n, len, t))}), Slice.slice_bridge(len, t, start, n)) : {Bytes.canonical(Laws.rightb(_)) == True{} : Bool}
  Slice.slice_canonical.tree(len, t, start, n, h, limit, hn, hu)

def slice_model.snapshot(+len: U32, -a: Array<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Laws.right(Bytes.slice(Bytes.Bytes{len, a}, start, n)) == String.take(String.drop(Laws.str(Bytes.Bytes{len, a}), U32.to_nat(start)), U32.to_nat(n)) : String}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = slice_model.tree(len, t, start, n, ht, limit, hn, hu)
      %et : {Laws.right(Bytes.slice(Bytes.Bytes{len, _}, start, n)) == String.take(String.drop(Laws.str(Bytes.Bytes{len, _}), U32.to_nat(start)), U32.to_nat(n)) : String}
      proof

# slice copies the window String.take(String.drop(s, start), n) of a canonical buffer's bytes.
def slice_model(+len: U32, a: Array<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Laws.right(Bytes.slice(Bytes.Bytes{len, a}, start, n)) == String.take(String.drop(Laws.str(Bytes.Bytes{len, a}), U32.to_nat(start)), U32.to_nat(n)) : String}:
  slice_model.snapshot(len, a, start, n, h, limit, hn, hu, Tree.snapshot(U32, a))

def slice_canonical.snapshot(+len: U32, -a: Array<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) -> {Bytes.canonical(Laws.rightb(Bytes.slice(Bytes.Bytes{len, a}, start, n))) == True{} : Bool}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      +proof = slice_canonical.tree2(len, t, start, n, ht, limit, hn, hu)
      %et : {Bytes.canonical(Laws.rightb(Bytes.slice(Bytes.Bytes{len, _}, start, n))) == True{} : Bool}
      proof

# slice of a canonical buffer is canonical.
def slice_canonical(+len: U32, a: Array<U32>, +start: U32, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Laws.rightb(Bytes.slice(Bytes.Bytes{len, a}, start, n))) == True{} : Bool}:
  slice_canonical.snapshot(len, a, start, n, h, limit, hn, hu, Tree.snapshot(U32, a))

# Depth is the fewest levels that hold w words.
def pow2_lt_inv.pick(c: Bool, +a: Nat, +b: Nat, +e: {Nat.is_lt(a, b) == c : Bool}, h: MNat.lt(Lemmas.pow2(a), Lemmas.pow2(b))) -> MNat.lt(a, b):
  match c:
    case True{}:
      e
    case False{}:
      Empty.absurd(MNat.lt(a, b), MNat.lt_irrefl(Lemmas.pow2(a))(MNat.lt_of_lt_of_le(Lemmas.pow2(a), Lemmas.pow2(b), Lemmas.pow2(a), h, Packed.pow2_le(b, a, MNat.le_of_not_lt(a, b, e)))))

def depth_min(f: Nat, more: Bool, +w: U32, +d: Nat, +cap: U32, +e: Nat, +power: Nat, +h30: MNat.lt(Lemmas.pow2(30n), power), +hpow: MNat.le(power, Lemmas.pow2(32n)), +hcap: {U32.to_nat(cap) == Lemmas.pow2(d) : Nat}, +emore: {U32.is_lt(cap, w) == more : Bool}, +hw: MNat.le(U32.to_nat(w), Lemmas.pow2(e)), +hde: MNat.le(d, e), +he: MNat.le(e, 30n)) -> MNat.le(Bytes.depth.go(f, more, w, d, cap), e):
  match f more:
    case 0n _:
      hde
    case 1n+p False{}:
      hde
    case 1n+ +p True{}:
      +lt1 : MNat.lt(Lemmas.pow2(d), Lemmas.pow2(e)) = MNat.lt_of_lt_of_le(Lemmas.pow2(d), U32.to_nat(w), Lemmas.pow2(e), (%hcap : MNat.lt(_, U32.to_nat(w)); Bound.u32_lt_bound(cap, w, emore)), hw)
      +hlt = pow2_lt_inv.pick(Nat.is_lt(d, e), d, e, {==}, lt1)
      +hd1 : MNat.le(1n+d, e) = MNat.succ_le_of_lt(d, e, hlt)
      +p32 : MNat.lt(Lemmas.pow2(1n+d), power) = MNat.lt_of_le_of_lt(Lemmas.pow2(1n+d), Lemmas.pow2(30n), power, Packed.pow2_le(1n+d, 30n, MNat.le_trans(1n+d, e, 30n, hd1, he)), h30)
      +hc = Packed.cap_double(cap, 2, Lemmas.pow2(d), power, hcap, {==}, p32, hpow)
      depth_min(p, U32.is_lt(U32.mul(cap, 2), w), w, 1n+d, U32.mul(cap, 2), e, power, h30, hpow, hc, {==}, hw, hd1, he)

# Keep 2^32 opaque: https://github.com/bendlang/bend/issues/1071.
def words_cap.at(+n: U32, +limit: Nat, +power: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hl: MNat.le(limit, power), +ep: {Nat.mul(Lemmas.pow2(30n), 4n) == power : Nat}, +h30: MNat.lt(Lemmas.pow2(30n), power), +hpow: MNat.le(power, Lemmas.pow2(32n))) -> MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(Bytes.depth(Bytes.words(n)))):
  +ew = Packed.words_nat(n, limit, hn, MNat.le_trans(limit, power, Lemmas.pow2(32n), hl, hpow))
  +h4 : MNat.le(Nat.add(U32.to_nat(n), 3n), Nat.mul(Lemmas.pow2(30n), 4n)) = (%Equal.sym(Nat, Nat.mul(Lemmas.pow2(30n), 4n), power, ep) : MNat.le(Nat.add(U32.to_nat(n), 3n), _); MNat.le_of_lt(Nat.add(U32.to_nat(n), 3n), power, MNat.lt_of_lt_of_le(Nat.add(U32.to_nat(n), 3n), limit, power, hn, hl)))
  +hw : MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(30n)) = (%Equal.sym(Nat, U32.to_nat(Bytes.words(n)), Nat.div(Nat.add(U32.to_nat(n), 3n), 4n), ew) : MNat.le(_, Lemmas.pow2(30n)); Packed.rounded_ceiling(U32.to_nat(n), Lemmas.pow2(30n), h4))
  Ops.fst(MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(Bytes.depth(Bytes.words(n)))), MNat.le(Bytes.depth(Bytes.words(n)), 30n), Packed.depth_actual(Bytes.words(n), 30n, 2n, power, {==}, hw, h30, hpow))

def words_cap(+n: U32, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(Bytes.depth(Bytes.words(n)))):
  words_cap.at(n, limit, Lemmas.pow2(32n), hn, hu, Packed.pow2_four(30n), Field.pow2_lt(30n, 32n, {==}), MNat.le_refl(Lemmas.pow2(32n)))

def depth30(+n: U32, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.le(Bytes.depth(Bytes.words(n)), 30n):
  Ops.snd(MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(Bytes.depth(Bytes.words(n))), 4n)), MNat.le(Bytes.depth(Bytes.words(n)), 30n), Packed.alloc_capacity(n, limit, hn, hu))

# When a buffer has room for n bytes, n bytes need the same depth.
def depth_room(+la: U32, +n: U32, +limit: Nat, +hla: MNat.lt(Nat.add(U32.to_nat(la), 3n), limit), +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +hle: MNat.le(U32.to_nat(la), U32.to_nat(n)), +room: {Bytes.room(la, n) == True{} : Bool}) -> {Bytes.depth(Bytes.words(n)) == Bytes.depth(Bytes.words(la)) : Nat}:
  +dla = Bytes.depth(Bytes.words(la))
  +dn = Bytes.depth(Bytes.words(n))
  +hela = depth30(la, limit, hla, hu)
  +hen = depth30(n, limit, hn, hu)
  +hr : MNat.le(U32.to_nat(Bytes.words(n)), U32.to_nat(U32.shln(1, dla))) = Equal.trans(Bool, Nat.is_le(U32.to_nat(Bytes.words(n)), U32.to_nat(U32.shln(1, dla))), U32.is_le(Bytes.words(n), U32.shln(1, dla)), True{}, Equal.sym(Bool, U32.is_le(Bytes.words(n), U32.shln(1, dla)), Nat.is_le(U32.to_nat(Bytes.words(n)), U32.to_nat(U32.shln(1, dla))), Lemmas.u32_is_le_nat(Bytes.words(n), U32.shln(1, dla))), room)
  +hwn : MNat.le(U32.to_nat(Bytes.words(n)), Lemmas.pow2(dla)) = (%Field.shln_one_nat(dla, MNat.lt_of_le_of_lt(dla, 30n, 32n, hela, {==})) : MNat.le(U32.to_nat(Bytes.words(n)), _); hr)
  +a = depth_min(32n, U32.is_lt(1, Bytes.words(n)), Bytes.words(n), 0n, 1, dla, Lemmas.pow2(32n), Field.pow2_lt(30n, 32n, {==}), MNat.le_refl(Lemmas.pow2(32n)), {==}, {==}, hwn, MNat.zero_le(dla), hela)
  +ewa = Packed.words_nat(la, limit, hla, hu)
  +ewn = Packed.words_nat(n, limit, hn, hu)
  +hww : MNat.le(U32.to_nat(Bytes.words(la)), U32.to_nat(Bytes.words(n))) = (
    %Equal.sym(Nat, U32.to_nat(Bytes.words(la)), Nat.div(Nat.add(U32.to_nat(la), 3n), 4n), ewa) : MNat.le(_, U32.to_nat(Bytes.words(n)))
    %Equal.sym(Nat, U32.to_nat(Bytes.words(n)), Nat.div(Nat.add(U32.to_nat(n), 3n), 4n), ewn) : MNat.le(Nat.div(Nat.add(U32.to_nat(la), 3n), 4n), _)
    MNat.div_le_div(Nat.add(U32.to_nat(la), 3n), Nat.add(U32.to_nat(n), 3n), 3n, MNat.add_le_add_right(U32.to_nat(la), U32.to_nat(n), 3n, hle)))
  +b = depth_min(32n, U32.is_lt(1, Bytes.words(la)), Bytes.words(la), 0n, 1, dn, Lemmas.pow2(32n), Field.pow2_lt(30n, 32n, {==}), MNat.le_refl(Lemmas.pow2(32n)), {==}, {==}, MNat.le_trans(U32.to_nat(Bytes.words(la)), U32.to_nat(Bytes.words(n)), Lemmas.pow2(dn), hww, words_cap(n, limit, hn, hu)), MNat.zero_le(dn), hen)
  MNat.le_antisymm(dn, dla, a, b)

# What grow hands append: the left bytes, then zeros, in a tree as deep as n bytes need.
def GrowFacts(+la: U32, +n: U32, +a: Tree.Tree<U32>, +g: Tree.Tree<U32>) -> Type:
  Model.Shape3(Bytes.depth(Bytes.words(n)), g) & ({Model.take_s(U32.to_nat(la), Model.bytes_of(g)) == Model.take_s(U32.to_nat(la), Model.bytes_of(a)) : String} & Lane.Zero(Lane.drop_s(U32.to_nat(la), Model.bytes_of(g))))

def grow_facts(fits: Bool, +la: U32, +a: Tree.Tree<U32>, +n: U32, +h: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), +hle: MNat.le(U32.to_nat(la), U32.to_nat(n)), +e: {Bytes.room(la, n) == fits : Bool}) -> GrowFacts(la, n, a, Packed.grow.if(fits, la, a, n)):
  match fits:
    case True{}:
      +dla = Bytes.depth(Bytes.words(la))
      +hc = Model.and_right(U32.is_le(la, 4294967292), Bytes.canonical.go(dla, Tree.reify(U32, a), la), h)
      +hla : MNat.lt(Nat.add(U32.to_nat(la), 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(la), 3n), Nat.add(U32.to_nat(n), 3n), limit, MNat.add_le_add_right(U32.to_nat(la), U32.to_nat(n), 3n, hle), hn)
      +ed = depth_room(la, n, limit, hla, hn, hu, hle, e)
      ((%Equal.sym(Nat, Bytes.depth(Bytes.words(n)), dla, ed) : Model.Shape3(_, a); Model.triple(dla, a, Reverse.shape_of_canon(dla, a, la, hc))),
       ({==}, Model.canon_zero(dla, a, la, U32.is_lt(la, Model.half_u(dla)), {==}, Model.triple(dla, a, Reverse.shape_of_canon(dla, a, la, hc)), Reverse.depth_of(la, limit, hla, hu), hc)))
    case False{}:
      +dla = Bytes.depth(Bytes.words(la))
      +dn = Bytes.depth(Bytes.words(n))
      +hc = Model.and_right(U32.is_le(la, 4294967292), Bytes.canonical.go(dla, Tree.reify(U32, a), la), h)
      +hla : MNat.lt(Nat.add(U32.to_nat(la), 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(la), 3n), Nat.add(U32.to_nat(n), 3n), limit, MNat.add_le_add_right(U32.to_nat(la), U32.to_nat(n), 3n, hle), hn)
      +lan = U32.to_nat(la)
      +z = Packed.fresh(dn)
      +g = Packed.copy(la, a, z, 0, 0)
      +lal : MNat.lt(lan, limit) = MNat.lt_of_le_of_lt(lan, Nat.add(lan, 3n), limit, MNat.le_add_right(lan, 3n), hla)
      +capa = Reverse.cap_of(la, limit, hla, hu)
      +cm = Copy.copy_model(la, dla, dn, a, z, 0, 0, Reverse.shape_of_canon(dla, a, la, hc), Packed.fresh_shape(dn), Reverse.depth_of(la, limit, hla, hu), Reverse.depth_of(n, limit, hn, hu), capa, MNat.le_trans(lan, U32.to_nat(n), Nat.mul(Lemmas.pow2(dn), 4n), hle, Reverse.cap_of(n, limit, hn, hu)), limit, hu, lal, lal)
      +x = Model.take_s(lan, Model.bytes_of(a))
      +rest = Lane.drop_s(lan, Model.bytes_of(z))
      +hx : MNat.le(lan, String.length(Model.bytes_of(a))) = (%Equal.sym(Nat, String.length(Model.bytes_of(a)), Nat.mul(Lemmas.pow2(dla), 4n), Model.len_bytes(dla, a, Reverse.shape_of_canon(dla, a, la, hc))) : MNat.le(lan, _); capa)
      +lx = Model.length_take(lan, Model.bytes_of(a), hx)
      +eg : {Model.bytes_of(g) == x ++ rest : String} = Equal.trans(String, Model.bytes_of(g), x ++ Lane.drop_s(String.length(x), Model.bytes_of(z)), x ++ rest, cm, Equal.cong(Nat, String, k => x ++ Lane.drop_s(k, Model.bytes_of(z)), String.length(x), lan, lx))
      +et : {Model.take_s(lan, Model.bytes_of(g)) == x : String} = Equal.trans(String, Model.take_s(lan, Model.bytes_of(g)), Model.take_s(lan, x ++ rest), x, Equal.cong(String, String, k => Model.take_s(lan, k), Model.bytes_of(g), x ++ rest, eg),
        Equal.trans(String, Model.take_s(lan, x ++ rest), Model.take_s(String.length(x), x ++ rest), x, Equal.cong(Nat, String, k => Model.take_s(k, x ++ rest), lan, String.length(x), Equal.sym(Nat, String.length(x), lan, lx)), Model.take_append_len(x, rest)))
      +ed : {Lane.drop_s(lan, Model.bytes_of(g)) == rest : String} = Equal.trans(String, Lane.drop_s(lan, Model.bytes_of(g)), Lane.drop_s(lan, x ++ rest), rest, Equal.cong(String, String, k => Lane.drop_s(lan, k), Model.bytes_of(g), x ++ rest, eg),
        Equal.trans(String, Lane.drop_s(lan, x ++ rest), Lane.drop_s(String.length(x), x ++ rest), rest, Equal.cong(Nat, String, k => Lane.drop_s(k, x ++ rest), lan, String.length(x), Equal.sym(Nat, String.length(x), lan, lx)), Model.drop_append_len(x, rest)))
      (Model.triple(dn, g, Packed.copy_shape(dn, la, a, z, 0, 0, Packed.fresh_shape(dn))), (et, Ops.zero_rw(Lane.drop_s(lan, Model.bytes_of(g)), rest, ed, Pad.zero_drop(lan, Model.bytes_of(z), Pad.zero_fresh(dn)))))

def append_from_grow(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), gf: GrowFacts(la, U32.add(la, lb), a, Packed.grow(la, a, U32.add(la, lb)))) -> {Bytes.to_string(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String} & {Bytes.canonical(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == True{} : Bool}:
  (gs, gr) = gf
  (gs1, gsr) = gs
  (gs2, gs3) = gsr
  (et, zg) = gr
  +n = U32.add(la, lb)
  +lan = U32.to_nat(la)
  +lbn = U32.to_nat(lb)
  +nn = Nat.add(lan, lbn)
  +nl : MNat.lt(nn, limit) = MNat.lt_of_le_of_lt(nn, Nat.add(nn, 3n), limit, MNat.le_add_right(nn, 3n), hn)
  +en : {U32.to_nat(n) == nn : Nat} = Lemmas.u32_add_nat(la, lb, MNat.lt_of_lt_of_le(nn, limit, Lemmas.pow2(32n), nl, hu))
  +hnn : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), nn, en) : MNat.lt(Nat.add(_, 3n), limit); hn)
  +hla : MNat.lt(Nat.add(lan, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(lan, 3n), Nat.add(nn, 3n), limit, MNat.add_le_add_right(lan, nn, 3n, MNat.le_add_right(lan, lbn)), hn)
  +hlb : MNat.lt(Nat.add(lbn, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(lbn, 3n), Nat.add(nn, 3n), limit, MNat.add_le_add_right(lbn, nn, 3n, MNat.le_add_left(lbn, lan)), hn)
  +lbl : MNat.lt(lbn, limit) = MNat.lt_of_le_of_lt(lbn, Nat.add(lbn, 3n), limit, MNat.le_add_right(lbn, 3n), hlb)
  +dla = Bytes.depth(Bytes.words(la))
  +dlb = Bytes.depth(Bytes.words(lb))
  +dn = Bytes.depth(Bytes.words(n))
  +hca = Model.and_right(U32.is_le(la, 4294967292), Bytes.canonical.go(dla, Tree.reify(U32, a), la), ha)
  +hcb = Model.and_right(U32.is_le(lb, 4294967292), Bytes.canonical.go(dlb, Tree.reify(U32, b), lb), hb)
  +g = Packed.grow(la, a, n)
  +r = Packed.append(la, a, lb, b)
  +bg = Model.bytes_of(g)
  +pa = Model.take_s(lan, Model.bytes_of(a))
  +pb = Model.take_s(lbn, Model.bytes_of(b))
  +rest = Lane.drop_s(nn, bg)
  +capb = Reverse.cap_of(lb, limit, hlb, hu)
  +capa = Reverse.cap_of(la, limit, hla, hu)
  +capn : MNat.le(nn, Nat.mul(Lemmas.pow2(dn), 4n)) = (%en : MNat.le(_, Nat.mul(Lemmas.pow2(dn), 4n)); Reverse.cap_of(n, limit, hnn, hu))
  +cm = Copy.copy_model(lb, dlb, dn, b, g, 0, la, Reverse.shape_of_canon(dlb, b, lb, hcb), gs1, Reverse.depth_of(lb, limit, hlb, hu), Reverse.depth_of(n, limit, hnn, hu), capb, capn, limit, hu, lbl, nl)
  +lpb : {String.length(pb) == lbn : Nat} = Model.length_take(lbn, Model.bytes_of(b), (%Equal.sym(Nat, String.length(Model.bytes_of(b)), Nat.mul(Lemmas.pow2(dlb), 4n), Model.len_bytes(dlb, b, Reverse.shape_of_canon(dlb, b, lb, hcb))) : MNat.le(lbn, _); capb))
  +lpa : {String.length(pa) == lan : Nat} = Model.length_take(lan, Model.bytes_of(a), (%Equal.sym(Nat, String.length(Model.bytes_of(a)), Nat.mul(Lemmas.pow2(dla), 4n), Model.len_bytes(dla, a, Reverse.shape_of_canon(dla, a, la, hca))) : MNat.le(lan, _); capa))
  +q = pa ++ pb
  +e1 : {Model.bytes_of(r) == q ++ rest : String} = Equal.trans(String, Model.bytes_of(r), Model.take_s(lan, bg) ++ (pb ++ Lane.drop_s(Nat.add(lan, String.length(pb)), bg)), q ++ rest, cm,
    Equal.trans(String, Model.take_s(lan, bg) ++ (pb ++ Lane.drop_s(Nat.add(lan, String.length(pb)), bg)), pa ++ (pb ++ Lane.drop_s(Nat.add(lan, String.length(pb)), bg)), q ++ rest, Equal.cong(String, String, k => k ++ (pb ++ Lane.drop_s(Nat.add(lan, String.length(pb)), bg)), Model.take_s(lan, bg), pa, et),
      Equal.trans(String, pa ++ (pb ++ Lane.drop_s(Nat.add(lan, String.length(pb)), bg)), pa ++ (pb ++ rest), q ++ rest, Equal.cong(Nat, String, k => pa ++ (pb ++ Lane.drop_s(Nat.add(lan, k), bg)), String.length(pb), lbn, lpb),
        Equal.sym(String, q ++ rest, pa ++ (pb ++ rest), Packed.append_assoc(pa, pb, rest)))))
  +lq : {String.length(q) == nn : Nat} = Equal.trans(Nat, String.length(q), Nat.add(String.length(pa), String.length(pb)), nn, Packed.length_append(pa, pb),
    Equal.trans(Nat, Nat.add(String.length(pa), String.length(pb)), Nat.add(lan, String.length(pb)), nn, Equal.cong(Nat, Nat, k => Nat.add(k, String.length(pb)), String.length(pa), lan, lpa), Equal.cong(Nat, Nat, k => Nat.add(lan, k), String.length(pb), lbn, lpb)))
  +br = Model.bytes_of(r)
  +er : {Model.take_s(U32.to_nat(n), br) == q : String} = Equal.trans(String, Model.take_s(U32.to_nat(n), br), Model.take_s(nn, br), q, Equal.cong(Nat, String, k => Model.take_s(k, br), U32.to_nat(n), nn, en),
    Equal.trans(String, Model.take_s(nn, br), Model.take_s(nn, q ++ rest), q, Equal.cong(String, String, k => Model.take_s(nn, k), br, q ++ rest, e1),
      Equal.trans(String, Model.take_s(nn, q ++ rest), Model.take_s(String.length(q), q ++ rest), q, Equal.cong(Nat, String, k => Model.take_s(k, q ++ rest), nn, String.length(q), Equal.sym(Nat, String.length(q), nn, lq)), Model.take_append_len(q, rest))))
  +ed : {Lane.drop_s(U32.to_nat(n), br) == rest : String} = Equal.trans(String, Lane.drop_s(U32.to_nat(n), br), Lane.drop_s(nn, br), rest, Equal.cong(Nat, String, k => Lane.drop_s(k, br), U32.to_nat(n), nn, en),
    Equal.trans(String, Lane.drop_s(nn, br), Lane.drop_s(nn, q ++ rest), rest, Equal.cong(String, String, k => Lane.drop_s(nn, k), br, q ++ rest, e1),
      Equal.trans(String, Lane.drop_s(nn, q ++ rest), Lane.drop_s(String.length(q), q ++ rest), rest, Equal.cong(Nat, String, k => Lane.drop_s(k, q ++ rest), nn, String.length(q), Equal.sym(Nat, String.length(q), nn, lq)), Model.drop_append_len(q, rest))))
  +sa = Equal.sym(String, Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}), pa, Ops.str_tree(la, a, Reverse.shape_of_canon(dla, a, la, hca), limit, hla, hu))
  +sb = Equal.sym(String, Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}), pb, Ops.str_tree(lb, b, Reverse.shape_of_canon(dlb, b, lb, hcb), limit, hlb, hu))
  +sq : {q == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String} = Equal.trans(String, q, Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ pb, Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}), Equal.cong(String, String, k => k ++ pb, pa, Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}), sa), Equal.cong(String, String, k => Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ k, pb, Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}), sb))
  +es = Ops.str_tree(n, r, Packed.copy_shape(dn, lb, b, g, 0, la, gs2), limit, hnn, hu)
  +zr : Lane.Zero(rest) = Ops.zero_rw(rest, Lane.drop_s(lbn, Lane.drop_s(lan, bg)), Pad.drop_add(lan, lbn, bg), Pad.zero_drop(lbn, Lane.drop_s(lan, bg), zg))
  (Equal.trans(String, Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, r)}), Model.take_s(U32.to_nat(n), Model.bytes_of(r)), Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}), es, Equal.trans(String, Model.take_s(U32.to_nat(n), Model.bytes_of(r)), q, Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}), er, sq)),
   Reverse.canonical_tree(n, r, limit, hnn, hu, Packed.copy_shape(dn, lb, b, g, 0, la, gs3), Ops.zero_rw(Lane.drop_s(U32.to_nat(n), Model.bytes_of(r)), rest, ed, zr)))

def append_tree(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String} & {Bytes.canonical(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == True{} : Bool}:
  +n = U32.add(la, lb)
  +lan = U32.to_nat(la)
  +lbn = U32.to_nat(lb)
  +nn = Nat.add(lan, lbn)
  +nl : MNat.lt(nn, limit) = MNat.lt_of_le_of_lt(nn, Nat.add(nn, 3n), limit, MNat.le_add_right(nn, 3n), hn)
  +en : {U32.to_nat(n) == nn : Nat} = Lemmas.u32_add_nat(la, lb, MNat.lt_of_lt_of_le(nn, limit, Lemmas.pow2(32n), nl, hu))
  +hnn : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), nn, en) : MNat.lt(Nat.add(_, 3n), limit); hn)
  +hle : MNat.le(lan, U32.to_nat(n)) = (%Equal.sym(Nat, U32.to_nat(n), nn, en) : MNat.le(lan, _); MNat.le_add_right(lan, lbn))
  append_from_grow(la, a, lb, b, ha, hb, limit, hn, hu, grow_facts(Bytes.room(la, n), la, a, n, ha, limit, hnn, hu, hle, {==}))

def append_str.tree(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Laws.str(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)})) == Laws.str(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Laws.str(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}:
  %Equal.sym(Bytes.Bytes, Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)}), Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}, Packed.append_bridge(la, a, lb, b)) : {Laws.str(_) == Laws.str(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Laws.str(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}
  Ops.fst({Bytes.to_string(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}, {Bytes.canonical(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == True{} : Bool}, append_tree(la, a, lb, b, ha, hb, limit, hn, hu))

def append_canonical.tree(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)})) == True{} : Bool}:
  %Equal.sym(Bytes.Bytes, Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)}), Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}, Packed.append_bridge(la, a, lb, b)) : {Bytes.canonical(_) == True{} : Bool}
  Ops.snd({Bytes.to_string(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}, {Bytes.canonical(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == True{} : Bool}, append_tree(la, a, lb, b, ha, hb, limit, hn, hu))

def append_model.snapshot(+la: U32, -xa: Array<U32>, +lb: U32, -xb: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, xa}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, xb}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), sa: Tree.Snapshot(U32, xa), sb: Tree.Snapshot(U32, xb)) -> {Laws.str(Bytes.append(Bytes.Bytes{la, xa}, Bytes.Bytes{lb, xb})) == Laws.str(Bytes.Bytes{la, xa}) ++ Laws.str(Bytes.Bytes{lb, xb}) : String}:
  match sa sb:
    case Tuple{+ta, Tuple{+ea, ua}} Tuple{+tb, Tuple{+eb, ub}}:
      +hta : {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, ta)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, ta), xa, ea) : {Bytes.canonical(Bytes.Bytes{la, _}) == True{} : Bool}; ha)
      +htb : {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, tb)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, tb), xb, eb) : {Bytes.canonical(Bytes.Bytes{lb, _}) == True{} : Bool}; hb)
      +proof = append_str.tree(la, ta, lb, tb, hta, htb, limit, hn, hu)
      %ea : {Laws.str(Bytes.append(Bytes.Bytes{la, _}, Bytes.Bytes{lb, xb})) == Laws.str(Bytes.Bytes{la, _}) ++ Laws.str(Bytes.Bytes{lb, xb}) : String}
      %eb : {Laws.str(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, ta)}, Bytes.Bytes{lb, _})) == Laws.str(Bytes.Bytes{la, Tree.reify(U32, ta)}) ++ Laws.str(Bytes.Bytes{lb, _}) : String}
      proof

# On canonical buffers, append's bytes are the left bytes then the right bytes.
def append_model(+la: U32, xa: Array<U32>, +lb: U32, xb: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, xa}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, xb}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Laws.str(Bytes.append(Bytes.Bytes{la, xa}, Bytes.Bytes{lb, xb})) == Laws.str(Bytes.Bytes{la, xa}) ++ Laws.str(Bytes.Bytes{lb, xb}) : String}:
  append_model.snapshot(la, xa, lb, xb, ha, hb, limit, hn, hu, Tree.snapshot(U32, xa), Tree.snapshot(U32, xb))

def append_canonical.snapshot(+la: U32, -xa: Array<U32>, +lb: U32, -xb: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, xa}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, xb}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), sa: Tree.Snapshot(U32, xa), sb: Tree.Snapshot(U32, xb)) -> {Bytes.canonical(Bytes.append(Bytes.Bytes{la, xa}, Bytes.Bytes{lb, xb})) == True{} : Bool}:
  match sa sb:
    case Tuple{+ta, Tuple{+ea, ua}} Tuple{+tb, Tuple{+eb, ub}}:
      +hta : {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, ta)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, ta), xa, ea) : {Bytes.canonical(Bytes.Bytes{la, _}) == True{} : Bool}; ha)
      +htb : {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, tb)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, tb), xb, eb) : {Bytes.canonical(Bytes.Bytes{lb, _}) == True{} : Bool}; hb)
      +proof = append_canonical.tree(la, ta, lb, tb, hta, htb, limit, hn, hu)
      %ea : {Bytes.canonical(Bytes.append(Bytes.Bytes{la, _}, Bytes.Bytes{lb, xb})) == True{} : Bool}
      %eb : {Bytes.canonical(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, ta)}, Bytes.Bytes{lb, _})) == True{} : Bool}
      proof

# append of canonical buffers is canonical.
def append_canonical(+la: U32, xa: Array<U32>, +lb: U32, xb: Array<U32>, +ha: {Bytes.canonical(Bytes.Bytes{la, xa}) == True{} : Bool}, +hb: {Bytes.canonical(Bytes.Bytes{lb, xb}) == True{} : Bool}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.append(Bytes.Bytes{la, xa}, Bytes.Bytes{lb, xb})) == True{} : Bool}:
  append_canonical.snapshot(la, xa, lb, xb, ha, hb, limit, hn, hu, Tree.snapshot(U32, xa), Tree.snapshot(U32, xb))

# A list of buffers as (len, tree) pairs, so the proof can read it more than once.
def rl(ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>) -> List<&1, Bytes.Bytes>:
  match ys:
    case Nil{}:
      Nil{}
    case Con{Tuple{l, t}, r}:
      Con{Bytes.Bytes{l, Tree.reify(U32, t)}, rl(r)}

def ListSnap(-xs: List<&1, Bytes.Bytes>) -> Type:
  &ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>> -> {rl(ys) == xs : List<&1, Bytes.Bytes>} & Unit

def list_snap.con(+l: U32, -buf: Array<U32>, -t: List<&1, Bytes.Bytes>, sb: Tree.Snapshot(U32, buf), st: ListSnap(t)) -> ListSnap(Con{Bytes.Bytes{l, buf}, t}):
  match sb st:
    case Tuple{+tb, Tuple{+eb, ub}} Tuple{+ys, Tuple{+ey, uy}}:
      (Con{(l, tb), ys}, (
        %Equal.sym(Array<U32>, Tree.reify(U32, tb), buf, eb) : {Con{Bytes.Bytes{l, _}, rl(ys)} == Con{Bytes.Bytes{l, buf}, t} : List<&1, Bytes.Bytes>}
        %Equal.sym(List<&1, Bytes.Bytes>, rl(ys), t, ey) : {Con{Bytes.Bytes{l, buf}, _} == Con{Bytes.Bytes{l, buf}, t} : List<&1, Bytes.Bytes>}
        {==}), Unit{})

def list_snap(xs: List<&1, Bytes.Bytes>) -> ListSnap(xs):
  match xs:
    case Nil{}:
      (Nil{}, {==}, Unit{})
    case Con{x, t}:
      Bytes.Bytes{+l, buf} = x
      list_snap.con(l, buf, t, Tree.snapshot(U32, buf), list_snap(t))

def tsum(ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +n: U32) -> U32:
  match ys:
    case Nil{}:
      n
    case Con{Tuple{+l, t}, r}:
      tsum(r, U32.add(n, l))

def concat_total(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +n: U32) -> {Bytes.concat.total(rl(ys), n) == (rl(ys), tsum(ys, n)) : List<&1, Bytes.Bytes> & U32}:
  match ys:
    case Nil{}:
      {==}
    case Con{Tuple{+l, +t}, +r}:
      %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(rl(r), U32.add(n, l)), (rl(r), tsum(r, U32.add(n, l))), concat_total(r, U32.add(n, l))) : {Bytes.concat.total.con(Bytes.Bytes{l, Tree.reify(U32, t)}, _) == (rl(ys), tsum(ys, n)) : List<&1, Bytes.Bytes> & U32}
      {==}

def tsum_nat(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +n: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +h: MNat.lt(Nat.add(U32.to_nat(n), Laws.total(rl(ys))), limit)) -> {U32.to_nat(tsum(ys, n)) == Nat.add(U32.to_nat(n), Laws.total(rl(ys))) : Nat}:
  match ys:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), MNat.add_zero(U32.to_nat(n)))
    case Con{Tuple{+l, +t}, +r}:
      +nn = U32.to_nat(n)
      +ln = U32.to_nat(l)
      +rt = Laws.total(rl(r))
      +ea : {Nat.add(nn, Nat.add(ln, rt)) == Nat.add(Nat.add(nn, ln), rt) : Nat} = MNat.add_assoc_sym(nn, ln, rt)
      +h1 : MNat.lt(Nat.add(nn, ln), Lemmas.pow2(32n)) = MNat.lt_of_lt_of_le(Nat.add(nn, ln), limit, Lemmas.pow2(32n), MNat.lt_of_le_of_lt(Nat.add(nn, ln), Nat.add(nn, Nat.add(ln, rt)), limit, (%Equal.sym(Nat, Nat.add(nn, Nat.add(ln, rt)), Nat.add(Nat.add(nn, ln), rt), ea) : MNat.le(Nat.add(nn, ln), _); MNat.le_add_right(Nat.add(nn, ln), rt)), h), hu)
      +es = Lemmas.u32_add_nat(n, l, h1)
      +hr : MNat.lt(Nat.add(U32.to_nat(U32.add(n, l)), rt), limit) = (%Equal.sym(Nat, U32.to_nat(U32.add(n, l)), Nat.add(nn, ln), es) : MNat.lt(Nat.add(_, rt), limit); %ea : MNat.lt(_, limit); h)
      +ih = tsum_nat(r, U32.add(n, l), limit, hu, hr)
      Equal.trans(Nat, U32.to_nat(tsum(r, U32.add(n, l))), Nat.add(U32.to_nat(U32.add(n, l)), rt), Nat.add(nn, Nat.add(ln, rt)), ih,
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.add(n, l)), rt), Nat.add(Nat.add(nn, ln), rt), Nat.add(nn, Nat.add(ln, rt)), Equal.cong(Nat, Nat, k => Nat.add(k, rt), U32.to_nat(U32.add(n, l)), Nat.add(nn, ln), es), Equal.sym(Nat, Nat.add(nn, Nat.add(ln, rt)), Nat.add(Nat.add(nn, ln), rt), ea)))

# What concat.go leaves behind after writing ys from prefix p on.
def GoOut(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +ot: Tree.Tree<U32>, +at: U32, +d: Nat, +p: String) -> Type:
  &t2: Tree.Tree<U32> -> {Bytes.concat.go(rl(ys), Tree.reify(U32, ot), at) == Tree.reify(U32, t2) : Array<U32>} & (Model.Shape3(d, t2) & ({Model.take_s(Nat.add(String.length(p), Laws.total(rl(ys))), Model.bytes_of(t2)) == p ++ Laws.cat(rl(ys)) : String} & Lane.Zero(Lane.drop_s(Nat.add(String.length(p), Laws.total(rl(ys))), Model.bytes_of(t2)))))

def go_close(+l: U32, +tb: Tree.Tree<U32>, +r: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +ot: Tree.Tree<U32>, +at: U32, +d: Nat, +p: String, +px: String, +elx: {String.length(px) == U32.to_nat(l) : Nat}, +ex: {px == Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) : String}, ih: GoOut(r, Packed.copy(l, tb, ot, 0, at), U32.add(at, l), d, p ++ px)) -> GoOut(Con{(l, tb), r}, ot, at, d, p):
  match ih:
    case Tuple{+t2, Tuple{+e1, Tuple{s2, Tuple{+e2, z2}}}}:
      +ln = U32.to_nat(l)
      +rt = Laws.total(rl(r))
      +rc = Laws.cat(rl(r))
      +pl = String.length(p)
      +ei : {Nat.add(String.length(p ++ px), rt) == Nat.add(pl, Nat.add(ln, rt)) : Nat} = Equal.trans(Nat, Nat.add(String.length(p ++ px), rt), Nat.add(Nat.add(pl, ln), rt), Nat.add(pl, Nat.add(ln, rt)),
        Equal.cong(Nat, Nat, k => Nat.add(k, rt), String.length(p ++ px), Nat.add(pl, ln), Equal.trans(Nat, String.length(p ++ px), Nat.add(pl, String.length(px)), Nat.add(pl, ln), Packed.length_append(p, px), Equal.cong(Nat, Nat, k => Nat.add(pl, k), String.length(px), ln, elx))),
        MNat.add_assoc(pl, ln, rt))
      +ec : {(p ++ px) ++ rc == p ++ (Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) ++ rc) : String} = Equal.trans(String, (p ++ px) ++ rc, p ++ (px ++ rc), p ++ (Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) ++ rc), Packed.append_assoc(p, px, rc), Equal.cong(String, String, k => p ++ (k ++ rc), px, Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}), ex))
      (t2,
        ((%Equal.sym(Array<U32> & Array<U32>, Bytes.copy(l, Tree.reify(U32, tb), Tree.reify(U32, ot), 0, at), (Tree.reify(U32, tb), Tree.reify(U32, Packed.copy(l, tb, ot, 0, at))), Packed.copy_bridge(l, tb, ot, 0, at)) : {Bytes.concat.go(rl(r), Bytes.dst(_), U32.add(at, l)) == Tree.reify(U32, t2) : Array<U32>}
          e1),
         (s2,
          (Equal.trans(String, Model.take_s(Nat.add(pl, Nat.add(ln, rt)), Model.bytes_of(t2)), Model.take_s(Nat.add(String.length(p ++ px), rt), Model.bytes_of(t2)), p ++ (Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) ++ rc),
             Equal.cong(Nat, String, k => Model.take_s(k, Model.bytes_of(t2)), Nat.add(pl, Nat.add(ln, rt)), Nat.add(String.length(p ++ px), rt), Equal.sym(Nat, Nat.add(String.length(p ++ px), rt), Nat.add(pl, Nat.add(ln, rt)), ei)),
             Equal.trans(String, Model.take_s(Nat.add(String.length(p ++ px), rt), Model.bytes_of(t2)), (p ++ px) ++ rc, p ++ (Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) ++ rc), e2, ec)),
           (%ei : Lane.Zero(Lane.drop_s(_, Model.bytes_of(t2))); z2)))))

def concat_go(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +ot: Tree.Tree<U32>, +at: U32, +d: Nat, +p: String, hall: Laws.all_canonical(rl(ys)), hs: Model.Shape3(d, ot), +et: {Model.take_s(String.length(p), Model.bytes_of(ot)) == p : String}, z: Lane.Zero(Lane.drop_s(String.length(p), Model.bytes_of(ot))), +eat: {U32.to_nat(at) == String.length(p) : Nat}, +hd: MNat.lt(d, 31n), +cap: MNat.le(Nat.add(String.length(p), Laws.total(rl(ys))), Nat.mul(Lemmas.pow2(d), 4n)), +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(String.length(p), Laws.total(rl(ys))), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> GoOut(ys, ot, at, d, p):
  match ys:
    case Nil{}:
      +pl = String.length(p)
      +bo = Model.bytes_of(ot)
      (ot, ({==}, (hs, (Equal.trans(String, Model.take_s(Nat.add(pl, 0n), bo), Model.take_s(pl, bo), p ++ SNil{}, Equal.cong(Nat, String, k => Model.take_s(k, bo), Nat.add(pl, 0n), pl, MNat.add_zero(pl)), Equal.trans(String, Model.take_s(pl, bo), p, p ++ SNil{}, et, Equal.sym(String, p ++ SNil{}, p, Packed.append_nil(p)))),
        (%MNat.add_zero_sym(pl) : Lane.Zero(Lane.drop_s(_, bo)); z)))))
    case Con{Tuple{+l, +tb}, +r}:
      (hx, hr) = hall
      (h1, hsr) = hs
      (h2, h3) = hsr
      +ln = U32.to_nat(l)
      +atn = U32.to_nat(at)
      +rt = Laws.total(rl(r))
      +pl = String.length(p)
      +bo = Model.bytes_of(ot)
      +dl = Bytes.depth(Bytes.words(l))
      +hcl = Model.and_right(U32.is_le(l, 4294967292), Bytes.canonical.go(dl, Tree.reify(U32, tb), l), hx)
      +whole = Nat.add(pl, Nat.add(ln, rt))
      +hlw : MNat.le(ln, whole) = MNat.le_trans(ln, Nat.add(ln, rt), whole, MNat.le_add_right(ln, rt), MNat.le_add_left(Nat.add(ln, rt), pl))
      +hl : MNat.lt(Nat.add(ln, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(ln, 3n), Nat.add(whole, 3n), limit, MNat.add_le_add_right(ln, whole, 3n, hlw), hn)
      +lnl : MNat.lt(ln, limit) = MNat.lt_of_le_of_lt(ln, Nat.add(ln, 3n), limit, MNat.le_add_right(ln, 3n), hl)
      +hpl : MNat.le(Nat.add(pl, ln), whole) = MNat.add_le_add_left(ln, Nat.add(ln, rt), pl, MNat.le_add_right(ln, rt))
      +pll : MNat.lt(Nat.add(pl, ln), limit) = MNat.lt_of_le_of_lt(Nat.add(pl, ln), Nat.add(whole, 3n), limit, MNat.le_trans(Nat.add(pl, ln), whole, Nat.add(whole, 3n), hpl, MNat.le_add_right(whole, 3n)), hn)
      +capl = Reverse.cap_of(l, limit, hl, hu)
      +cd : MNat.le(Nat.add(atn, ln), Nat.mul(Lemmas.pow2(d), 4n)) = (%Equal.sym(Nat, atn, pl, eat) : MNat.le(Nat.add(_, ln), Nat.mul(Lemmas.pow2(d), 4n)); MNat.le_trans(Nat.add(pl, ln), whole, Nat.mul(Lemmas.pow2(d), 4n), hpl, cap))
      +ud : MNat.lt(Nat.add(atn, ln), limit) = (%Equal.sym(Nat, atn, pl, eat) : MNat.lt(Nat.add(_, ln), limit); pll)
      +rr = Packed.copy(l, tb, ot, 0, at)
      +cm = Copy.copy_model(l, dl, d, tb, ot, 0, at, Reverse.shape_of_canon(dl, tb, l, hcl), h1, Reverse.depth_of(l, limit, hl, hu), hd, capl, cd, limit, hu, lnl, ud)
      +px = Model.take_s(ln, Model.bytes_of(tb))
      +lpx : {String.length(px) == ln : Nat} = Model.length_take(ln, Model.bytes_of(tb), (%Equal.sym(Nat, String.length(Model.bytes_of(tb)), Nat.mul(Lemmas.pow2(dl), 4n), Model.len_bytes(dl, tb, Reverse.shape_of_canon(dl, tb, l, hcl))) : MNat.le(ln, _); capl))
      +ex : {px == Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}) : String} = Equal.sym(String, Bytes.to_string(Bytes.Bytes{l, Tree.reify(U32, tb)}), px, Ops.str_tree(l, tb, Reverse.shape_of_canon(dl, tb, l, hcl), limit, hl, hu))
      +rest = Lane.drop_s(Nat.add(pl, ln), bo)
      +q = p ++ px
      +er : {Model.bytes_of(rr) == q ++ rest : String} = Equal.trans(String, Model.bytes_of(rr), Model.take_s(atn, bo) ++ (px ++ Lane.drop_s(Nat.add(atn, String.length(px)), bo)), q ++ rest, cm,
        Equal.trans(String, Model.take_s(atn, bo) ++ (px ++ Lane.drop_s(Nat.add(atn, String.length(px)), bo)), Model.take_s(pl, bo) ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), q ++ rest, Equal.cong(Nat, String, k => Model.take_s(k, bo) ++ (px ++ Lane.drop_s(Nat.add(k, String.length(px)), bo)), atn, pl, eat),
          Equal.trans(String, Model.take_s(pl, bo) ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), p ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), q ++ rest, Equal.cong(String, String, k => k ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), Model.take_s(pl, bo), p, et),
            Equal.trans(String, p ++ (px ++ Lane.drop_s(Nat.add(pl, String.length(px)), bo)), p ++ (px ++ rest), q ++ rest, Equal.cong(Nat, String, k => p ++ (px ++ Lane.drop_s(Nat.add(pl, k), bo)), String.length(px), ln, lpx),
              Equal.sym(String, q ++ rest, p ++ (px ++ rest), Packed.append_assoc(p, px, rest))))))
      +lq : {String.length(q) == Nat.add(pl, ln) : Nat} = Equal.trans(Nat, String.length(q), Nat.add(pl, String.length(px)), Nat.add(pl, ln), Packed.length_append(p, px), Equal.cong(Nat, Nat, k => Nat.add(pl, k), String.length(px), ln, lpx))
      +et2 : {Model.take_s(String.length(q), Model.bytes_of(rr)) == q : String} = Equal.trans(String, Model.take_s(String.length(q), Model.bytes_of(rr)), Model.take_s(String.length(q), q ++ rest), q, Equal.cong(String, String, k => Model.take_s(String.length(q), k), Model.bytes_of(rr), q ++ rest, er), Model.take_append_len(q, rest))
      +zrest : Lane.Zero(rest) = Ops.zero_rw(rest, Lane.drop_s(ln, Lane.drop_s(pl, bo)), Pad.drop_add(pl, ln, bo), Pad.zero_drop(ln, Lane.drop_s(pl, bo), z))
      z2 : Lane.Zero(Lane.drop_s(String.length(q), Model.bytes_of(rr))) = Ops.zero_rw(Lane.drop_s(String.length(q), Model.bytes_of(rr)), rest, Equal.trans(String, Lane.drop_s(String.length(q), Model.bytes_of(rr)), Lane.drop_s(String.length(q), q ++ rest), rest, Equal.cong(String, String, k => Lane.drop_s(String.length(q), k), Model.bytes_of(rr), q ++ rest, er), Model.drop_append_len(q, rest)), zrest)
      +eat2 : {U32.to_nat(U32.add(at, l)) == String.length(q) : Nat} = Equal.trans(Nat, U32.to_nat(U32.add(at, l)), Nat.add(atn, ln), String.length(q), Lemmas.u32_add_nat(at, l, MNat.lt_of_lt_of_le(Nat.add(atn, ln), limit, Lemmas.pow2(32n), ud, hu)),
        Equal.trans(Nat, Nat.add(atn, ln), Nat.add(pl, ln), String.length(q), Equal.cong(Nat, Nat, k => Nat.add(k, ln), atn, pl, eat), Equal.sym(Nat, String.length(q), Nat.add(pl, ln), lq)))
      +ew : {Nat.add(String.length(q), rt) == whole : Nat} = Equal.trans(Nat, Nat.add(String.length(q), rt), Nat.add(Nat.add(pl, ln), rt), whole, Equal.cong(Nat, Nat, k => Nat.add(k, rt), String.length(q), Nat.add(pl, ln), lq), MNat.add_assoc(pl, ln, rt))
      +cap2 : MNat.le(Nat.add(String.length(q), rt), Nat.mul(Lemmas.pow2(d), 4n)) = (%Equal.sym(Nat, Nat.add(String.length(q), rt), whole, ew) : MNat.le(_, Nat.mul(Lemmas.pow2(d), 4n)); cap)
      +hn2 : MNat.lt(Nat.add(Nat.add(String.length(q), rt), 3n), limit) = (%Equal.sym(Nat, Nat.add(String.length(q), rt), whole, ew) : MNat.lt(Nat.add(_, 3n), limit); hn)
      ih = concat_go(r, rr, U32.add(at, l), d, q, hr, Model.triple(d, rr, Packed.copy_shape(d, l, tb, ot, 0, at, h2)), et2, z2, eat2, hd, cap2, limit, hn2, hu)
      go_close(l, tb, r, ot, at, d, p, px, lpx, ex, ih)

def concat_close(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +n: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +en: {U32.to_nat(n) == Laws.total(rl(ys)) : Nat}, +hnn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), go: GoOut(ys, Packed.fresh(Bytes.depth(Bytes.words(n))), 0, Bytes.depth(Bytes.words(n)), SNil{})) -> {Bytes.to_string(Bytes.concat.of((rl(ys), n))) == Laws.cat(rl(ys)) : String} & {Bytes.canonical(Bytes.concat.of((rl(ys), n))) == True{} : Bool}:
  match go:
    case Tuple{+t2, Tuple{+e1, Tuple{Tuple{s2a, Tuple{s2b, s2c}}, Tuple{+e2, z2}}}}:
      +d = Bytes.depth(Bytes.words(n))
      +tn = Laws.total(rl(ys))
      ((%Packed.fresh_bridge(d) : {Bytes.to_string(Bytes.Bytes{n, Bytes.concat.go(rl(ys), _, 0)}) == Laws.cat(rl(ys)) : String}
        %Equal.sym(Array<U32>, Bytes.concat.go(rl(ys), Tree.reify(U32, Packed.fresh(d)), 0), Tree.reify(U32, t2), e1) : {Bytes.to_string(Bytes.Bytes{n, _}) == Laws.cat(rl(ys)) : String}
        Equal.trans(String, Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t2)}), Model.take_s(U32.to_nat(n), Model.bytes_of(t2)), Laws.cat(rl(ys)), Ops.str_tree(n, t2, s2a, limit, hnn, hu),
          Equal.trans(String, Model.take_s(U32.to_nat(n), Model.bytes_of(t2)), Model.take_s(tn, Model.bytes_of(t2)), Laws.cat(rl(ys)), Equal.cong(Nat, String, k => Model.take_s(k, Model.bytes_of(t2)), U32.to_nat(n), tn, en), e2))),
       (%Packed.fresh_bridge(d) : {Bytes.canonical(Bytes.Bytes{n, Bytes.concat.go(rl(ys), _, 0)}) == True{} : Bool}
        %Equal.sym(Array<U32>, Bytes.concat.go(rl(ys), Tree.reify(U32, Packed.fresh(d)), 0), Tree.reify(U32, t2), e1) : {Bytes.canonical(Bytes.Bytes{n, _}) == True{} : Bool}
        Reverse.canonical_tree(n, t2, limit, hnn, hu, s2b, (%Equal.sym(Nat, U32.to_nat(n), tn, en) : Lane.Zero(Lane.drop_s(_, Model.bytes_of(t2))); z2))))

def concat_tree(+ys: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +limit: Nat, hall: Laws.all_canonical(rl(ys)), +hn: MNat.lt(Nat.add(Laws.total(rl(ys)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.to_string(Bytes.concat(rl(ys))) == Laws.cat(rl(ys)) : String} & {Bytes.canonical(Bytes.concat(rl(ys))) == True{} : Bool}:
  +tn = Laws.total(rl(ys))
  +n = tsum(ys, 0)
  +tl : MNat.lt(tn, limit) = MNat.lt_of_le_of_lt(tn, Nat.add(tn, 3n), limit, MNat.le_add_right(tn, 3n), hn)
  +en = tsum_nat(ys, 0, limit, hu, tl)
  +hnn : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), tn, en) : MNat.lt(Nat.add(_, 3n), limit); hn)
  +d = Bytes.depth(Bytes.words(n))
  +cap : MNat.le(Nat.add(0n, tn), Nat.mul(Lemmas.pow2(d), 4n)) = (%en : MNat.le(_, Nat.mul(Lemmas.pow2(d), 4n)); Reverse.cap_of(n, limit, hnn, hu))
  go = concat_go(ys, Packed.fresh(d), 0, d, SNil{}, hall, Model.triple(d, Packed.fresh(d), Packed.fresh_shape(d)), {==}, Pad.zero_fresh(d), {==}, Reverse.depth_of(n, limit, hnn, hu), cap, limit, hn, hu)
  %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(rl(ys), 0), (rl(ys), n), concat_total(ys, 0)) : {Bytes.to_string(Bytes.concat.of(_)) == Laws.cat(rl(ys)) : String} & {Bytes.canonical(Bytes.concat.of(_)) == True{} : Bool}
  concat_close(ys, n, limit, hu, en, hnn, go)

def concat_model.snap(-xs: List<&1, Bytes.Bytes>, valid: Laws.all_canonical(xs), +limit: Nat, +hn: MNat.lt(Nat.add(Laws.total(xs), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: ListSnap(xs)) -> {Laws.str(Bytes.concat(xs)) == Laws.cat(xs) : String}:
  match snap:
    case Tuple{+ys, Tuple{+ey, u}}:
      hall : Laws.all_canonical(rl(ys)) = (%Equal.sym(List<&1, Bytes.Bytes>, rl(ys), xs, ey) : Laws.all_canonical(_); valid)
      +hb : MNat.lt(Nat.add(Laws.total(rl(ys)), 3n), limit) = (%Equal.sym(List<&1, Bytes.Bytes>, rl(ys), xs, ey) : MNat.lt(Nat.add(Laws.total(_), 3n), limit); hn)
      +pr = Ops.fst({Bytes.to_string(Bytes.concat(rl(ys))) == Laws.cat(rl(ys)) : String}, {Bytes.canonical(Bytes.concat(rl(ys))) == True{} : Bool}, concat_tree(ys, limit, hall, hb, hu))
      %ey : {Laws.str(Bytes.concat(_)) == Laws.cat(_) : String}
      pr

# concat's bytes are the pieces' bytes in order.
def concat_model(xs: List<&1, Bytes.Bytes>, valid: Laws.all_canonical(xs), +limit: Nat, +hn: MNat.lt(Nat.add(Laws.total(xs), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Laws.str(Bytes.concat(xs)) == Laws.cat(xs) : String}:
  concat_model.snap(xs, valid, limit, hn, hu, list_snap(xs))

def concat_canonical.snap(-xs: List<&1, Bytes.Bytes>, valid: Laws.all_canonical(xs), +limit: Nat, +hn: MNat.lt(Nat.add(Laws.total(xs), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: ListSnap(xs)) -> {Bytes.canonical(Bytes.concat(xs)) == True{} : Bool}:
  match snap:
    case Tuple{+ys, Tuple{+ey, u}}:
      hall : Laws.all_canonical(rl(ys)) = (%Equal.sym(List<&1, Bytes.Bytes>, rl(ys), xs, ey) : Laws.all_canonical(_); valid)
      +hb : MNat.lt(Nat.add(Laws.total(rl(ys)), 3n), limit) = (%Equal.sym(List<&1, Bytes.Bytes>, rl(ys), xs, ey) : MNat.lt(Nat.add(Laws.total(_), 3n), limit); hn)
      +pr = Ops.snd({Bytes.to_string(Bytes.concat(rl(ys))) == Laws.cat(rl(ys)) : String}, {Bytes.canonical(Bytes.concat(rl(ys))) == True{} : Bool}, concat_tree(ys, limit, hall, hb, hu))
      %ey : {Bytes.canonical(Bytes.concat(_)) == True{} : Bool}
      pr

# concat of canonical buffers is canonical.
def concat_canonical(xs: List<&1, Bytes.Bytes>, valid: Laws.all_canonical(xs), +limit: Nat, +hn: MNat.lt(Nat.add(Laws.total(xs), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Bytes.canonical(Bytes.concat(xs)) == True{} : Bool}:
  concat_canonical.snap(xs, valid, limit, hn, hu, list_snap(xs))
