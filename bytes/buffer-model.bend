import Base
import ./bytes.bend as Bytes
import ./lane-proof.bend as Lane
import ./append-proof.bend as Packed
import ./canonical-model.bend as Model
import ./from-pad-proof.bend as Pad
import ./ops-proof.bend as Ops
import ./reverse-proof.bend as Reverse
import ./copy-model.bend as Copy
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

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

