# Proofs of the journal's length-delimited payload slicing.
import Base
import ../bytes/bytes.bend as Bytes
import ../bytes/lane-proof.bend as Lane
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/PROOF.bend as BytesProof
import ../bytes/hub-proof.bend as Hub
import bend-kit-bytes@0.3.3.3/bytes.bend as H
import ../bytes/canonical-model.bend as Model
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Taking exactly the payload length past the header yields the payload octets.
def payload.text(+head: String, +payload: String, +start: Nat, +count: Nat,
    eh: {String.length(head) == start : Nat}, ep: {String.length(payload) == count : Nat}) ->
    {String.take(String.drop(head ++ payload, start), count) == payload : String}:
  %eh : {String.take(String.drop(head ++ payload, _), count) == payload : String}
  %Equal.sym(String, String.drop(head ++ payload, String.length(head)), Lane.drop_s(String.length(head), head ++ payload),
    Slice.drop_bridge(head ++ payload, String.length(head))) : {String.take(_, count) == payload : String}
  %Equal.sym(String, Lane.drop_s(String.length(head), head ++ payload), payload, Model.drop_append_len(head, payload)) :
    {String.take(_, count) == payload : String}
  %ep : {String.take(payload, _) == payload : String}
  %Equal.sym(String, String.take(payload, String.length(payload)), Model.take_s(String.length(payload), payload),
    Slice.take_bridge(payload, String.length(payload))) : {_ == payload : String}
  Model.take_past(String.length(payload), payload, MNat.le_refl(String.length(payload)))

def byte.length(+n: U32, +t: Tree.Tree<U32>, +h: {Bytes.canonical(Bytes.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool},
    +limit: Nat, +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, L.pow2(32n))) ->
    {String.length(Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)})) == U32.to_nat(n) : Nat}:
  +d = Bytes.depth(Bytes.words(n))
  +k = U32.to_nat(n)
  +s = Model.bytes_of(t)
  +leaf = Model.and_right(U32.is_le(n, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), n), h)
  +cap = Reverse.cap_of(n, limit, hn, hu)
  +nk = MNat.lt_of_lt_of_le(k, limit, L.pow2(32n), MNat.lt_of_le_of_lt(k, Nat.add(k, 3n), limit, MNat.le_add_right(k, 3n), hn), hu)
  %Equal.sym(String, Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)}), Packed.to_string(n, t), Packed.to_bridge(n, t)) :
    {String.length(_) == k : Nat}
  %Equal.sym(String, Packed.to_string(n, t), Model.take_s(k, s), Reverse.to_string_take(d, t, n,
    Reverse.shape_of_canon(d, t, n, leaf), Reverse.depth_of(n, limit, hn, hu), cap, nk)) :
    {String.length(_) == k : Nat}
  Model.length_take(k, s,
    (%Equal.sym(Nat, String.length(s), Nat.mul(L.pow2(d), 4n), Model.len_bytes(d, t, Reverse.shape_of_canon(d, t, n, leaf))) : MNat.le(k, _); cap))

def min.left.flag(lt: Bool, +a: U32, +b: U32, e: {U32.is_lt(a, b) == lt : Bool}, h: MNat.le(U32.to_nat(a), U32.to_nat(b))) ->
    {Bool.pick(U32, lt, a, b) == a : U32}:
  match lt:
    case True{}:
      {==}
    case False{}:
      L.u32_to_nat_inj(b, a, MNat.le_antisymm(U32.to_nat(b), U32.to_nat(a),
        MNat.le_of_not_lt(U32.to_nat(a), U32.to_nat(b), (%L.u32_is_lt_nat(a, b) : {_ == False{} : Bool}; e)), h))

def min.left(+a: U32, +b: U32, h: MNat.le(U32.to_nat(a), U32.to_nat(b))) -> {U32.min(a, b) == a : U32}:
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), Lane.min_pick(a, b)) : {_ == a : U32}
  min.left.flag(U32.is_lt(a, b), a, b, {==}, h)

def tail.length(+la: U32, +lb: U32, +n: U32, +en: {U32.to_nat(n) == Nat.add(U32.to_nat(la), U32.to_nat(lb)) : Nat}) ->
    {U32.sub(n, la) == lb : U32}:
  +na = U32.to_nat(la)
  +nb = U32.to_nat(lb)
  +h : MNat.le(na, U32.to_nat(n)) = (
    %Equal.sym(Nat, U32.to_nat(n), Nat.add(na, nb), en) : MNat.le(na, _)
    MNat.le_add_right(na, nb))
  L.u32_to_nat_inj(U32.sub(n, la), lb, Equal.trans(Nat, U32.to_nat(U32.sub(n, la)), Nat.sub(U32.to_nat(n), na), nb,
    L.u32_sub_nat(n, la, h),
    (%Equal.sym(Nat, U32.to_nat(n), Nat.add(na, nb), en) : {Nat.sub(_, na) == nb : Nat}; MNat.add_sub_cancel_left(na, nb))))

def slice.count.exact(+la: U32, +lb: U32, +n: U32, +en: {U32.to_nat(n) == Nat.add(U32.to_nat(la), U32.to_nat(lb)) : Nat}) ->
    {Slice.slice_count(la, lb, n) == lb : U32}:
  +h : MNat.le(U32.to_nat(la), U32.to_nat(n)) = (
    %Equal.sym(Nat, U32.to_nat(n), Nat.add(U32.to_nat(la), U32.to_nat(lb)), en) : MNat.le(U32.to_nat(la), _)
    MNat.le_add_right(U32.to_nat(la), U32.to_nat(lb)))
  %Equal.sym(U32, U32.min(la, n), la, min.left(la, n, h)) : {U32.min(lb, U32.sub(n, _)) == lb : U32}
  %Equal.sym(U32, U32.sub(n, la), lb, tail.length(la, lb, n, en)) : {U32.min(lb, _) == lb : U32}
  min.left(lb, lb, MNat.le_refl(U32.to_nat(lb)))

def payload.slice.got(+la: U32, +lb: U32, +n: U32, +z: Tree.Tree<U32>, +b: Tree.Tree<U32>,
    +limit: Nat, +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool},
    +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hp: MNat.lt(Nat.add(U32.to_nat(lb), 3n), limit), +hu: MNat.le(limit, L.pow2(32n)),
    +en: {U32.to_nat(n) == Nat.add(U32.to_nat(la), U32.to_nat(lb)) : Nat},
    +hz: {Bytes.canonical(Bytes.Bytes{n, Tree.reify(U32, z)}) == True{} : Bool},
    +txt: {String.take(String.drop(Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, z)}), U32.to_nat(la)), U32.to_nat(lb)) ==
      Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String}) ->
    {Bytes.snd(Bytes.slice(Bytes.Bytes{n, Tree.reify(U32, z)}, la, U32.sub(n, la))) == Bytes.Bytes{lb, Tree.reify(U32, b)} : Bytes.Bytes}:
  +count = Slice.slice_count(la, lb, n)
  +t = Slice.slice_tree(la, lb, n, z)
  +e = slice.count.exact(la, lb, n, en)
  +hc : MNat.lt(Nat.add(U32.to_nat(count), 3n), limit) = (
    %Equal.sym(U32, count, lb, e) : MNat.lt(Nat.add(U32.to_nat(_), 3n), limit)
    hp)
  +etxt = Equal.trans(String, Bytes.to_string(Bytes.Bytes{count, Tree.reify(U32, t)}),
    String.take(String.drop(Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, z)}), U32.to_nat(la)), U32.to_nat(lb)),
    Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}), Slice.slice_str.tree(n, z, la, lb, hz, limit, hn, hu), txt)
  %Equal.sym(U32, U32.sub(n, la), lb, tail.length(la, lb, n, en)) :
    {Bytes.snd(Bytes.slice(Bytes.Bytes{n, Tree.reify(U32, z)}, la, _)) == Bytes.Bytes{lb, Tree.reify(U32, b)} : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{n, Tree.reify(U32, z)}, la, lb),
    (Bytes.Bytes{n, Tree.reify(U32, z)}, Bytes.Bytes{count, Tree.reify(U32, t)}), Slice.slice_bridge(n, z, la, lb)) :
    {Bytes.snd(_) == Bytes.Bytes{lb, Tree.reify(U32, b)} : Bytes.Bytes}
  Reverse.bytes_ext(count, Tree.reify(U32, t), lb, Tree.reify(U32, b),
    Slice.slice_canonical.tree(n, z, la, lb, hz, limit, hn, hu), hb, limit, hc, hp, hu, etxt)

def payload.slice.finish(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>,
    +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool},
    +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool},
    +limit: Nat, +hs: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, L.pow2(32n)),
    facts: {Bytes.to_string(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))})
      == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String} &
      {Bytes.canonical(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == True{} : Bool}) ->
    {Bytes.snd(Bytes.slice(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)}), la,
      U32.sub(U32.add(la, lb), la))) == Bytes.Bytes{lb, Tree.reify(U32, b)} : Bytes.Bytes}:
  (etxt, hz) = facts
  +na = U32.to_nat(la)
  +nb = U32.to_nat(lb)
  +sum = Nat.add(na, nb)
  +n = U32.add(la, lb)
  +z = Packed.append(la, a, lb, b)
  +sa = Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)})
  +sb = Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)})
  +nfit = MNat.lt_of_lt_of_le(sum, limit, L.pow2(32n), MNat.lt_of_le_of_lt(sum, Nat.add(sum, 3n), limit, MNat.le_add_right(sum, 3n), hs), hu)
  +en = L.u32_add_nat(la, lb, nfit)
  +hn : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), sum, en) : MNat.lt(Nat.add(_, 3n), limit); hs)
  +ha3 = MNat.lt_of_le_of_lt(Nat.add(na, 3n), Nat.add(sum, 3n), limit, MNat.add_le_add_right(na, sum, 3n, MNat.le_add_right(na, nb)), hs)
  +hb3 = MNat.lt_of_le_of_lt(Nat.add(nb, 3n), Nat.add(sum, 3n), limit, MNat.add_le_add_right(nb, sum, 3n, Packed.le_add_left(nb, na)), hs)
  +eq : {String.take(String.drop(Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, z)}), na), nb) == sb : String} = (
    %Equal.sym(String, Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, z)}), sa ++ sb, etxt) : {String.take(String.drop(_, na), nb) == sb : String}
    payload.text(sa, sb, na, nb, byte.length(la, a, ha, limit, ha3, hu), byte.length(lb, b, hb, limit, hb3, hu)))
  %Equal.sym(Bytes.Bytes, Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)}),
    Bytes.Bytes{n, Tree.reify(U32, z)}, Packed.append_bridge(la, a, lb, b)) :
    {Bytes.snd(Bytes.slice(_, la, U32.sub(n, la))) == Bytes.Bytes{lb, Tree.reify(U32, b)} : Bytes.Bytes}
  payload.slice.got(la, lb, n, z, b, limit, hb, hn, hb3, hu, en, hz, eq)

def payload.slice(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>,
    +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool},
    +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool},
    +limit: Nat, +hs: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, L.pow2(32n))) ->
    {Bytes.snd(Bytes.slice(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)}), la,
      U32.sub(U32.add(la, lb), la))) == Bytes.Bytes{lb, Tree.reify(U32, b)} : Bytes.Bytes}:
  payload.slice.finish(la, a, lb, b, ha, hb, limit, hs, hu, Buffer.append_tree(la, a, lb, b, ha, hb, limit, hs, hu))

def payload.slice.hub(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>,
    +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool},
    +hb: {Bytes.canonical(Bytes.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool},
    +limit: Nat, +hs: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, L.pow2(32n))) ->
    {H.snd(H.slice(H.append(H.Bytes{la, Tree.reify(U32, a)}, H.Bytes{lb, Tree.reify(U32, b)}), la,
      U32.sub(U32.add(la, lb), la))) == H.Bytes{lb, Tree.reify(U32, b)} : H.Bytes}:
  +n = U32.add(la, lb)
  +m = U32.sub(n, la)
  +z = Packed.append(la, a, lb, b)
  %Equal.sym(H.Bytes, H.append(H.Bytes{la, Tree.reify(U32, a)}, H.Bytes{lb, Tree.reify(U32, b)}),
    H.Bytes{n, Tree.reify(U32, z)}, Hub.append_bridge(la, a, lb, b)) :
    {H.snd(H.slice(_, la, m)) == H.Bytes{lb, Tree.reify(U32, b)} : H.Bytes}
  %Equal.sym(H.Bytes, H.snd(H.slice(H.Bytes{n, Tree.reify(U32, z)}, la, m)),
    Hub.to_hub(Bytes.snd(Bytes.slice(Bytes.Bytes{n, Tree.reify(U32, z)}, la, m))), Hub.slice.same(n, z, la, m)) :
    {_ == H.Bytes{lb, Tree.reify(U32, b)} : H.Bytes}
  %Packed.append_bridge(la, a, lb, b) :
    {Hub.to_hub(Bytes.snd(Bytes.slice(_, la, m))) == H.Bytes{lb, Tree.reify(U32, b)} : H.Bytes}
  Equal.cong(Bytes.Bytes, H.Bytes, Hub.to_hub,
    Bytes.snd(Bytes.slice(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)}), la, m)),
    Bytes.Bytes{lb, Tree.reify(U32, b)}, payload.slice(la, a, lb, b, ha, hb, limit, hs, hu))

def peek.take(+got: U32, +n: Nat, +i: Nat, +text: String, +raw: String,
    hi: MNat.lt(i, n), ht: {text == Model.take_s(n, raw) : String}, hp: {got == Model.byte_at(raw, i) : U32}) ->
    {got == Model.byte_at(text, i) : U32}:
  %Equal.sym(String, text, Model.take_s(n, raw), ht) : {got == Model.byte_at(_, i) : U32}
  %Equal.sym(U32, Model.byte_at(Model.take_s(n, raw), i), Model.byte_at(raw, i), Model.byte_at_take(n, raw, i, hi)) : {got == _ : U32}
  hp

def peek.text(+n: U32, +t: Tree.Tree<U32>, +i: U32, +limit: Nat,
    +hc: {Bytes.canonical(Bytes.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool},
    +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hu: MNat.le(limit, L.pow2(32n)),
    +hi: MNat.lt(U32.to_nat(i), U32.to_nat(n))) ->
    {Packed.peek(t, i) == Model.byte_at(Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)}), U32.to_nat(i)) : U32}:
  +d = Bytes.depth(Bytes.words(n))
  +k = U32.to_nat(i)
  +raw = Model.bytes_of(t)
  +s = Model.take_s(U32.to_nat(n), raw)
  +txt = Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)})
  +leaf = Model.and_right(U32.is_le(n, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), n), hc)
  +cap = Reverse.cap_of(n, limit, hn, hu)
  +obs = Model.peek_bytes(d, t, i, Nat.is_lt(k, Model.half_bytes(d)), {==}, Model.triple(d, t, Reverse.shape_of_canon(d, t, n, leaf)),
    Reverse.depth_of(n, limit, hn, hu), MNat.lt_of_lt_of_le(k, U32.to_nat(n), Nat.mul(L.pow2(d), 4n), hi, cap))
  +ht : {txt == s : String} = Equal.trans(String, txt, Packed.to_string(n, t), s, Packed.to_bridge(n, t),
    Reverse.to_string_take(d, t, n, Reverse.shape_of_canon(d, t, n, leaf), Reverse.depth_of(n, limit, hn, hu), cap, L.u32_to_nat_lt(n)))
  peek.take(Packed.peek(t, i), U32.to_nat(n), k, txt, raw, hi, ht, obs)

def append.length(+la: U32, +lb: U32, +limit: Nat,
    hs: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), hu: MNat.le(limit, L.pow2(32n))) ->
    {U32.to_nat(U32.add(la, lb)) == Nat.add(U32.to_nat(la), U32.to_nat(lb)) : Nat}:
  +nn = Nat.add(U32.to_nat(la), U32.to_nat(lb))
  +nl = MNat.lt_of_le_of_lt(nn, Nat.add(nn, 3n), limit, MNat.le_add_right(nn, 3n), hs)
  L.u32_add_nat(la, lb, MNat.lt_of_lt_of_le(nn, limit, L.pow2(32n), nl, hu))

def AppendFacts(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>) -> Type:
  {Bytes.to_string(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))})
    == Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)}) ++ Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)}) : String} &
    {Bytes.canonical(Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))}) == True{} : Bool}

def peek.append.left(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +i: U32,
    +ha: {Bytes.canonical(Bytes.Bytes{la, Tree.reify(U32, a)}) == True{} : Bool},
    +limit: Nat, +hs: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, L.pow2(32n)),
    +hi: MNat.lt(U32.to_nat(i), U32.to_nat(la)),
    facts: AppendFacts(la, a, lb, b)) ->
    {Packed.peek(Packed.append(la, a, lb, b), i) == Packed.peek(a, i) : U32}:
  (et, hc) = facts
  +n = U32.add(la, lb)
  +z = Packed.append(la, a, lb, b)
  +na = U32.to_nat(la)
  +nn = Nat.add(na, U32.to_nat(lb))
  +nl = MNat.lt_of_le_of_lt(nn, Nat.add(nn, 3n), limit, MNat.le_add_right(nn, 3n), hs)
  +en = L.u32_add_nat(la, lb, MNat.lt_of_lt_of_le(nn, limit, L.pow2(32n), nl, hu))
  +hz : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), nn, en) : MNat.lt(Nat.add(_, 3n), limit); hs)
  +hla = MNat.le_add_right(na, U32.to_nat(lb))
  +hza : MNat.lt(U32.to_nat(i), U32.to_nat(n)) =
    (%Equal.sym(Nat, U32.to_nat(n), nn, en) : MNat.lt(U32.to_nat(i), _); MNat.lt_of_lt_of_le(U32.to_nat(i), na, nn, hi, hla))
  +hla3 = MNat.lt_of_le_of_lt(Nat.add(na, 3n), Nat.add(nn, 3n), limit, MNat.add_le_add_right(na, nn, 3n, hla), hs)
  +sa = Bytes.to_string(Bytes.Bytes{la, Tree.reify(U32, a)})
  +sb = Bytes.to_string(Bytes.Bytes{lb, Tree.reify(U32, b)})
  +sz = Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, z)})
  +j = U32.to_nat(i)
  %Equal.sym(U32, Packed.peek(z, i), Model.byte_at(sz, j), peek.text(n, z, i, limit, hc, hz, hu, hza)) : {_ == Packed.peek(a, i) : U32}
  %Equal.sym(String, sz, sa ++ sb, et) : {Model.byte_at(_, j) == Packed.peek(a, i) : U32}
  %Equal.sym(U32, Packed.peek(a, i), Model.byte_at(sa, j), peek.text(la, a, i, limit, ha, hla3, hu, hi)) : {Model.byte_at(sa ++ sb, j) == _ : U32}
  Model.byte_at_left(sa, sb, j, (%Equal.sym(Nat, String.length(sa), na, byte.length(la, a, ha, limit, hla3, hu)) : MNat.lt(j, _); hi))

def slice.count.fits(+start: U32, +count: U32, +n: U32,
    +h: MNat.le(Nat.add(U32.to_nat(start), U32.to_nat(count)), U32.to_nat(n))) ->
    {Slice.slice_count(start, count, n) == count : U32}:
  +a = U32.to_nat(start)
  +c = U32.to_nat(count)
  +k = U32.to_nat(n)
  +ha = MNat.le_trans(a, Nat.add(a, c), k, MNat.le_add_right(a, c), h)
  +hc : MNat.le(c, U32.to_nat(U32.sub(n, start))) =
    (%Equal.sym(Nat, U32.to_nat(U32.sub(n, start)), Nat.sub(k, a), L.u32_sub_nat(n, start, ha)) : MNat.le(c, _)
     %MNat.add_sub_cancel_left(a, c) : MNat.le(_, Nat.sub(k, a))
     MNat.sub_le_sub_right(Nat.add(a, c), k, h, a))
  %Equal.sym(U32, U32.min(start, n), start, min.left(start, n, ha)) : {U32.min(count, U32.sub(n, _)) == count : U32}
  min.left(count, U32.sub(n, start), hc)

def slice.window(+n: U32, +t: Tree.Tree<U32>, +start: U32, +count: U32, +p: Tree.Tree<U32>, +limit: Nat,
    +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hp: MNat.lt(Nat.add(U32.to_nat(count), 3n), limit),
    +hu: MNat.le(limit, L.pow2(32n)),
    +ht: {Bytes.canonical(Bytes.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool},
    hc: {Bytes.canonical(Bytes.Bytes{count, Tree.reify(U32, p)}) == True{} : Bool},
    fit: MNat.le(Nat.add(U32.to_nat(start), U32.to_nat(count)), U32.to_nat(n)),
    text: {String.take(String.drop(Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(count)) ==
      Bytes.to_string(Bytes.Bytes{count, Tree.reify(U32, p)}) : String}) ->
    {H.slice(H.Bytes{n, Tree.reify(U32, t)}, start, count) ==
      (H.Bytes{n, Tree.reify(U32, t)}, H.Bytes{count, Tree.reify(U32, p)}) : H.Bytes & H.Bytes}:
  +m = Slice.slice_count(start, count, n)
  +u = Slice.slice_tree(start, count, n, t)
  +e = slice.count.fits(start, count, n, fit)
  +bound : MNat.lt(Nat.add(U32.to_nat(m), 3n), limit) =
    (%Equal.sym(U32, m, count, e) : MNat.lt(Nat.add(U32.to_nat(_), 3n), limit); hp)
  +same = Reverse.bytes_ext(m, Tree.reify(U32, u), count, Tree.reify(U32, p),
    Slice.slice_canonical.tree(n, t, start, count, ht, limit, hn, hu), hc, limit, bound, hp, hu,
    Equal.trans(String, Bytes.to_string(Bytes.Bytes{m, Tree.reify(U32, u)}),
      String.take(String.drop(Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(count)),
      Bytes.to_string(Bytes.Bytes{count, Tree.reify(U32, p)}), Slice.slice_str.tree(n, t, start, count, ht, limit, hn, hu), text))
  %Equal.sym(H.Bytes & H.Bytes, H.slice(H.Bytes{n, Tree.reify(U32, t)}, start, count),
    (H.Bytes{n, Tree.reify(U32, t)}, H.Bytes{m, Tree.reify(U32, u)}), Hub.slice_bridge(n, t, start, count)) :
    {_ == (H.Bytes{n, Tree.reify(U32, t)}, H.Bytes{count, Tree.reify(U32, p)}) : H.Bytes & H.Bytes}
  Equal.cong(Bytes.Bytes, H.Bytes & H.Bytes, x => (H.Bytes{n, Tree.reify(U32, t)}, Hub.to_hub(x)),
    Bytes.Bytes{m, Tree.reify(U32, u)}, Bytes.Bytes{count, Tree.reify(U32, p)}, same)
