import Base
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as H
import ../bytes/slice-proof.bend as S
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/u32.bend as U

def bound.count(+len: U32, +start: U32, +n: U32) -> N.le(U32.to_nat(S.slice_count(start, n, len)), U32.to_nat(len)):
  +s = S.slice_start(start, len)
  +ln = U32.to_nat(len)
  +sn = U32.to_nat(s)
  +mn = U32.to_nat(S.slice_count(start, n, len))
  +hs = S.min_le(start, len)
  +hm : N.le(mn, Nat.sub(ln, sn)) = (%L.u32_sub_nat(len, s, hs) : N.le(mn, _); S.min_le(n, U32.sub(len, s)))
  +sum : N.le(Nat.add(sn, mn), ln) = (%N.add_sub_of_le(sn, ln, hs) : N.le(Nat.add(sn, mn), _); N.add_le_add_left(mn, Nat.sub(ln, sn), sn, hm))
  N.le_trans(mn, Nat.add(sn, mn), ln, N.le_add_left(mn, sn), sum)

def bound.part(+len: U32, +start: U32, +n: U32, +limit: Nat, bound: N.lt(Nat.add(U32.to_nat(len), 3n), limit)) ->
  N.lt(Nat.add(U32.to_nat(S.slice_count(start, n, len)), 3n), limit):
  +mn = U32.to_nat(S.slice_count(start, n, len))
  +ln = U32.to_nat(len)
  N.lt_of_le_of_lt(Nat.add(mn, 3n), Nat.add(ln, 3n), limit, N.add_le_add_right(mn, ln, 3n, bound.count(len, start, n)), bound)

def exact(+len: U32, +t: T.Tree<U32>, +start: U32, +n: U32,
  +canon: {Local.canonical(Local.Bytes{len, T.reify(U32, t)}) == True{} : Bool}, +limit: Nat,
  +bound: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: N.le(limit, L.pow2(32n))) ->
  {Bytes.snd(Bytes.slice(Bytes.Bytes{len, T.reify(U32, t)}, start, n)) ==
    Bytes.from_string(String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, T.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n))) : Bytes.Bytes}:
  +m = S.slice_count(start, n, len)
  +out = S.slice_tree(start, n, len, t)
  +txt = String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, T.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n))
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, T.reify(U32, t)}, start, n), (Bytes.Bytes{len, T.reify(U32, t)}, Bytes.Bytes{m, T.reify(U32, out)}), H.slice_bridge(len, t, start, n)) :
    {Bytes.snd(_) == Bytes.from_string(txt) : Bytes.Bytes}
  %H.slice.string(len, t, start, n, canon, limit, bound, fits) : {Bytes.Bytes{m, T.reify(U32, out)} == Bytes.from_string(_) : Bytes.Bytes}
  Equal.sym(Bytes.Bytes, Bytes.from_string(Bytes.to_string(Bytes.Bytes{m, T.reify(U32, out)})), Bytes.Bytes{m, T.reify(U32, out)},
    H.repack(m, out, S.slice_canonical.tree(len, t, start, n, canon, limit, bound, fits), limit, bound.part(len, start, n, limit, bound), fits))

def min.left(+a: U32, +b: U32, h: N.le(U32.to_nat(a), U32.to_nat(b))) -> {U32.min(a, b) == a : U32}:
  L.u32_to_nat_inj(U32.min(a, b), a,
    Equal.trans(Nat, U32.to_nat(U32.min(a, b)), Nat.min(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(a),
      U.u32_min_to_nat(a, b), N.min_eq_left(U32.to_nat(a), U32.to_nat(b), h)))

def unclamped(+len: U32, +t: T.Tree<U32>, +start: U32, +n: U32,
  hs: N.le(U32.to_nat(start), U32.to_nat(len)), hn: N.le(U32.to_nat(n), U32.to_nat(U32.sub(len, start)))) ->
  {Bytes.slice(Bytes.Bytes{len, T.reify(U32, t)}, start, n) == Bytes.slice.at(len, T.reify(U32, t), start, n) : Bytes.Bytes & Bytes.Bytes}:
  %Equal.sym(U32, U32.min(start, len), start, min.left(start, len, hs)) :
    {Bytes.slice.at(len, T.reify(U32, t), _, U32.min(n, U32.sub(len, _))) ==
      Bytes.slice.at(len, T.reify(U32, t), start, n) : Bytes.Bytes & Bytes.Bytes}
  %Equal.sym(U32, U32.min(n, U32.sub(len, start)), n, min.left(n, U32.sub(len, start), hn)) :
    {Bytes.slice.at(len, T.reify(U32, t), start, _) == Bytes.slice.at(len, T.reify(U32, t), start, n) : Bytes.Bytes & Bytes.Bytes}
  {==}

def exact.pair(+len: U32, +t: T.Tree<U32>, +start: U32, +n: U32,
  canon: {Local.canonical(Local.Bytes{len, T.reify(U32, t)}) == True{} : Bool}, +limit: Nat,
  bound: N.lt(Nat.add(U32.to_nat(len), 3n), limit), fits: N.le(limit, L.pow2(32n))) ->
  {Bytes.slice(Bytes.Bytes{len, T.reify(U32, t)}, start, n) ==
    (Bytes.Bytes{len, T.reify(U32, t)}, Bytes.from_string(String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, T.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n)))) : Bytes.Bytes & Bytes.Bytes}:
  +m = S.slice_count(start, n, len)
  +out = S.slice_tree(start, n, len, t)
  +txt = String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, T.reify(U32, t)}), U32.to_nat(start)), U32.to_nat(n))
  +e = H.slice_bridge(len, t, start, n)
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, T.reify(U32, t)}, start, n), (Bytes.Bytes{len, T.reify(U32, t)}, Bytes.Bytes{m, T.reify(U32, out)}), e) :
    {_ == (Bytes.Bytes{len, T.reify(U32, t)}, Bytes.from_string(txt)) : Bytes.Bytes & Bytes.Bytes}
  %e : {(Bytes.Bytes{len, T.reify(U32, t)}, Bytes.snd(_)) == (Bytes.Bytes{len, T.reify(U32, t)}, Bytes.from_string(txt)) : Bytes.Bytes & Bytes.Bytes}
  Equal.cong(Bytes.Bytes, Bytes.Bytes & Bytes.Bytes, b => (Bytes.Bytes{len, T.reify(U32, t)}, b),
    Bytes.snd(Bytes.slice(Bytes.Bytes{len, T.reify(U32, t)}, start, n)), Bytes.from_string(txt), exact(len, t, start, n, canon, limit, bound, fits))
