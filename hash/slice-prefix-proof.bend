import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as P
import ../bytes/canonical-model.bend as C
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/slice-proof.bend as S
import ../lemmas/array.bend as A

def copy(+n: U32, +t: A.Tree<U32>) -> A.Tree<U32>:
  P.copy(n, t, P.alloc(n), 0, 0)

def copy_at(+n: U32, +t: A.Tree<U32>, +lim: Nat, +bound: N.le(lim, L.pow2(32n)), +hn: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    room: N.le(U32.to_nat(n), Nat.mul(L.pow2(Local.depth(Local.words(n))), 4n)) & N.le(Local.depth(Local.words(n)), 30n),
    +i: U32, +hi: N.lt(U32.to_nat(i), U32.to_nat(n))) -> {P.peek(t, i) == P.peek(copy(n, t), i) : U32}:
  (cap, dep) = room
  +m = U32.to_nat(n)
  +d = Local.depth(Local.words(n))
  +small = N.lt_of_le_of_lt(m, Nat.add(m, 3n), lim, N.le_add_right(m, 3n), hn)
  +end : N.lt(Nat.add(m, 0n), 1n+m) = (%Equal.sym(Nat, Nat.add(m, 0n), m, N.add_zero(m)) : N.lt(_, 1n+m); N.lt_succ_self(m))
  +e = P.copy.aligned_at(d, n, t, P.fresh(d), 0, i, 1n+m, P.fresh_shape(d), N.lt_of_le_of_lt(d, 30n, 32n, dep, {==}),
    N.succ_le_succ(m, Nat.mul(L.pow2(d), 4n), cap), N.succ_le_of_lt(m, L.pow2(32n), N.lt_of_lt_of_le(m, lim, L.pow2(32n), small, bound)), {==}, hi, end)
  +j = U32.add(0, i)
  +p = copy(n, t)
  +ej = P.zero_add(i, lim, N.lt_of_lt_of_le(U32.to_nat(i), m, lim, hi, N.le_of_lt(m, lim, small)), bound)
  Equal.trans(U32, P.peek(t, i), P.peek(p, j), P.peek(p, i),
    Equal.sym(U32, P.peek(p, j), P.peek(t, i), e),
    Equal.cong(U32, U32, v => P.peek(p, v), j, i, ej))

def copy_bytes(+n: U32, +t: A.Tree<U32>, +lim: Nat, +bound: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    +i: U32, hi: N.lt(U32.to_nat(i), U32.to_nat(n))) -> {P.peek(t, i) == P.peek(copy(n, t), i) : U32}:
  copy_at(n, t, lim, bound, fit, P.alloc_capacity(n, lim, fit, bound), i, hi)

def min_left_at(c: Bool, +n: U32, +len: U32, +e: {U32.is_lt(n, len) == c : Bool}, le: N.le(U32.to_nat(n), U32.to_nat(len))) -> {U32.min(n, len) == n : U32}:
  match c:
    case True{}: C.min_true(n, len, e)
    case False{}:
      Equal.trans(U32, U32.min(n, len), len, n, C.min_false(n, len, e),
        L.u32_to_nat_inj(len, n, N.le_antisymm(U32.to_nat(len), U32.to_nat(n),
          N.le_of_not_lt(U32.to_nat(n), U32.to_nat(len),
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), U32.to_nat(len)), U32.is_lt(n, len), False{},
              Equal.sym(Bool, U32.is_lt(n, len), Nat.is_lt(U32.to_nat(n), U32.to_nat(len)), L.u32_is_lt_nat(n, len)), e)), le)))

def sub_zero(+n: U32) -> {U32.sub(n, 0) == n : U32}:
  L.u32_to_nat_inj(U32.sub(n, 0), n, Equal.trans(Nat, U32.to_nat(U32.sub(n, 0)), Nat.sub(U32.to_nat(n), 0n), U32.to_nat(n),
    L.u32_sub_nat(n, 0, N.zero_le(U32.to_nat(n))), N.sub_zero(U32.to_nat(n))))

def start(+n: U32) -> {S.slice_start(0, n) == 0 : U32}:
  min_left_at(U32.is_lt(0, n), 0, n, {==}, N.zero_le(U32.to_nat(n)))

def slice(+len: U32, +n: U32, +t: A.Tree<U32>, le: N.le(U32.to_nat(n), U32.to_nat(len))) ->
    {Bytes.snd(Bytes.slice(Bytes.Bytes{len, A.reify(U32, t)}, 0, n)) == Bytes.Bytes{n, A.reify(U32, copy(n, t))} : Bytes.Bytes}:
  +m = S.slice_count(0, n, len)
  +s = S.slice_start(0, len)
  -r = A.reify(U32, t)
  -out : Bytes.Bytes = Bytes.Bytes{n, A.reify(U32, copy(n, t))}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, r}, 0, n),
      (Bytes.Bytes{len, r}, Bytes.Bytes{m, A.reify(U32, S.slice_tree(0, n, len, t))}), Hub.slice_bridge(len, t, 0, n)) : {Bytes.snd(_) == out : Bytes.Bytes}
  %Equal.sym(U32, s, 0, start(len)) :
    {Bytes.Bytes{U32.min(n, U32.sub(len, _)), A.reify(U32, P.copy(U32.min(n, U32.sub(len, _)), t, P.alloc(U32.min(n, U32.sub(len, _))), _, 0))} == out : Bytes.Bytes}
  %Equal.sym(U32, U32.sub(len, 0), len, sub_zero(len)) :
    {Bytes.Bytes{U32.min(n, _), A.reify(U32, copy(U32.min(n, _), t))} == out : Bytes.Bytes}
  %Equal.sym(U32, U32.min(n, len), n, min_left_at(U32.is_lt(n, len), n, len, {==}, le)) :
    {Bytes.Bytes{_, A.reify(U32, copy(_, t))} == out : Bytes.Bytes}
  {==}
