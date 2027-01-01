import Base
import ./fold-proof.bend as W
import ./slice-prefix-proof.bend as S
import ../lemmas/array.bend as A
import ../bytes/append-proof.bend as P
import ../bytes/lane-proof.bend as Lane
import ../bytes/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def offset(+i: U32, +k: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(i), 4n), U32.to_nat(k))

def at(+t: A.Tree<U32>, +i: U32, +k: U32) -> U32:
  Bytes.b8(U32.shrn(W.word(t, i), Bytes.shift(k)))
def base(+i: U32) -> U32:
  U32.from_nat(Nat.mul(U32.to_nat(i), 4n))

def address(+i: U32, +k: U32) -> U32:
  U32.add(base(i), k)

def add_at(+i: U32, +k: U32, +lim: Nat, hu: N.le(lim, L.pow2(32n)), h: N.lt(Nat.add(U32.to_nat(i), U32.to_nat(k)), lim)) ->
    {U32.to_nat(U32.add(i, k)) == Nat.add(U32.to_nat(i), U32.to_nat(k)) : Nat}:
  L.u32_add_nat(i, k, N.lt_of_lt_of_le(Nat.add(U32.to_nat(i), U32.to_nat(k)), lim, L.pow2(32n), h, hu))

def base_nat(+i: U32, +lim: Nat, hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.mul(U32.to_nat(i), 4n), lim)) ->
    {U32.to_nat(base(i)) == Nat.mul(U32.to_nat(i), 4n) : Nat}:
  +x = Nat.mul(U32.to_nat(i), 4n)
  L.u32_to_from_nat(x, N.lt_of_lt_of_le(x, lim, L.pow2(32n), fit, hu))

def peek_at(+t: A.Tree<U32>, +i: U32, +k: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(offset(i, k), lim),
    zero: {U32.to_nat(U32.shrn(k, 2n)) == 0n : Nat}) -> {P.peek(t, address(i, k)) == at(t, i, k) : U32}:
  +d = base(i)
  +m = Nat.mul(U32.to_nat(i), 4n)
  +base = base_nat(i, lim, hu, N.lt_of_le_of_lt(m, offset(i, k), lim, N.le_add_right(m, U32.to_nat(k)), fit))
  +al = P.block_aligned(d, i, base)
  +h : N.lt(Nat.add(U32.to_nat(d), U32.to_nat(k)), lim) = (%Equal.sym(Nat, U32.to_nat(d), m, base) : N.lt(Nat.add(_, U32.to_nat(k)), lim); fit)
  +ew = P.aligned_add_word_nat(d, k, lim, al, h, hu)
  +e = L.u32_to_nat_inj(U32.shrn(address(i, k), 2n), i,
    (%Equal.sym(Nat, U32.to_nat(U32.shrn(address(i, k), 2n)), Nat.add(U32.to_nat(U32.shrn(d, 2n)), U32.to_nat(U32.shrn(k, 2n))), ew) : {_ == U32.to_nat(i) : Nat}
     %Equal.sym(Nat, U32.to_nat(U32.shrn(d, 2n)), U32.to_nat(i), P.block_word_nat(d, i, base)) : {Nat.add(_, U32.to_nat(U32.shrn(k, 2n))) == U32.to_nat(i) : Nat}
     %Equal.sym(Nat, U32.to_nat(U32.shrn(k, 2n)), 0n, zero) : {Nat.add(U32.to_nat(i), _) == U32.to_nat(i) : Nat}
     N.add_zero(U32.to_nat(i))))
  %Equal.sym(U32, U32.shrn(address(i, k), 2n), i, e) : {Bytes.b8(U32.shrn(W.word(t, _), Bytes.shift(address(i, k)))) == at(t, i, k) : U32}
  Equal.cong(Nat, U32, sh => Bytes.b8(U32.shrn(W.word(t, i), sh)), Bytes.shift(address(i, k)), Bytes.shift(k), P.aligned_add_shift(d, k, lim, al, h, hu))

def byte_nat(+i: U32, +k: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(offset(i, k), lim)) ->
    {U32.to_nat(address(i, k)) == offset(i, k) : Nat}:
  +d = base(i)
  +u = U32.to_nat(k)
  +q = Nat.mul(U32.to_nat(i), 4n)
  +base = base_nat(i, lim, hu, N.lt_of_le_of_lt(q, offset(i, k), lim, N.le_add_right(q, u), fit))
  +h : N.lt(Nat.add(U32.to_nat(d), u), lim) = (%Equal.sym(Nat, U32.to_nat(d), q, base) : N.lt(Nat.add(_, u), lim); fit)
  Equal.trans(Nat, U32.to_nat(address(i, k)), Nat.add(U32.to_nat(d), u), offset(i, k), add_at(d, k, lim, hu, h),
    Equal.cong(Nat, Nat, v => Nat.add(v, u), U32.to_nat(d), q, base))

def byte(+a: A.Tree<U32>, +i: U32, +k: U32, +n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    +bound: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +fit: N.lt(offset(i, k), U32.to_nat(n)),
    +zero: {U32.to_nat(U32.shrn(k, 2n)) == 0n : Nat}) -> {at(a, i, k) == at(S.copy(n, a), i, k) : U32}:
  +b = S.copy(n, a)
  +addr = address(i, k)
  +hn = N.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), lim, N.le_add_right(U32.to_nat(n), 3n), bound)
  +ok = N.lt_of_lt_of_le(offset(i, k), U32.to_nat(n), lim, fit, N.le_of_lt(U32.to_nat(n), lim, hn))
  +hi : N.lt(U32.to_nat(addr), U32.to_nat(n)) =
    (%Equal.sym(Nat, U32.to_nat(addr), offset(i, k), byte_nat(i, k, lim, hu, ok)) : N.lt(_, U32.to_nat(n)); fit)
  %peek_at(a, i, k, lim, hu, ok, zero) : {_ == at(b, i, k) : U32}
  %peek_at(b, i, k, lim, hu, ok, zero) : {P.peek(a, addr) == _ : U32}
  S.copy_bytes(n, a, lim, hu, bound, addr, hi)

def lanes4(+a: U32, +b: U32,
    e0: {Bytes.b8(a) == Bytes.b8(b) : U32}, e1: {Bytes.b8(U32.shrn(a, 8n)) == Bytes.b8(U32.shrn(b, 8n)) : U32},
    e2: {Bytes.b8(U32.shrn(a, 16n)) == Bytes.b8(U32.shrn(b, 16n)) : U32}, e3: {Bytes.b8(U32.shrn(a, 24n)) == Bytes.b8(U32.shrn(b, 24n)) : U32}) -> {a == b : U32}:
  Lane.ext(4n, a, b, Lane.full(a), Lane.full(b),
    (%e0 : {SCon{Chr{Bytes.b8(a)}, Lane.lanes(3n, U32.shrn(a, 8n))} == SCon{Chr{_}, Lane.lanes(3n, U32.shrn(b, 8n))} : String}
     %e1 : {SCon{Chr{Bytes.b8(a)}, SCon{Chr{Bytes.b8(U32.shrn(a, 8n))}, Lane.lanes(2n, U32.shrn(a, 16n))}} == SCon{Chr{Bytes.b8(a)}, SCon{Chr{_}, Lane.lanes(2n, U32.shrn(b, 16n))}} : String}
     %e2 : {SCon{Chr{Bytes.b8(a)}, SCon{Chr{Bytes.b8(U32.shrn(a, 8n))}, SCon{Chr{Bytes.b8(U32.shrn(a, 16n))}, Lane.lanes(1n, U32.shrn(a, 24n))}}} == SCon{Chr{Bytes.b8(a)}, SCon{Chr{Bytes.b8(U32.shrn(a, 8n))}, SCon{Chr{_}, Lane.lanes(1n, U32.shrn(b, 24n))}}} : String}
     %e3 : {SCon{Chr{Bytes.b8(a)}, SCon{Chr{Bytes.b8(U32.shrn(a, 8n))}, SCon{Chr{Bytes.b8(U32.shrn(a, 16n))}, SCon{Chr{Bytes.b8(U32.shrn(a, 24n))}, SNil{}}}}} == SCon{Chr{Bytes.b8(a)}, SCon{Chr{Bytes.b8(U32.shrn(a, 8n))}, SCon{Chr{Bytes.b8(U32.shrn(a, 16n))}, SCon{Chr{_}, SNil{}}}}} : String}
     {==}))

def earlier(+i: U32, +j: U32, +k: U32, +n: U32, le: N.le(U32.to_nat(j), U32.to_nat(k)), fit: N.lt(offset(i, k), U32.to_nat(n))) ->
    N.lt(offset(i, j), U32.to_nat(n)):
  N.lt_of_le_of_lt(offset(i, j), offset(i, k), U32.to_nat(n), N.add_le_add_left(U32.to_nat(j), U32.to_nat(k), Nat.mul(U32.to_nat(i), 4n), le), fit)

def word(+a: A.Tree<U32>, +i: U32, +n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    +bound: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +fit: N.lt(offset(i, 3), U32.to_nat(n))) ->
    {W.word(a, i) == W.word(S.copy(n, a), i) : U32}:
  +b = S.copy(n, a)
  lanes4(W.word(a, i), W.word(b, i),
    byte(a, i, 0, n, lim, hu, bound, earlier(i, 0, 3, n, {==}, fit), {==}),
    byte(a, i, 1, n, lim, hu, bound, earlier(i, 1, 3, n, {==}, fit), {==}),
    byte(a, i, 2, n, lim, hu, bound, earlier(i, 2, 3, n, {==}, fit), {==}),
    byte(a, i, 3, n, lim, hu, bound, fit, {==}))
