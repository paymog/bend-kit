import Base
import ../bits/field-proof.bend as F
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def shifts(k: Nat, +start: Nat, +v: U32) -> {U32.shrn(U32.shrn(v, start), k) == U32.shrn(v, Nat.add(k, start)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, U32.shr, U32.shrn(U32.shrn(v, start), p), U32.shrn(v, Nat.add(p, start)), shifts(p, start, v))

def mul.one(k: Nat) -> {Nat.mul(k, 1n) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.mul(p, 1n), p, mul.one(p))

def mul.zero(k: Nat) -> {Nat.mul(k, 0n) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      mul.zero(p)

def ShiftWindow(+v: U32, +x: U32, +b: Nat, +span: Nat) -> Data:
  +Sigma<{U32.shrn(v, b) == x : U32}, _ =>
  +Sigma<{U32.is_ne(x, 0) == True{} : Bool}, _ => {U32.shrn(x, span) == 0 : U32}>>

def Floor(+v: U32, +i: Nat) -> Data:
  +Sigma<{U32.is_ne(U32.shrn(v, i), 0) == True{} : Bool}, _ => {U32.shrn(v, 1n+i) == 0 : U32}>

def not.false(b: Bool, no: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.sym(Bool, True{}, False{}, no)

def zero.test(+x: U32, no: {U32.is_ne(x, 0) == False{} : Bool}) -> {x == 0 : U32}:
  Word.eq.word(x, 0, not.false(U32.is_eq(x, 0), no))

def double(+x: Nat) -> {Nat.add(x, x) == Nat.double(x) : Nat}:
  N.double_eq_add_sym(x)

def move(+v: U32, +b: Nat, +s: Nat, +x: U32, was: {U32.shrn(v, b) == x : U32}) ->
    {U32.shrn(v, Nat.add(b, s)) == U32.shrn(x, s) : U32}:
  %N.add_comm(s, b) : {U32.shrn(v, _) == U32.shrn(x, s) : U32}
  %shifts(s, b, v) : {_ == U32.shrn(x, s) : U32}
  Equal.cong(U32, U32, a => U32.shrn(a, s), U32.shrn(v, b), x, was)

def split(flag: Bool, +p: Nat, +v: U32, +x: U32, +b: Nat, +s: Nat, +span: Nat,
    half: {s == L.pow2(p) : Nat}, spanEq: {span == Nat.double(s) : Nat}, win: ShiftWindow(v, x, b, span),
    ch: {U32.is_ne(U32.shrn(x, s), 0) == flag : Bool},
    below: @+q:U32 -> @+at:Nat -> ShiftWindow(v, q, at, L.pow2(p)) -> Floor(v, U32.log2.go(p, q, at))) ->
    Floor(v, U32.log2.go(p, U32.shrn(x, Nat.mul(s, U32.to_nat(Bool.to_u32(flag)))), Nat.add(b, Nat.mul(s, U32.to_nat(Bool.to_u32(flag)))))):
  match flag:
    case False{}:
      (was, (nz, _)) = win
      %Equal.sym(Nat, Nat.mul(s, 0n), 0n, mul.zero(s)) : Floor(v, U32.log2.go(p, U32.shrn(x, _), Nat.add(b, _)))
      %Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b)) : Floor(v, U32.log2.go(p, x, _))
      below(x, b, (was, (nz, (%half : {U32.shrn(x, _) == 0 : U32}; zero.test(U32.shrn(x, s), ch)))))
    case True{}:
      (was, (_, bound)) = win
      %Equal.sym(Nat, Nat.mul(s, 1n), s, mul.one(s)) : Floor(v, U32.log2.go(p, U32.shrn(x, _), Nat.add(b, _)))
      +next = U32.shrn(x, s)
      next_bound : {U32.shrn(next, L.pow2(p)) == 0 : U32} = (
        %half : {U32.shrn(next, _) == 0 : U32}
        %Equal.sym(U32, U32.shrn(next, s), U32.shrn(x, Nat.add(s, s)), shifts(s, s, x)) : {_ == 0 : U32}
        %Equal.sym(Nat, Nat.add(s, s), Nat.double(s), double(s)) : {U32.shrn(x, _) == 0 : U32}
        %spanEq : {U32.shrn(x, _) == 0 : U32}
        bound)
      below(next, Nat.add(b, s), (move(v, b, s, x, was), (ch, next_bound)))

def loop(k: Nat, +v: U32, +x: U32, +b: Nat, fit: N.lt(k, 32n), win: ShiftWindow(v, x, b, L.pow2(k))) ->
    Floor(v, U32.log2.go(k, x, b)):
  match k:
    case 0n:
      (+same, (nz, eof)) = win
      +eq = move(v, b, 1n, x, same)
      +at = Equal.trans(U32, U32.shrn(v, Nat.add(b, 1n)), U32.shrn(x, 1n), 0, eq, eof)
      %Equal.sym(U32, U32.shrn(v, b), x, same) : +Sigma<{U32.is_ne(_, 0) == True{} : Bool}, _ => {U32.shrn(v, 1n+b) == 0 : U32}>
      (nz, (%N.add_comm(b, 1n) : {U32.shrn(v, _) == 0 : U32}; at))
    case 1n++p:
      +small = N.lt_trans(p, 1n+p, 32n, N.lt_succ_self(p), fit)
      +t = U32.to_nat(U32.shln(1, p))
      +half = F.shln_one_nat(p, small)
      +span = L.pow2(1n+p)
      exact : {span == Nat.double(t) : Nat} = (%Equal.sym(Nat, t, L.pow2(p), half) : {span == Nat.double(_) : Nat}; {==})
      split(U32.is_ne(U32.shrn(x, t), 0), p, v, x, b, t, span, half, exact, win, {==},
        +q => +at => w => loop(p, v, q, at, small, w))

def floor(+v: U32, nonzero: {U32.is_ne(v, 0) == True{} : Bool}) -> Floor(v, U32.log2(v)):
  loop(5n, v, v, 0n, {==}, ({==}, (nonzero, F.shrn_shrn_zero(32n, 0n, v, {==}))))

def remainder(+v: U32, +d: Nat) -> Nat:
  Word.to_nat(32n, F.low(32n, d, F.word(v)))

def quotient(+v: U32, +d: Nat) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(v, d)), L.pow2(d)), remainder(v, d)) == U32.to_nat(v) : Nat}:
  U32{+w} = v
  %Equal.sym(Nat, U32.to_nat(U32.shrn(U32{w}, d)), F.high(32n, d, w), F.shrn_high(d, U32{w})) :
    {Nat.add(Nat.mul(_, L.pow2(d)), remainder(U32{w}, d)) == U32.to_nat(U32{w}) : Nat}
  F.low_high(32n, d, w)

def zero.bound(+v: U32, +d: Nat, hit: {U32.shrn(v, d) == 0 : U32}) -> N.lt(U32.to_nat(v), L.pow2(d)):
  +r = remainder(v, d)
  +p = L.pow2(d)
  %quotient(v, d) : N.lt(_, p)
  %Equal.sym(U32, U32.shrn(v, d), 0, hit) : N.lt(Nat.add(Nat.mul(U32.to_nat(_), p), r), p)
  F.low_lt(32n, d, F.word(v))

def at.le(+w: U32, +m: Nat, +r: Nat, n: Nat, eq: {U32.to_nat(w) == n : Nat}, nz: {U32.is_ne(w, 0) == True{} : Bool}) ->
    N.le(m, Nat.add(Nat.mul(n, m), r)):
  match n:
    case 0n:
      +e = L.u32_to_nat_inj(w, 0, eq)
      bad : {False{} == True{} : Bool} = (%e : {U32.is_ne(_, 0) == True{} : Bool}; nz)
      Empty.absurd(N.le(m, r), B.false_ne_true()(bad))
    case 1n++p:
      +t = Nat.add(m, Nat.mul(p, m))
      N.le_trans(m, t, Nat.add(t, r), N.le_add_right(m, Nat.mul(p, m)), N.le_add_right(t, r))

def nonzero.bound(+v: U32, +d: Nat, nz: {U32.is_ne(U32.shrn(v, d), 0) == True{} : Bool}) -> N.le(L.pow2(d), U32.to_nat(v)):
  +w = U32.shrn(v, d)
  %quotient(v, d) : N.le(L.pow2(d), _)
  at.le(w, L.pow2(d), remainder(v, d), U32.to_nat(w), {==}, nz)

def lower.depth(small: Bool, +i: Nat, +v: U32, +lim: Nat, eq: {lim == L.pow2(31n) : Nat},
    fit: N.lt(U32.to_nat(v), lim), lower: N.le(L.pow2(i), U32.to_nat(v)), which: {Nat.is_lt(i, 31n) == small : Bool}) -> N.lt(i, 31n):
  match small:
    case True{}:
      which
    case False{}:
      +p = L.pow2(i)
      +n = U32.to_nat(v)
      +b = Packed.pow2_le(31n, i, N.le_of_not_lt(i, 31n, which))
      +bm : N.le(lim, p) = (%Equal.sym(Nat, lim, L.pow2(31n), eq) : N.le(_, p); b)
      +up = N.le_trans(lim, p, n, bm, lower)
      Empty.absurd(N.lt(i, 31n), N.lt_irrefl(lim)(N.lt_of_le_of_lt(lim, n, lim, up, fit)))

def Bounds(+i: Nat, +needed: Nat) -> Data:
  +d = Nat.add(i, 1n)
  +Sigma<N.lt(d, 32n), _ => +Sigma<N.lt(L.pow2(d), L.pow2(32n)), _ => N.le(needed, L.pow2(d))>>

def sized(+v: U32, +needed: Nat, +lim: Nat, eq: {lim == L.pow2(31n) : Nat}, fit: N.lt(U32.to_nat(v), lim),
    size: {U32.to_nat(v) == needed : Nat}, +i: Nat, span: Floor(v, i)) -> Bounds(i, needed):
  (nz, eof) = span
  +d = Nat.add(i, 1n)
  +h = lower.depth(Nat.is_lt(i, 31n), i, v, lim, eq, fit, nonzero.bound(v, i, nz), {==})
  +comm = N.add_comm(1n, i)
  +hd : N.lt(d, 32n) = (%comm : N.lt(_, 32n); N.succ_lt_succ(i, 31n, h))
  zero : {U32.shrn(v, d) == 0 : U32} = (%comm : {U32.shrn(v, _) == 0 : U32}; eof)
  room : N.le(needed, L.pow2(d)) = (%size : N.le(_, L.pow2(d));
    N.le_of_lt(U32.to_nat(v), L.pow2(d), zero.bound(v, d, zero)))
  (hd, (F.pow2_lt(d, 32n, hd), room))

