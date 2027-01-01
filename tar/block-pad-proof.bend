import Base
import ./tar.bend as Tar
import ../bits/field-proof.bend as Field
import ../bytes/decimal-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def and_true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def and_false(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def and_ones(+d: Nat, +w: Word(d)) -> {Word.and(d, w, D.ones(d)) == w : Word(d)}:
  match d w:
    case 0n WNil{}: {==}
    case 1n+ +r WCon{+b, +t}:
      %Equal.sym(Bool, Bool.and(b, True{}), b, and_true(b)) : {WCon{_, Word.and(r, t, D.ones(r))} == WCon{b, t} : Word(1n+r)}
      Equal.cong(Word(r), Word(1n+r), x => WCon{b, x}, Word.and(r, t, D.ones(r)), t, and_ones(r, t))

def high_mask(d: Nat, k: Nat) -> Word(d):
  match d k:
    case 0n _: WNil{}
    case 1n+r 0n: WCon{True{}, D.ones(r)}
    case 1n+r 1n+s: WCon{False{}, high_mask(r, s)}

def clear(+d: Nat, +k: Nat, +w: Word(d)) -> {Word.and(d, w, high_mask(d, k)) == Field.clear_low(d, k, w) : Word(d)}:
  match d k w:
    case 0n _ WNil{}: {==}
    case 1n+ +r 0n WCon{+b, +t}: and_ones(1n+r, WCon{b, t})
    case 1n+ +r 1n+ +s WCon{+b, +t}:
      %Equal.sym(Bool, Bool.and(b, False{}), False{}, and_false(b)) : {WCon{_, Word.and(r, t, high_mask(r, s))} == WCon{False{}, Field.clear_low(r, s, t)} : Word(1n+r)}
      Equal.cong(Word(r), Word(1n+r), x => WCon{False{}, x}, Word.and(r, t, high_mask(r, s)), Field.clear_low(r, s, t), clear(r, s, t))

def truncate(+v: U32) -> U32:
  U32.and(v, 4294966784)

def truncate_shift(+v: U32) -> {truncate(v) == U32.shln(U32.shrn(v, 9n), 9n) : U32}:
  match v:
    case U32{+w}:
      +q : U32 = U32{Field.wshr(9n, 32n, w)}
      %Equal.sym(U32, U32.shrn(U32{w}, 9n), q, Field.shrn_word(9n, U32{w})) : {truncate(U32{w}) == U32.shln(_, 9n) : U32}
      %Equal.sym(U32, U32.shln(q, 9n), U32{Field.wshl(9n, 32n, Field.wshr(9n, 32n, w))}, Field.shln_word(9n, q)) :
        {truncate(U32{w}) == _ : U32}
      %Equal.sym(Word(32n), Field.wshl(9n, 32n, Field.wshr(9n, 32n, w)), Field.clear_low(32n, 9n, w), Field.shl_shr(32n, 9n, w)) :
        {truncate(U32{w}) == U32{_} : U32}
      Equal.cong(Word(32n), U32, x => U32{x}, Word.and(32n, w, high_mask(32n, 9n)), Field.clear_low(32n, 9n, w), clear(32n, 9n, w))

def shr_scale(+k: Nat, +v: U32) -> {U32.to_nat(U32.shln(U32.shrn(v, k), k)) == Nat.mul(Nat.div(U32.to_nat(v), L.pow2(k)), L.pow2(k)) : Nat}:
  +p = L.pow2(k)
  +q = U32.shrn(v, k)
  +qn = Nat.div(U32.to_nat(v), p)
  +eq = Field.shrn_nat(v, k)
  +h : N.lt(Nat.mul(U32.to_nat(q), p), L.pow2(32n)) =
    (%Equal.sym(Nat, U32.to_nat(q), qn, eq) : N.lt(Nat.mul(_, p), L.pow2(32n));
     N.lt_of_le_of_lt(Nat.mul(qn, p), U32.to_nat(v), L.pow2(32n), N.div_mul_le_self(U32.to_nat(v), p), L.u32_to_nat_lt(v)))
  Equal.trans(Nat, U32.to_nat(U32.shln(q, k)), Nat.mul(U32.to_nat(q), p), Nat.mul(qn, p), Field.shln_nat(q, k, h),
    Equal.cong(Nat, Nat, d => Nat.mul(d, p), U32.to_nat(q), qn, eq))

def truncate_nat(+v: U32, +p: Nat, scale: {L.pow2(9n) == p : Nat}) -> {U32.to_nat(truncate(v)) == Nat.mul(Nat.div(U32.to_nat(v), p), p) : Nat}:
  %Equal.sym(U32, truncate(v), U32.shln(U32.shrn(v, 9n), 9n), truncate_shift(v)) : {U32.to_nat(_) == Nat.mul(Nat.div(U32.to_nat(v), p), p) : Nat}
  %scale : {U32.to_nat(U32.shln(U32.shrn(v, 9n), 9n)) == Nat.mul(Nat.div(U32.to_nat(v), _), _) : Nat}
  shr_scale(9n, v)

def add_bias(+k: Nat, +n: U32, +bias: {U32.to_nat(511) == k : Nat}, fits: N.lt(Nat.add(U32.to_nat(n), k), L.pow2(32n))) ->
    {U32.to_nat(U32.add(n, 511)) == Nat.add(U32.to_nat(n), k) : Nat}:
  %bias : {U32.to_nat(U32.add(n, 511)) == Nat.add(U32.to_nat(n), _) : Nat}
  L.u32_add_nat(n, 511, (%Equal.sym(Nat, U32.to_nat(511), k, bias) : N.lt(Nat.add(U32.to_nat(n), _), L.pow2(32n)); fits))

def rounded(+k: Nat, +n: Nat) -> Nat:
  Nat.mul(Nat.div(Nat.add(n, k), 1n+k), 1n+k)

def pad_nat(+k: Nat, +n: U32, scale: {L.pow2(9n) == 1n+k : Nat}, bias: {U32.to_nat(511) == k : Nat}, fits: N.lt(Nat.add(U32.to_nat(n), k), L.pow2(32n))) -> {U32.to_nat(Tar.pad(n)) == rounded(k, U32.to_nat(n)) : Nat}:
  %Equal.sym(Nat, U32.to_nat(Tar.pad(n)), Nat.mul(Nat.div(U32.to_nat(U32.add(n, 511)), 1n+k), 1n+k), truncate_nat(U32.add(n, 511), 1n+k, scale)) :
    {_ == rounded(k, U32.to_nat(n)) : Nat}
  Equal.cong(Nat, Nat, x => Nat.mul(Nat.div(x, 1n+k), 1n+k), U32.to_nat(U32.add(n, 511)), Nat.add(U32.to_nat(n), k), add_bias(k, n, bias, fits))

def rounded_shift(+k: Nat, +n: Nat, +q: Nat) -> {rounded(k, Nat.add(Nat.mul(q, 1n+k), n)) == Nat.add(Nat.mul(q, 1n+k), rounded(k, n)) : Nat}:
  +base = Nat.mul(q, 1n+k)
  +tail = Nat.add(n, k)
  %Equal.sym(Nat, Nat.add(Nat.add(base, n), k), Nat.add(base, tail), N.add_assoc(base, n, k)) :
    {Nat.mul(Nat.div(_, 1n+k), 1n+k) == Nat.add(base, rounded(k, n)) : Nat}
  %N.add_comm(tail, base) : {Nat.mul(Nat.div(_, 1n+k), 1n+k) == Nat.add(base, rounded(k, n)) : Nat}
  %N.add_mul_div_right_sym(tail, q, k) :
    {Nat.mul(_, 1n+k) == Nat.add(base, rounded(k, n)) : Nat}
  %N.add_comm(q, Nat.div(tail, 1n+k)) : {Nat.mul(_, 1n+k) == Nat.add(base, rounded(k, n)) : Nat}
  N.add_mul(q, Nat.div(tail, 1n+k), 1n+k)

def pad_aligned_nat(+k: Nat, +n: U32, +q: Nat, +e: {U32.to_nat(n) == Nat.mul(q, 1n+k) : Nat},
    rounded_if: {U32.to_nat(Tar.pad(n)) == rounded(k, U32.to_nat(n)) : Nat}) -> {U32.to_nat(Tar.pad(n)) == U32.to_nat(n) : Nat}:
  %Equal.sym(Nat, U32.to_nat(Tar.pad(n)), rounded(k, U32.to_nat(n)), rounded_if) : {_ == U32.to_nat(n) : Nat}
  %Equal.sym(Nat, U32.to_nat(n), Nat.mul(q, 1n+k), e) : {rounded(k, _) == _ : Nat}
  %Equal.sym(Nat, Nat.add(Nat.mul(q, 1n+k), k), Nat.add(k, Nat.mul(q, 1n+k)), N.add_comm(Nat.mul(q, 1n+k), k)) :
    {Nat.mul(Nat.div(_, 1n+k), 1n+k) == Nat.mul(q, 1n+k) : Nat}
  %N.add_mul_div_right_sym(k, q, k) : {Nat.mul(_, 1n+k) == Nat.mul(q, 1n+k) : Nat}
  %Equal.sym(Nat, Nat.div(k, 1n+k), 0n, N.div_eq_zero_of_le(k, k, N.le_refl(k))) : {Nat.mul(Nat.add(_, q), 1n+k) == Nat.mul(q, 1n+k) : Nat}
  {==}

def pad_aligned(+k: Nat, +n: U32, +q: Nat, scale: {L.pow2(9n) == 1n+k : Nat}, bias: {U32.to_nat(511) == k : Nat}, e: {U32.to_nat(n) == Nat.mul(q, 1n+k) : Nat},
    room: N.lt(Nat.add(U32.to_nat(n), k), L.pow2(32n))) -> {Tar.pad(n) == n : U32}:
  L.u32_to_nat_inj(Tar.pad(n), n, pad_aligned_nat(k, n, q, e, pad_nat(k, n, scale, bias, room)))

def pad_add(+k: Nat, +off: U32, +n: U32, +q: Nat, +scale: {L.pow2(9n) == 1n+k : Nat}, +bias: {U32.to_nat(511) == k : Nat}, a: {U32.to_nat(off) == Nat.mul(q, 1n+k) : Nat},
    +fits: N.lt(Nat.add(Nat.add(U32.to_nat(off), U32.to_nat(n)), k), L.pow2(32n))) ->
    {Tar.pad(U32.add(off, n)) == U32.add(off, Tar.pad(n)) : U32}:
  +o = U32.to_nat(off)
  +x = U32.to_nat(n)
  +ox = Nat.add(o, x)
  +max = L.pow2(32n)
  +sum = U32.add(off, n)
  +total = Tar.pad(sum)
  +padded = Tar.pad(n)
  +pn = U32.to_nat(padded)
  +es = L.u32_add_nat(off, n, N.lt_of_le_of_lt(ox, Nat.add(ox, k), max, N.le_add_right(ox, k), fits))
  +p_fit : N.lt(Nat.add(x, k), max) =
    N.lt_of_le_of_lt(Nat.add(x, k), Nat.add(ox, k), max, N.add_le_add_right(x, ox, k, N.le_add_left(x, o)), fits)
  +eh = pad_nat(k, sum, scale, bias, (%Equal.sym(Nat, U32.to_nat(sum), ox, es) : N.lt(Nat.add(_, k), max); fits))
  +ep = pad_nat(k, n, scale, bias, p_fit)
  +eq : {U32.to_nat(total) == Nat.add(o, pn) : Nat} =
    (%Equal.sym(Nat, U32.to_nat(total), rounded(k, U32.to_nat(sum)), eh) : {_ == Nat.add(o, pn) : Nat};
     %Equal.sym(Nat, U32.to_nat(sum), ox, es) : {rounded(k, _) == Nat.add(o, pn) : Nat};
     %Equal.sym(Nat, o, Nat.mul(q, 1n+k), a) : {rounded(k, Nat.add(_, x)) == Nat.add(_, pn) : Nat};
     %Equal.sym(Nat, pn, rounded(k, x), ep) : {rounded(k, Nat.add(Nat.mul(q, 1n+k), x)) == Nat.add(Nat.mul(q, 1n+k), _) : Nat};
     rounded_shift(k, x, q))
  +ge : N.lt(Nat.add(o, pn), max) = (%eq : N.lt(_, max); L.u32_to_nat_lt(total))
  L.u32_to_nat_inj(total, U32.add(off, padded),
    Equal.trans(Nat, U32.to_nat(total), Nat.add(o, pn), U32.to_nat(U32.add(off, padded)), eq,
      Equal.sym(Nat, U32.to_nat(U32.add(off, padded)), Nat.add(o, pn), L.u32_add_nat(off, padded, ge))))
