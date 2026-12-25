import Base
import ./int.bend as Int
import ./word-model.bend as M
import ./LAWS.bend as Laws
import ./append-proof.bend as A
import ./sign-bit-proof.bend as Bits
import ./sign-proof.bend as S
import ./narrow-proof.bend as Nar
import ./bits-proof.bend as B
import ./halves-proof.bend as H
import ./halves-shift-proof.bend as Shift
import ./halves-laws-proof.bend as Halves
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Arithmetic
# ----------

def mul_pos(a: Nat, b: Nat, ha: N.lt(0n, a), hb: N.lt(0n, b)) -> N.lt(0n, Nat.mul(a, b)):
  match a b:
    case 0n _:
      Empty.absurd(N.lt(0n, 0n), N.lt_irrefl(0n)(ha))
    case 1n+c 0n:
      Empty.absurd(N.lt(0n, Nat.mul(1n+c, 0n)), N.lt_irrefl(0n)(hb))
    case 1n+c 1n+d:
      {==}

def mul_split(+a: Nat, +m: Nat, +d: Nat) ->
  {Nat.add(Nat.mul(Nat.div(Nat.div(a, m), d), Nat.mul(d, m)), Nat.add(Nat.mul(Nat.mod(Nat.div(a, m), d), m), Nat.mod(a, m))) == a : Nat}:
  +c = Nat.div(a, m)
  +s = Nat.mod(a, m)
  +q = Nat.div(c, d)
  +r = Nat.mod(c, d)
  %N.add_assoc(Nat.mul(q, Nat.mul(d, m)), Nat.mul(r, m), s) : {_ == a : Nat}
  %N.mul_assoc(q, d, m) : {Nat.add(Nat.add(_, Nat.mul(r, m)), s) == a : Nat}
  %N.add_mul(Nat.mul(q, d), r, m) : {Nat.add(_, s) == a : Nat}
  %N.mul_comm(d, q) : {Nat.add(Nat.mul(Nat.add(_, r), m), s) == a : Nat}
  %Equal.sym(Nat, Nat.add(Nat.mul(d, q), r), c, N.div_add_mod(c, d)) : {Nat.add(Nat.mul(_, m), s) == a : Nat}
  %N.mul_comm(m, c) : {Nat.add(_, s) == a : Nat}
  N.div_add_mod(a, m)

def digit_lt(+r: Nat, +s: Nat, +d: Nat, +m: Nat, hr: N.lt(r, d), hs: N.lt(s, m)) -> N.lt(Nat.add(Nat.mul(r, m), s), Nat.mul(d, m)):
  N.lt_of_lt_of_le(Nat.add(Nat.mul(r, m), s), Nat.add(Nat.mul(r, m), m), Nat.mul(d, m),
    N.add_lt_add_left(s, m, Nat.mul(r, m), hs),
    (%N.add_comm(m, Nat.mul(r, m)) : N.le(_, Nat.mul(d, m))
      N.mul_le_mul_right(1n+r, d, m, N.succ_le_of_lt(r, d, hr))))

# (a / m) / d = a / (d * m)
def div_div(+a: Nat, +m: Nat, +d: Nat, +hm: N.lt(0n, m), +hd: N.lt(0n, d)) ->
  {Nat.div(Nat.div(a, m), d) == Nat.div(a, Nat.mul(d, m)) : Nat}:
  +c = Nat.div(a, m)
  L.div_unique(Nat.mul(d, m), Nat.div(c, d), Nat.add(Nat.mul(Nat.mod(c, d), m), Nat.mod(a, m)), a,
    mul_pos(d, m, hd, hm),
    digit_lt(Nat.mod(c, d), Nat.mod(a, m), d, m, Nar.mod_lt_pos(c, d, hd), Nar.mod_lt_pos(a, m, hm)),
    mul_split(a, m, d))

def mul_two(+x: Nat) -> {Nat.mul(x, 2n) == Nat.double(x) : Nat}:
  %N.mul_comm(2n, x) : {_ == Nat.double(x) : Nat}
  N.double_eq_two_mul_sym(x)

def div_two_in(+a: Nat, +p: Nat, +hp: N.lt(0n, p)) -> {Nat.div(Nat.div(a, 2n), p) == Nat.div(a, Nat.double(p)) : Nat}:
  %mul_two(p) : {Nat.div(Nat.div(a, 2n), p) == Nat.div(a, _) : Nat}
  div_div(a, 2n, p, {==}, hp)

def div_two_out(+a: Nat, +p: Nat, +hp: N.lt(0n, p)) -> {Nat.div(Nat.div(a, p), 2n) == Nat.div(a, Nat.double(p)) : Nat}:
  %N.double_eq_two_mul_sym(p) : {Nat.div(Nat.div(a, p), 2n) == Nat.div(a, _) : Nat}
  div_div(a, p, 2n, hp, {==})

def mod_mul(+a: Nat, +b: Nat, +m: Nat) -> {Nat.mod(Nat.mul(Nat.mod(a, m), b), m) == Nat.mod(Nat.mul(a, b), m) : Nat}:
  %N.mul_comm(b, Nat.mod(a, m)) : {Nat.mod(_, m) == Nat.mod(Nat.mul(a, b), m) : Nat}
  %N.mul_comm(b, a) : {Nat.mod(Nat.mul(b, Nat.mod(a, m)), m) == Nat.mod(_, m) : Nat}
  L.mod_add_product(0n, b, a, m)

def mod_double(+a: Nat, +m: Nat) -> {Nat.mod(Nat.double(Nat.mod(a, m)), m) == Nat.mod(Nat.double(a), m) : Nat}:
  %mul_two(Nat.mod(a, m)) : {Nat.mod(_, m) == Nat.mod(Nat.double(a), m) : Nat}
  %mul_two(a) : {Nat.mod(Nat.mul(Nat.mod(a, m), 2n), m) == Nat.mod(_, m) : Nat}
  mod_mul(a, 2n, m)

# (x mod (m * q)) mod m = x mod m
def mod_of_mul(+x: Nat, +m: Nat, +q: Nat, +n: Nat, e: {Nat.mul(m, q) == n : Nat}) -> {Nat.mod(Nat.mod(x, n), m) == Nat.mod(x, m) : Nat}:
  +r = Nat.mod(x, n)
  +d = Nat.div(x, n)
  Equal.trans(Nat, Nat.mod(r, m), Nat.mod(Nat.add(r, Nat.mul(m, Nat.mul(q, d))), m), Nat.mod(x, m),
    Equal.sym(Nat, Nat.mod(Nat.add(r, Nat.mul(m, Nat.mul(q, d))), m), Nat.mod(r, m), N.add_mul_mod_self_left(r, m, Nat.mul(q, d))),
    Equal.cong(Nat, Nat, v => Nat.mod(v, m), Nat.add(r, Nat.mul(m, Nat.mul(q, d))), x,
      (%N.mul_assoc(m, q, d) : {Nat.add(r, _) == x : Nat}
        %Equal.sym(Nat, Nat.mul(m, q), n, e) : {Nat.add(r, Nat.mul(_, d)) == x : Nat}
        %N.add_comm(Nat.mul(n, d), r) : {_ == x : Nat}
        N.div_add_mod(x, n))))

# Rounding down in two steps, the halving first or last.
def odd_mul(+h: Nat, +q: Nat) -> {Nat.add(h, Nat.mul(Nat.mul(h, q), 2n)) == Nat.mul(h, 1n+Nat.double(q)) : Nat}:
  %mul_two(q) : {Nat.add(h, Nat.mul(Nat.mul(h, q), 2n)) == Nat.mul(h, 1n+_) : Nat}
  %N.mul_succ_sym(h, Nat.mul(q, 2n)) : {Nat.add(h, Nat.mul(Nat.mul(h, q), 2n)) == _ : Nat}
  %N.mul_assoc(h, q, 2n) : {Nat.add(h, Nat.mul(Nat.mul(h, q), 2n)) == Nat.add(_, h) : Nat}
  N.add_comm(h, Nat.mul(Nat.mul(h, q), 2n))

def floor_in(+r: Nat, +h: Nat, p: Nat, +hp: N.lt(0n, p)) ->
  {Laws.floor_rank(Nat.div(Nat.add(h, r), 2n), h, p) == Laws.floor_rank(r, h, Nat.double(p)) : Nat}:
  match p:
    case 0n:
      Empty.absurd({Laws.floor_rank(Nat.div(Nat.add(h, r), 2n), h, 0n) == Laws.floor_rank(r, h, 0n) : Nat}, N.lt_irrefl(0n)(hp))
    case 1n+ +q:
      +t = Nat.mul(h, q)
      %N.sub_zero_sym(q) : {Nat.div(Nat.add(Nat.div(Nat.add(h, r), 2n), Nat.mul(h, _)), 1n+q) ==
        Laws.floor_rank(r, h, Nat.double(1n+q)) : Nat}
      %N.add_mul_div_right(Nat.add(h, r), t, 1n) : {Nat.div(_, 1n+q) == Laws.floor_rank(r, h, Nat.double(1n+q)) : Nat}
      %Equal.sym(Nat, Nat.div(Nat.div(Nat.add(Nat.add(h, r), Nat.mul(t, 2n)), 2n), 1n+q),
        Nat.div(Nat.add(Nat.add(h, r), Nat.mul(t, 2n)), Nat.double(1n+q)), div_two_in(Nat.add(Nat.add(h, r), Nat.mul(t, 2n)), 1n+q, hp)) :
        {_ == Laws.floor_rank(r, h, Nat.double(1n+q)) : Nat}
      Equal.cong(Nat, Nat, v => Nat.div(v, Nat.double(1n+q)), Nat.add(Nat.add(h, r), Nat.mul(t, 2n)),
        Nat.add(r, Nat.mul(h, 1n+Nat.double(q))),
        (%odd_mul(h, q) : {Nat.add(Nat.add(h, r), Nat.mul(t, 2n)) == Nat.add(r, _) : Nat}
          %N.add_comm(r, h) : {Nat.add(_, Nat.mul(t, 2n)) == Nat.add(r, Nat.add(h, Nat.mul(t, 2n))) : Nat}
          N.add_assoc(r, h, Nat.mul(t, 2n))))

def floor_out(+r: Nat, +h: Nat, p: Nat, +hp: N.lt(0n, p)) ->
  {Nat.div(Nat.add(h, Laws.floor_rank(r, h, p)), 2n) == Laws.floor_rank(r, h, Nat.double(p)) : Nat}:
  match p:
    case 0n:
      Empty.absurd({Nat.div(Nat.add(h, Laws.floor_rank(r, h, 0n)), 2n) == Laws.floor_rank(r, h, 0n) : Nat}, N.lt_irrefl(0n)(hp))
    case 1n+ +q:
      +t = Nat.mul(h, q)
      +y = Nat.add(Nat.add(r, t), Nat.mul(h, 1n+q))
      %N.sub_zero_sym(q) : {Nat.div(Nat.add(h, Nat.div(Nat.add(r, Nat.mul(h, _)), 1n+q)), 2n) ==
        Laws.floor_rank(r, h, Nat.double(1n+q)) : Nat}
      %N.add_comm(Nat.div(Nat.add(r, t), 1n+q), h) : {Nat.div(_, 2n) == Laws.floor_rank(r, h, Nat.double(1n+q)) : Nat}
      %N.add_mul_div_right(Nat.add(r, t), h, q) : {Nat.div(_, 2n) == Laws.floor_rank(r, h, Nat.double(1n+q)) : Nat}
      %Equal.sym(Nat, Nat.div(Nat.div(y, 1n+q), 2n), Nat.div(y, Nat.double(1n+q)), div_two_out(y, 1n+q, hp)) :
        {_ == Laws.floor_rank(r, h, Nat.double(1n+q)) : Nat}
      Equal.cong(Nat, Nat, v => Nat.div(v, Nat.double(1n+q)), y, Nat.add(r, Nat.mul(h, 1n+Nat.double(q))),
        Equal.trans(Nat, y, Nat.add(r, Nat.add(t, Nat.mul(h, 1n+q))), Nat.add(r, Nat.mul(h, 1n+Nat.double(q))),
          N.add_assoc(r, t, Nat.mul(h, 1n+q)),
          Equal.cong(Nat, Nat, v => Nat.add(r, v), Nat.add(t, Nat.mul(h, 1n+q)), Nat.mul(h, 1n+Nat.double(q)),
            (%N.mul_add(h, q, 1n+q) : {_ == Nat.mul(h, 1n+Nat.double(q)) : Nat}
              %N.add_succ_sym(q, q) : {Nat.mul(h, _) == Nat.mul(h, 1n+Nat.double(q)) : Nat}
              %N.double_eq_add(q) : {Nat.mul(h, 1n+_) == Nat.mul(h, 1n+Nat.double(q)) : Nat}
              {==}))))

# One step on words
# -----------------

def pad_one(c: Bool) -> {L.bit(c, 0n) == Nat.add(L.scale(c, 1n), 0n) : Nat}:
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

def rank_one(c: Bool) -> {Laws.signed_rank(0n, WCon{c, WNil{}}) == Nat.add(L.scale(Bool.not(c), 1n), 0n) : Nat}:
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

def pad_value(n: Nat, +c: Bool, w: Word(n)) ->
  {Word.to_nat(1n+n, A.pad(n, c, w)) == Nat.add(L.scale(c, L.pow2(n)), Word.to_nat(n, w)) : Nat}:
  match n w:
    case 0n WNil{}:
      %L.to_nat_con(0n, c, WNil{}) : {_ == Nat.add(L.scale(c, 1n), 0n) : Nat}
      pad_one(c)
    case 1n+ +p WCon{+h, +t}:
      %L.to_nat_con(1n+p, h, A.pad(p, c, t)) : {_ == Nat.add(L.scale(c, L.pow2(1n+p)), Word.to_nat(1n+p, WCon{h, t})) : Nat}
      %L.to_nat_con(p, h, t) : {L.bit(h, Word.to_nat(1n+p, A.pad(p, c, t))) == Nat.add(L.scale(c, L.pow2(1n+p)), _) : Nat}
      Bits.split_step(h, c, L.pow2(p), Word.to_nat(p, t), Word.to_nat(1n+p, A.pad(p, c, t)), pad_value(p, c, t))

def pad_rank(n: Nat, +c: Bool, w: Word(n)) ->
  {Laws.signed_rank(n, A.pad(n, c, w)) == Nat.add(L.scale(Bool.not(c), L.pow2(n)), Word.to_nat(n, w)) : Nat}:
  match n w:
    case 0n WNil{}:
      rank_one(c)
    case 1n+ +p WCon{+h, +t}:
      %L.to_nat_con(p, h, t) : {L.bit(h, Laws.signed_rank(p, A.pad(p, c, t))) == Nat.add(L.scale(Bool.not(c), L.pow2(1n+p)), _) : Nat}
      Bits.split_step(h, Bool.not(c), L.pow2(p), Word.to_nat(p, t), Laws.signed_rank(p, A.pad(p, c, t)), pad_rank(p, c, t))

def pad_top(n: Nat, c: Bool, w: Word(n)) -> {Bits.top(n, A.pad(n, c, w)) == c : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{h, t}:
      pad_top(p, c, t)

# w shifted right by one bit, with c as the new top bit.
def half(n: Nat, c: Bool, w: Word(1n+n)) -> Word(1n+n):
  match w:
    case WCon{b, t}:
      A.pad(n, c, t)

def shr_half(+n: Nat, w: Word(1n+n)) -> {Word.shr(1n+n, w) == half(n, False{}, w) : Word(1n+n)}:
  match w:
    case WCon{b, t}:
      Shift.pad_false(n, t)

def half_value(+n: Nat, w: Word(1n+n)) -> {Word.to_nat(1n+n, half(n, False{}, w)) == Nat.div(Word.to_nat(1n+n, w), 2n) : Nat}:
  match w:
    case WCon{+b, +t}:
      %L.to_nat_con(n, b, t) : {Word.to_nat(1n+n, A.pad(n, False{}, t)) == Nat.div(_, 2n) : Nat}
      %B.bit_half(b, Word.to_nat(n, t)) : {Word.to_nat(1n+n, A.pad(n, False{}, t)) == _ : Nat}
      pad_value(n, False{}, t)

def sign_move(s: Bool, +p: Nat, +l: Nat) ->
  {Nat.add(L.scale(Bool.not(s), Nat.double(p)), Nat.add(L.scale(s, p), l)) == Nat.add(p, Nat.add(L.scale(Bool.not(s), p), l)) : Nat}:
  match s:
    case False{}:
      %N.double_eq_add_sym(p) : {Nat.add(_, l) == Nat.add(p, Nat.add(p, l)) : Nat}
      N.add_assoc(p, p, l)
    case True{}:
      {==}

def half_rank(+n: Nat, w: Word(1n+n)) ->
  {Laws.signed_rank(n, half(n, Bits.top(n, w), w)) == Nat.div(Nat.add(L.pow2(n), Laws.signed_rank(n, w)), 2n) : Nat}:
  match n w:
    case 0n WCon{False{}, WNil{}}:
      {==}
    case 0n WCon{True{}, WNil{}}:
      {==}
    case 1n+ +p WCon{+b, +t}:
      +s = Bits.top(p, t)
      +h = L.pow2(p)
      +r = Laws.signed_rank(p, t)
      Equal.trans(Nat, Laws.signed_rank(1n+p, A.pad(1n+p, s, t)), Nat.add(L.scale(Bool.not(s), Nat.double(h)), Word.to_nat(1n+p, t)),
        Nat.div(Nat.add(Nat.double(h), L.bit(b, r)), 2n), pad_rank(1n+p, s, t),
        (%Equal.sym(Nat, Nat.add(Nat.double(h), L.bit(b, r)), L.bit(b, Nat.add(h, r)), L.double_add_bit(b, h, r)) :
          {Nat.add(L.scale(Bool.not(s), Nat.double(h)), Word.to_nat(1n+p, t)) == Nat.div(_, 2n) : Nat}
          %B.bit_half(b, Nat.add(h, r)) : {Nat.add(L.scale(Bool.not(s), Nat.double(h)), Word.to_nat(1n+p, t)) == _ : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, t), Nat.add(L.scale(s, h), Bits.low(p, t)), Bits.value_split(p, t)) :
            {Nat.add(L.scale(Bool.not(s), Nat.double(h)), _) == Nat.add(h, r) : Nat}
          %Equal.sym(Nat, r, Nat.add(L.scale(Bool.not(s), h), Bits.low(p, t)), S.rank_split(p, t)) :
            {Nat.add(L.scale(Bool.not(s), Nat.double(h)), Nat.add(L.scale(s, h), Bits.low(p, t))) == Nat.add(h, _) : Nat}
          sign_move(s, h, Bits.low(p, t))))

def half_top(+n: Nat, c: Bool, w: Word(1n+n)) -> {Bits.top(n, half(n, c, w)) == c : Bool}:
  match w:
    case WCon{b, t}:
      pad_top(n, c, t)

def half_at(+n: Nat, +c: Bool, +w: Word(1n+n), e: {Bits.top(n, w) == c : Bool}) ->
  {Laws.signed_rank(n, half(n, c, w)) == Nat.div(Nat.add(L.pow2(n), Laws.signed_rank(n, w)), 2n) : Nat}:
  %e : {Laws.signed_rank(n, half(n, _, w)) == Nat.div(Nat.add(L.pow2(n), Laws.signed_rank(n, w)), 2n) : Nat}
  half_rank(n, w)

# U32 loops: the last step is outermost
# -------------------------------------

def double_at(+x: Nat, +z: Nat, +a: Nat, +c: Nat, +m: Nat, ex: {a == x : Nat}, ez: {c == z : Nat},
  h: {c == Nat.mod(Nat.double(a), m) : Nat}) -> {z == Nat.mod(Nat.double(x), m) : Nat}:
  %ez : {_ == Nat.mod(Nat.double(x), m) : Nat}
  %ex : {c == Nat.mod(Nat.double(_), m) : Nat}
  h

def u32_shl_step(x: U32) -> {U32.to_nat(U32.shl(x)) == Nat.mod(Nat.double(U32.to_nat(x)), L.pow2(32n)) : Nat}:
  match x:
    case U32{+w}:
      double_at(U32.to_nat(U32{w}), U32.to_nat(U32.shl(U32{w})), Word.to_nat(32n, w), Word.to_nat(32n, Word.shl(32n, w)),
        L.pow2(32n), {==}, {==}, L.word_shl_mod(32n, w))

def u32_shr_step(x: U32) -> {U32.to_nat(U32.shr(x)) == Nat.div(U32.to_nat(x), 2n) : Nat}:
  match x:
    case U32{+w}:
      %Equal.sym(Word(32n), Word.shr(32n, w), half(31n, False{}, w), shr_half(31n, w)) :
        {Word.to_nat(32n, _) == Nat.div(Word.to_nat(32n, w), 2n) : Nat}
      half_value(31n, w)

# m stands for 2^32.
def u32_shl_step_at(+x: U32, +m: Nat, em: {L.pow2(32n) == m : Nat}) -> {U32.to_nat(U32.shl(x)) == Nat.mod(Nat.double(U32.to_nat(x)), m) : Nat}:
  %em : {U32.to_nat(U32.shl(x)) == Nat.mod(Nat.double(U32.to_nat(x)), _) : Nat}
  u32_shl_step(x)

def shl_u32(+x: U32, k: Nat, +m: Nat, +hx: N.lt(U32.to_nat(x), m),
  +em: {L.pow2(32n) == m : Nat}) ->
  {U32.to_nat(U32.shln(x, k)) == Nat.mod(Nat.mul(U32.to_nat(x), L.pow2(k)), m) : Nat}:
  match k:
    case 0n:
      %N.mul_one_sym(U32.to_nat(x)) : {U32.to_nat(x) == Nat.mod(_, m) : Nat}
      Equal.sym(Nat, Nat.mod(U32.to_nat(x), m), U32.to_nat(x), N.mod_eq_of_lt(U32.to_nat(x), m, hx))
    case 1n+ +j:
      +v = Nat.mul(U32.to_nat(x), L.pow2(j))
      Equal.trans(Nat, U32.to_nat(U32.shl(U32.shln(x, j))), Nat.mod(Nat.double(U32.to_nat(U32.shln(x, j))), m),
        Nat.mod(Nat.mul(U32.to_nat(x), Nat.double(L.pow2(j))), m), u32_shl_step_at(U32.shln(x, j), m, em),
        (%Equal.sym(Nat, U32.to_nat(U32.shln(x, j)), Nat.mod(v, m), shl_u32(x, j, m, hx, em)) :
          {Nat.mod(Nat.double(_), m) == Nat.mod(Nat.mul(U32.to_nat(x), Nat.double(L.pow2(j))), m) : Nat}
          %N.mul_double_sym(U32.to_nat(x), L.pow2(j)) : {Nat.mod(Nat.double(Nat.mod(v, m)), m) == Nat.mod(_, m) : Nat}
          mod_double(v, m)))

def shr_u32(+x: U32, k: Nat) -> {U32.to_nat(U32.shrn(x, k)) == Nat.div(U32.to_nat(x), L.pow2(k)) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, Nat.div(U32.to_nat(x), 1n), U32.to_nat(x), N.div_one(U32.to_nat(x)))
    case 1n+ +j:
      Equal.trans(Nat, U32.to_nat(U32.shr(U32.shrn(x, j))), Nat.div(U32.to_nat(U32.shrn(x, j)), 2n),
        Nat.div(U32.to_nat(x), Nat.double(L.pow2(j))), u32_shr_step(U32.shrn(x, j)),
        (%Equal.sym(Nat, U32.to_nat(U32.shrn(x, j)), Nat.div(U32.to_nat(x), L.pow2(j)), shr_u32(x, j)) :
          {Nat.div(_, 2n) == Nat.div(U32.to_nat(x), Nat.double(L.pow2(j))) : Nat}
          div_two_out(U32.to_nat(x), L.pow2(j), Nar.pow2_pos(j))))

def at(+x: Nat, +z: Nat, +a: Nat, +c: Nat, +p: Nat, +m: Nat, ex: {a == x : Nat}, ez: {c == z : Nat},
  h: {c == Nat.mod(Nat.mul(a, p), m) : Nat}) -> {z == Nat.mod(Nat.mul(x, p), m) : Nat}:
  %ez : {_ == Nat.mod(Nat.mul(x, p), m) : Nat}
  %ex : {c == Nat.mod(Nat.mul(_, p), m) : Nat}
  h

def shl_narrow(+x: U32, +k: Nat, +n: Nat, +q: Nat, +m: Nat, e: {Nat.mul(L.pow2(n), q) == m : Nat},
  h: {U32.to_nat(U32.shln(x, k)) == Nat.mod(Nat.mul(U32.to_nat(x), L.pow2(k)), m) : Nat}) ->
  {U32.to_nat(U32.and(U32.shln(x, k), Nar.mask(n))) == Nat.mod(Nat.mul(U32.to_nat(x), L.pow2(k)), L.pow2(n)) : Nat}:
  +v = Nat.mul(U32.to_nat(x), L.pow2(k))
  Equal.trans(Nat, U32.to_nat(U32.and(U32.shln(x, k), Nar.mask(n))), Nat.mod(U32.to_nat(U32.shln(x, k)), L.pow2(n)), Nat.mod(v, L.pow2(n)),
    Nar.u32_mask_mod(U32.shln(x, k), n),
    (%Equal.sym(Nat, U32.to_nat(U32.shln(x, k)), Nat.mod(v, m), h) : {Nat.mod(_, L.pow2(n)) == Nat.mod(v, L.pow2(n)) : Nat}
      mod_of_mul(v, L.pow2(n), q, m, e)))

def Laws.u8_shl_nat(a, k):
  match a:
    case Int.U8{+x}:
      at(Int.U8.to_nat(Int.U8{x}), Int.U8.to_nat(Int.U8.shl(Int.U8{x}, k)), U32.to_nat(x), U32.to_nat(U32.and(U32.shln(x, k), Nar.mask(8n))),
        L.pow2(k), L.pow2(8n), {==}, {==},
        shl_narrow(x, k, 8n, L.pow2(24n), L.pow2(32n), Nar.split_eq(8n, 24n, 32n, {==}),
          shl_u32(x, k, L.pow2(32n), L.u32_to_nat_lt(x), {==})))

def Laws.u16_shl_nat(a, k):
  match a:
    case Int.U16{+x}:
      at(Int.U16.to_nat(Int.U16{x}), Int.U16.to_nat(Int.U16.shl(Int.U16{x}, k)), U32.to_nat(x), U32.to_nat(U32.and(U32.shln(x, k), Nar.mask(16n))),
        L.pow2(k), L.pow2(16n), {==}, {==},
        shl_narrow(x, k, 16n, L.pow2(16n), L.pow2(32n), Nar.split_eq(16n, 16n, 32n, {==}),
          shl_u32(x, k, L.pow2(32n), L.u32_to_nat_lt(x), {==})))

def Laws.i32_shl_nat(a, k):
  match a:
    case Int.I32{+x}:
      at(Laws.i32_residue(Int.I32{x}), Laws.i32_residue(Int.I32.shl(Int.I32{x}, k)), U32.to_nat(x), U32.to_nat(U32.shln(x, k)),
        L.pow2(k), L.pow2(32n), {==}, {==}, shl_u32(x, k, L.pow2(32n), L.u32_to_nat_lt(x), {==}))

def Laws.u8_shr_nat(a, k):
  match a:
    case Int.U8{+x}:
      shr_u32(x, k)

def Laws.u16_shr_nat(a, k):
  match a:
    case Int.U16{+x}:
      shr_u32(x, k)

# Two halves: the first step is innermost
# ---------------------------------------

def shls(+n: Nat, k: Nat, w: Word(n)) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+j:
      shls(n, j, Word.shl.put(n, False{}, w))

def shrs(+n: Nat, +s: Bool, k: Nat, +w: Word(1n+n)) -> Word(1n+n):
  match k:
    case 0n:
      w
    case 1n+j:
      shrs(n, s, j, half(n, Bool.and(s, Bits.top(n, w)), w))

def shls_value(+n: Nat, k: Nat, +w: Word(n)) ->
  {Word.to_nat(n, shls(n, k, w)) == Nat.mod(Nat.mul(Word.to_nat(n, w), L.pow2(k)), L.pow2(n)) : Nat}:
  match k:
    case 0n:
      +v = Word.to_nat(n, w)
      %N.mul_one_sym(v) : {v == Nat.mod(_, L.pow2(n)) : Nat}
      Equal.sym(Nat, Nat.mod(v, L.pow2(n)), v, N.mod_eq_of_lt(v, L.pow2(n), L.word_to_nat_lt(n, w)))
    case 1n+ +j:
      +v = Word.to_nat(n, w)
      +m = L.pow2(n)
      +p = L.pow2(j)
      +u = Word.shl.put(n, False{}, w)
      Equal.trans(Nat, Word.to_nat(n, shls(n, j, u)), Nat.mod(Nat.mul(Word.to_nat(n, u), p), m), Nat.mod(Nat.mul(v, Nat.double(p)), m),
        shls_value(n, j, u),
        (%Equal.sym(Nat, Word.to_nat(n, u), Nat.mod(Nat.double(v), m), L.word_shl_put_mod(n, False{}, w)) :
          {Nat.mod(Nat.mul(_, p), m) == Nat.mod(Nat.mul(v, Nat.double(p)), m) : Nat}
          Equal.trans(Nat, Nat.mod(Nat.mul(Nat.mod(Nat.double(v), m), p), m), Nat.mod(Nat.mul(Nat.double(v), p), m),
            Nat.mod(Nat.mul(v, Nat.double(p)), m), mod_mul(Nat.double(v), p, m),
            (%N.double_mul(v, p) : {Nat.mod(_, m) == Nat.mod(Nat.mul(v, Nat.double(p)), m) : Nat}
              %N.mul_double_sym(v, p) : {Nat.mod(Nat.double(Nat.mul(v, p)), m) == Nat.mod(_, m) : Nat}
              {==}))))

def shrs_value(+n: Nat, k: Nat, +w: Word(1n+n)) ->
  {Word.to_nat(1n+n, shrs(n, False{}, k, w)) == Nat.div(Word.to_nat(1n+n, w), L.pow2(k)) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, Nat.div(Word.to_nat(1n+n, w), 1n), Word.to_nat(1n+n, w), N.div_one(Word.to_nat(1n+n, w)))
    case 1n+ +j:
      +v = Word.to_nat(1n+n, w)
      +u = half(n, False{}, w)
      Equal.trans(Nat, Word.to_nat(1n+n, shrs(n, False{}, j, u)), Nat.div(Word.to_nat(1n+n, u), L.pow2(j)), Nat.div(v, Nat.double(L.pow2(j))),
        shrs_value(n, j, u),
        (%Equal.sym(Nat, Word.to_nat(1n+n, u), Nat.div(v, 2n), half_value(n, w)) :
          {Nat.div(_, L.pow2(j)) == Nat.div(v, Nat.double(L.pow2(j))) : Nat}
          div_two_in(v, L.pow2(j), Nar.pow2_pos(j))))

def floor_zero(+r: Nat, +h: Nat) -> {r == Laws.floor_rank(r, h, 1n) : Nat}:
  %N.mul_zero_sym(h) : {r == Nat.div(Nat.add(r, _), 1n) : Nat}
  %N.add_zero_sym(r) : {r == Nat.div(_, 1n) : Nat}
  Equal.sym(Nat, Nat.div(r, 1n), r, N.div_one(r))

def shrs_rank(+n: Nat, k: Nat, +w: Word(1n+n)) ->
  {Laws.signed_rank(n, shrs(n, True{}, k, w)) == Laws.floor_rank(Laws.signed_rank(n, w), L.pow2(n), L.pow2(k)) : Nat}:
  match k:
    case 0n:
      floor_zero(Laws.signed_rank(n, w), L.pow2(n))
    case 1n+ +j:
      +r = Laws.signed_rank(n, w)
      +h = L.pow2(n)
      +u = half(n, Bits.top(n, w), w)
      Equal.trans(Nat, Laws.signed_rank(n, shrs(n, True{}, j, u)), Laws.floor_rank(Laws.signed_rank(n, u), h, L.pow2(j)),
        Laws.floor_rank(r, h, Nat.double(L.pow2(j))), shrs_rank(n, j, u),
        (%Equal.sym(Nat, Laws.signed_rank(n, u), Nat.div(Nat.add(h, r), 2n), half_rank(n, w)) :
          {Laws.floor_rank(_, h, L.pow2(j)) == Laws.floor_rank(r, h, Nat.double(L.pow2(j))) : Nat}
          floor_in(r, h, L.pow2(j), Nar.pow2_pos(j))))

def ref_shl(k: Nat, +x: Int.W64) -> {H.word(Int.W64.shl(k, x)) == shls(64n, k, H.word(x)) : Word(64n)}:
  match k:
    case 0n:
      {==}
    case 1n+ +j:
      %Shift.ref_shl_put(False{}, x) : {H.word(Int.W64.shl(j, Int.W64.shl.put(False{}, x))) == shls(64n, j, _) : Word(64n)}
      ref_shl(j, Int.W64.shl.put(False{}, x))

def half_eq(c: Bool, w: Word(64n)) -> {Shift.half(c, w) == half(63n, c, w) : Word(64n)}:
  match w:
    case WCon{b, t}:
      {==}

def ref_top(+x: Int.W64) -> {Int.W64.msb(x) == Bits.top(63n, H.word(x)) : Bool}:
  Equal.trans(Bool, Int.W64.msb(x), M.Int.msb(64n, H.word(x)), Bits.top(63n, H.word(x)), Shift.ref_msb(x), Bits.msb_top(63n, False{}, H.word(x)))

def ref_shr(+s: Bool, k: Nat, +x: Int.W64) -> {H.word(Int.W64.shr(s, k, x)) == shrs(63n, s, k, H.word(x)) : Word(64n)}:
  match k:
    case 0n:
      {==}
    case 1n+ +j:
      +c = Bool.and(s, Int.W64.msb(x))
      +y = Int.W64.shr.put(c, x)
      %ref_top(x) : {H.word(Int.W64.shr(s, j, y)) == shrs(63n, s, j, half(63n, Bool.and(s, _), H.word(x))) : Word(64n)}
      %half_eq(c, H.word(x)) : {H.word(Int.W64.shr(s, j, y)) == shrs(63n, s, j, _) : Word(64n)}
      %Shift.ref_shr_put(c, x) : {H.word(Int.W64.shr(s, j, y)) == shrs(63n, s, j, _) : Word(64n)}
      ref_shr(s, j, y)

def Laws.u64_shl_nat(a, k):
  match a:
    case Int.U64{+x}:
      at(Int.U64.to_nat(Int.U64{x}), Int.U64.to_nat(Int.U64.shl(Int.U64{x}, k)), Word.to_nat(64n, H.word(x)), Word.to_nat(64n, shls(64n, k, H.word(x))),
        L.pow2(k), L.pow2(64n), Halves.value(x), Halves.value_of(Int.W64.shl(k, x), shls(64n, k, H.word(x)), ref_shl(k, x)),
        shls_value(64n, k, H.word(x)))

def Laws.i64_shl_nat(a, k):
  match a:
    case Int.I64{+x}:
      at(Laws.i64_residue(Int.I64{x}), Laws.i64_residue(Int.I64.shl(Int.I64{x}, k)), Word.to_nat(64n, H.word(x)), Word.to_nat(64n, shls(64n, k, H.word(x))),
        L.pow2(k), L.pow2(64n), Halves.value(x), Halves.value_of(Int.W64.shl(k, x), shls(64n, k, H.word(x)), ref_shl(k, x)),
        shls_value(64n, k, H.word(x)))

def div_at(+x: Nat, +z: Nat, +a: Nat, +c: Nat, +p: Nat, ex: {a == x : Nat}, ez: {c == z : Nat}, h: {c == Nat.div(a, p) : Nat}) ->
  {z == Nat.div(x, p) : Nat}:
  %ez : {_ == Nat.div(x, p) : Nat}
  %ex : {c == Nat.div(_, p) : Nat}
  h

def Laws.u64_shr_nat(a, k):
  match a:
    case Int.U64{+x}:
      div_at(Int.U64.to_nat(Int.U64{x}), Int.U64.to_nat(Int.U64.shr(Int.U64{x}, k)), Word.to_nat(64n, H.word(x)),
        Word.to_nat(64n, shrs(63n, False{}, k, H.word(x))), L.pow2(k), Halves.value(x),
        Halves.value_of(Int.W64.shr(False{}, k, x), shrs(63n, False{}, k, H.word(x)), ref_shr(False{}, k, x)), shrs_value(63n, k, H.word(x)))

def floor_at(+x: Nat, +z: Nat, +a: Nat, +c: Nat, +h: Nat, +p: Nat, ex: {a == x : Nat}, ez: {c == z : Nat}, e: {c == Laws.floor_rank(a, h, p) : Nat}) ->
  {z == Laws.floor_rank(x, h, p) : Nat}:
  %ez : {_ == Laws.floor_rank(x, h, p) : Nat}
  %ex : {c == Laws.floor_rank(_, h, p) : Nat}
  e

def Laws.i64_shr_int(a, k):
  match a:
    case Int.I64{+x}:
      floor_at(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64.shr(Int.I64{x}, k)), Laws.signed_rank(63n, H.word(x)),
        Laws.signed_rank(63n, shrs(63n, True{}, k, H.word(x))), L.pow2(63n), L.pow2(k), Halves.rank(x),
        Halves.rank_of(Int.W64.shr(True{}, k, x), shrs(63n, True{}, k, H.word(x)), ref_shr(True{}, k, x)), shrs_rank(63n, k, H.word(x)))

# The signed 32-bit shift
# -----------------------

def sars(+n: Nat, +c: Bool, k: Nat, +w: Word(1n+n)) -> Word(1n+n):
  match k:
    case 0n:
      w
    case 1n+j:
      half(n, c, sars(n, c, j, w))

def sars_top(+n: Nat, +c: Bool, k: Nat, +w: Word(1n+n), e: {Bits.top(n, w) == c : Bool}) -> {Bits.top(n, sars(n, c, k, w)) == c : Bool}:
  match k:
    case 0n:
      e
    case 1n+j:
      half_top(n, c, sars(n, c, j, w))

def sars_rank(+n: Nat, +c: Bool, k: Nat, +w: Word(1n+n), +e: {Bits.top(n, w) == c : Bool}) ->
  {Laws.signed_rank(n, sars(n, c, k, w)) == Laws.floor_rank(Laws.signed_rank(n, w), L.pow2(n), L.pow2(k)) : Nat}:
  match k:
    case 0n:
      floor_zero(Laws.signed_rank(n, w), L.pow2(n))
    case 1n+ +j:
      +r = Laws.signed_rank(n, w)
      +h = L.pow2(n)
      +u = sars(n, c, j, w)
      Equal.trans(Nat, Laws.signed_rank(n, half(n, c, u)), Nat.div(Nat.add(h, Laws.signed_rank(n, u)), 2n),
        Laws.floor_rank(r, h, Nat.double(L.pow2(j))), half_at(n, c, u, sars_top(n, c, j, w, e)),
        (%Equal.sym(Nat, Laws.signed_rank(n, u), Laws.floor_rank(r, h, L.pow2(j)), sars_rank(n, c, j, w, e)) :
          {Nat.div(Nat.add(h, _), 2n) == Laws.floor_rank(r, h, Nat.double(L.pow2(j))) : Nat}
          floor_out(r, h, L.pow2(j), Nar.pow2_pos(j))))

def not_pad(n: Nat, +c: Bool, w: Word(n)) -> {Word.not(1n+n, A.pad(n, c, w)) == A.pad(n, Bool.not(c), Word.not(n, w)) : Word(1n+n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{+h, +t}:
      A.con(1n+p, Bool.not(h), Word.not(1n+p, A.pad(p, c, t)), A.pad(p, Bool.not(c), Word.not(p, t)), not_pad(p, c, t))

def not_half(+n: Nat, w: Word(1n+n)) -> {Word.not(1n+n, half(n, False{}, w)) == half(n, True{}, Word.not(1n+n, w)) : Word(1n+n)}:
  match w:
    case WCon{b, +t}:
      not_pad(n, False{}, t)

def not_not(n: Nat, w: Word(n)) -> {Word.not(n, Word.not(n, w)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{False{}, +t}:
      A.con(p, False{}, Word.not(p, Word.not(p, t)), t, not_not(p, t))
    case 1n+ +p WCon{True{}, +t}:
      A.con(p, True{}, Word.not(p, Word.not(p, t)), t, not_not(p, t))

def not_sars(+n: Nat, k: Nat, +w: Word(1n+n)) ->
  {Word.not(1n+n, sars(n, False{}, k, w)) == sars(n, True{}, k, Word.not(1n+n, w)) : Word(1n+n)}:
  match k:
    case 0n:
      {==}
    case 1n+ +j:
      %not_sars(n, j, w) : {Word.not(1n+n, half(n, False{}, sars(n, False{}, j, w))) == half(n, True{}, _) : Word(1n+n)}
      not_half(n, sars(n, False{}, j, w))

def ref_shrn(k: Nat, +w: Word(32n)) -> {U32.shrn(U32{w}, k) == U32{sars(31n, False{}, k, w)} : U32}:
  match k:
    case 0n:
      {==}
    case 1n+ +j:
      %Equal.sym(U32, U32.shrn(U32{w}, j), U32{sars(31n, False{}, j, w)}, ref_shrn(j, w)) :
        {U32.shr(_) == U32{half(31n, False{}, sars(31n, False{}, j, w))} : U32}
      Equal.cong(Word(32n), U32, v => U32{v}, Word.shr(32n, sars(31n, False{}, j, w)), half(31n, False{}, sars(31n, False{}, j, w)),
        shr_half(31n, sars(31n, False{}, j, w)))

def ref_sar(c: Bool, +k: Nat, +w: Word(32n)) -> {Int.S32.shr.if(c, U32{w}, k) == U32{sars(31n, c, k, w)} : U32}:
  match c:
    case False{}:
      ref_shrn(k, w)
    case True{}:
      %Equal.sym(U32, U32.shrn(U32{Word.not(32n, w)}, k), U32{sars(31n, False{}, k, Word.not(32n, w))}, ref_shrn(k, Word.not(32n, w))) :
        {U32.not(_) == U32{sars(31n, True{}, k, w)} : U32}
      Equal.cong(Word(32n), U32, v => U32{v}, Word.not(32n, sars(31n, False{}, k, Word.not(32n, w))), sars(31n, True{}, k, w),
        Equal.trans(Word(32n), Word.not(32n, sars(31n, False{}, k, Word.not(32n, w))), sars(31n, True{}, k, Word.not(32n, Word.not(32n, w))),
          sars(31n, True{}, k, w), not_sars(31n, k, Word.not(32n, w)),
          Equal.cong(Word(32n), Word(32n), v => sars(31n, True{}, k, v), Word.not(32n, Word.not(32n, w)), w, not_not(32n, w))))

def sar_value(+c: Bool, +k: Nat, +w: Word(32n)) ->
  {Laws.signed_rank(31n, sars(31n, c, k, w)) == Laws.i32_rank(Int.I32{Int.S32.shr.if(c, U32{w}, k)}) : Nat}:
  %Equal.sym(U32, Int.S32.shr.if(c, U32{w}, k), U32{sars(31n, c, k, w)}, ref_sar(c, k, w)) :
    {Laws.signed_rank(31n, sars(31n, c, k, w)) == Laws.i32_rank(Int.I32{_}) : Nat}
  {==}

def sign_eq(+w: Word(32n)) -> {Bits.top(31n, w) == Int.S32.is_neg(U32{w}) : Bool}:
  Equal.sym(Bool, Int.S32.is_neg(U32{w}), Bits.top(31n, w), S.neg32(w))

def Laws.i32_shr_int(a, k):
  match a:
    case Int.I32{U32{+w}}:
      +c = Int.S32.is_neg(U32{w})
      floor_at(Laws.i32_rank(Int.I32{U32{w}}), Laws.i32_rank(Int.I32.shr(Int.I32{U32{w}}, k)), Laws.signed_rank(31n, w),
        Laws.signed_rank(31n, sars(31n, c, k, w)), L.pow2(31n), L.pow2(k), {==}, sar_value(c, k, w), sars_rank(31n, c, k, w, sign_eq(w)))
