import Base
import ./int.bend as Int
import ./LAWS.bend as Laws
import ./sub-proof.bend as Sub
import ./div-core-proof.bend as Div
import ./mul-proof.bend as Mul
import ./narrow-proof.bend as Nar
import ./sign-proof.bend as S
import ./sign-bit-proof.bend as Bits
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Signed division in sign and magnitude: generic over words of 1+n bits, with
# h = 2^n. A word with sign bit s and low part l has rank (not s)*h + l and
# magnitude l or h - l.

def lt_double(+l: Nat, +h: Nat, hl: N.lt(l, h)) -> N.lt(l, Nat.double(h)):
  N.lt_of_lt_of_le(l, h, Nat.double(h), hl, N.le_double(h))

# rank = (value + h) mod 2h.
def rankmod_core(s: Bool, +h: Nat, +l: Nat, hl: N.lt(l, h)) ->
  {Nat.add(L.scale(Bool.not(s), h), l) == Nat.mod(Nat.add(h, Nat.add(L.scale(s, h), l)), Nat.double(h)) : Nat}:
  match s:
    case False{}:
      Equal.sym(Nat, Nat.mod(Nat.add(h, l), Nat.double(h)), Nat.add(h, l),
        N.mod_eq_of_lt(Nat.add(h, l), Nat.double(h),
          (%N.double_eq_add_sym(h) : N.lt(Nat.add(h, l), _)
            N.add_lt_add_left(l, h, h, hl))))
    case True{}:
      Equal.sym(Nat, Nat.mod(Nat.add(h, Nat.add(h, l)), Nat.double(h)), l,
        (%N.add_assoc(h, h, l) : {Nat.mod(_, Nat.double(h)) == l : Nat}
          %N.double_eq_add(h) : {Nat.mod(Nat.add(_, l), Nat.double(h)) == l : Nat}
          %N.add_mod_left_sym(l, Nat.double(h)) : {_ == l : Nat}
          N.mod_eq_of_lt(l, Nat.double(h), lt_double(l, h, hl))))

def rankmod(+n: Nat, +w: Word(1n+n)) ->
  {Laws.signed_rank(n, w) == Nat.mod(Nat.add(L.pow2(n), Word.to_nat(1n+n, w)), Nat.double(L.pow2(n))) : Nat}:
  +h = L.pow2(n)
  +s = Bits.top(n, w)
  +l = Bits.low(n, w)
  %Equal.sym(Nat, Laws.signed_rank(n, w), Nat.add(L.scale(Bool.not(s), h), l), S.rank_split(n, w)) :
    {_ == Nat.mod(Nat.add(h, Word.to_nat(1n+n, w)), Nat.double(h)) : Nat}
  %Equal.sym(Nat, Word.to_nat(1n+n, w), Nat.add(L.scale(s, h), l), Bits.value_split(n, w)) :
    {Nat.add(L.scale(Bool.not(s), h), l) == Nat.mod(Nat.add(h, _), Nat.double(h)) : Nat}
  rankmod_core(s, h, l, Bits.low_lt(n, w))

def sign_core(s: Bool, +h: Nat, +l: Nat, hl: N.lt(l, h)) -> {Nat.is_lt(Nat.add(L.scale(Bool.not(s), h), l), h) == s : Bool}:
  match s:
    case False{}:
      N.not_lt_of_le(h, Nat.add(h, l), N.le_add_right(h, l))
    case True{}:
      hl

def rank_sign(+n: Nat, +w: Word(1n+n)) -> {Nat.is_lt(Laws.signed_rank(n, w), L.pow2(n)) == Bits.top(n, w) : Bool}:
  %Equal.sym(Nat, Laws.signed_rank(n, w), Nat.add(L.scale(Bool.not(Bits.top(n, w)), L.pow2(n)), Bits.low(n, w)), S.rank_split(n, w)) :
    {Nat.is_lt(_, L.pow2(n)) == Bits.top(n, w) : Bool}
  sign_core(Bits.top(n, w), L.pow2(n), Bits.low(n, w), Bits.low_lt(n, w))

# The magnitude of a word, from its sign bit and low part.
def magof(s: Bool, +h: Nat, +l: Nat) -> Nat:
  Bool.pick(Nat, s, Nat.sub(h, l), l)

def mag_core(s: Bool, +h: Nat, +l: Nat, hl: N.lt(l, h)) ->
  {Laws.mag(Nat.add(L.scale(Bool.not(s), h), l), h) == magof(s, h, l) : Nat}:
  match s:
    case False{}:
      %Equal.sym(Nat, Nat.sub(Nat.add(h, l), h), l, N.add_sub_cancel_left(h, l)) :
        {Nat.add(_, Nat.sub(h, Nat.add(h, l))) == l : Nat}
      %Equal.sym(Nat, Nat.sub(h, Nat.add(h, l)), 0n, N.sub_eq_zero_of_le(h, Nat.add(h, l), N.le_add_right(h, l))) :
        {Nat.add(l, _) == l : Nat}
      N.add_zero(l)
    case True{}:
      %Equal.sym(Nat, Nat.sub(l, h), 0n, N.sub_eq_zero_of_le(l, h, N.le_of_lt(l, h, hl))) :
        {Nat.add(_, Nat.sub(h, l)) == Nat.sub(h, l) : Nat}
      {==}

def mag_le(s: Bool, +h: Nat, +l: Nat, hl: N.lt(l, h)) -> N.le(magof(s, h, l), h):
  match s:
    case False{}:
      N.le_of_lt(l, h, hl)
    case True{}:
      N.sub_le(h, l)

def rank_mag(+n: Nat, +w: Word(1n+n)) ->
  {Laws.mag(Laws.signed_rank(n, w), L.pow2(n)) == magof(Bits.top(n, w), L.pow2(n), Bits.low(n, w)) : Nat}:
  %Equal.sym(Nat, Laws.signed_rank(n, w), Nat.add(L.scale(Bool.not(Bits.top(n, w)), L.pow2(n)), Bits.low(n, w)), S.rank_split(n, w)) :
    {Laws.mag(_, L.pow2(n)) == magof(Bits.top(n, w), L.pow2(n), Bits.low(n, w)) : Nat}
  mag_core(Bits.top(n, w), L.pow2(n), Bits.low(n, w), Bits.low_lt(n, w))

# A word whose sign bit is set has value h + l.
def value_at(s: Bool, +n: Nat, +w: Word(1n+n), es: {Bits.top(n, w) == s : Bool}) ->
  {Word.to_nat(1n+n, w) == Nat.add(L.scale(s, L.pow2(n)), Bits.low(n, w)) : Nat}:
  %es : {Word.to_nat(1n+n, w) == Nat.add(L.scale(_, L.pow2(n)), Bits.low(n, w)) : Nat}
  Bits.value_split(n, w)

def neg_value(+n: Nat, +w: Word(1n+n), es: {Bits.top(n, w) == True{} : Bool}) ->
  {Word.to_nat(1n+n, Word.sub(1n+n, Word.zero(1n+n), w)) == Nat.sub(L.pow2(n), Bits.low(n, w)) : Nat}:
  +h = L.pow2(n)
  +l = Bits.low(n, w)
  +z = Word.zero(1n+n)
  +ew = value_at(True{}, n, w, es)
  +pos : N.lt(Word.to_nat(1n+n, z), Word.to_nat(1n+n, w)) = (
    %Equal.sym(Nat, Word.to_nat(1n+n, z), 0n, L.word_zero_nat(1n+n)) : N.lt(_, Word.to_nat(1n+n, w))
    %Equal.sym(Nat, Word.to_nat(1n+n, w), Nat.add(h, l), ew) : N.lt(0n, _)
    N.lt_of_lt_of_le(0n, h, Nat.add(h, l), Nar.pow2_pos(n), N.le_add_right(h, l))
  )
  Equal.trans(Nat, Word.to_nat(1n+n, Word.sub(1n+n, z, w)),
    Nat.sub(Nat.add(Word.to_nat(1n+n, z), L.pow2(1n+n)), Word.to_nat(1n+n, w)), Nat.sub(h, l),
    L.word_sub_wrap(1n+n, z, w, pos),
    (%Equal.sym(Nat, Word.to_nat(1n+n, z), 0n, L.word_zero_nat(1n+n)) :
      {Nat.sub(Nat.add(_, L.pow2(1n+n)), Word.to_nat(1n+n, w)) == Nat.sub(h, l) : Nat}
      %Equal.sym(Nat, Word.to_nat(1n+n, w), Nat.add(h, l), ew) :
        {Nat.sub(Nat.add(0n, L.pow2(1n+n)), _) == Nat.sub(h, l) : Nat}
      %N.double_eq_add_sym(h) : {Nat.sub(_, Nat.add(h, l)) == Nat.sub(h, l) : Nat}
      N.add_sub_add_left(h, h, l)))

def abs_core(s: Bool, +n: Nat, +w: Word(1n+n), es: {Bits.top(n, w) == s : Bool}) ->
  {Word.to_nat(1n+n, Int.Int.neg_if(1n+n, s, w)) == magof(s, L.pow2(n), Bits.low(n, w)) : Nat}:
  match s:
    case False{}:
      value_at(False{}, n, w, es)
    case True{}:
      neg_value(n, w, es)

# |w| as a word has value mag(rank w).
def abs_value(+n: Nat, +w: Word(1n+n)) ->
  {Word.to_nat(1n+n, Int.Int.abs(1n+n, w)) == Laws.mag(Laws.signed_rank(n, w), L.pow2(n)) : Nat}:
  +m = magof(Bits.top(n, w), L.pow2(n), Bits.low(n, w))
  Equal.trans(Nat, Word.to_nat(1n+n, Int.Int.abs(1n+n, w)), m, Laws.mag(Laws.signed_rank(n, w), L.pow2(n)),
    (%Equal.sym(Bool, Int.Int.msb.go(1n+n, False{}, w), Bits.top(n, w), Bits.msb_top(n, False{}, w)) :
      {Word.to_nat(1n+n, Int.Int.neg_if(1n+n, _, w)) == m : Nat}
      abs_core(Bits.top(n, w), n, w, {==})),
    Equal.sym(Nat, Laws.mag(Laws.signed_rank(n, w), L.pow2(n)), m, rank_mag(n, w)))

def abs_le(+n: Nat, +w: Word(1n+n)) -> N.le(Laws.mag(Laws.signed_rank(n, w), L.pow2(n)), L.pow2(n)):
  %Equal.sym(Nat, Laws.mag(Laws.signed_rank(n, w), L.pow2(n)), magof(Bits.top(n, w), L.pow2(n), Bits.low(n, w)), rank_mag(n, w)) :
    N.le(_, L.pow2(n))
  mag_le(Bits.top(n, w), L.pow2(n), Bits.low(n, w), Bits.low_lt(n, w))

# Negating a magnitude m <= h lands on rank h - m (reduced mod 2h for m = 0).
def neg_core(+h: Nat, m: Nat, hm: N.le(m, h)) ->
  {Nat.mod(Nat.add(h, Laws.wrap_sub(0n, m, Nat.double(h))), Nat.double(h)) == Nat.mod(Nat.sub(h, m), Nat.double(h)) : Nat}:
  match m:
    case 0n:
      Equal.cong(Nat, Nat, v => Nat.mod(v, Nat.double(h)), Nat.add(h, 0n), Nat.sub(h, 0n),
        Equal.trans(Nat, Nat.add(h, 0n), h, Nat.sub(h, 0n), N.add_zero(h), N.sub_zero_sym(h)))
    case 1n+ +k:
      +x = Nat.sub(h, 1n+k)
      %N.double_eq_add_sym(h) : {Nat.mod(Nat.add(h, Nat.sub(_, 1n+k)), Nat.double(h)) == Nat.mod(x, Nat.double(h)) : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.add(h, h), 1n+k), Nat.add(h, x), N.add_sub_assoc(1n+k, h, hm, h)) :
        {Nat.mod(Nat.add(h, _), Nat.double(h)) == Nat.mod(x, Nat.double(h)) : Nat}
      %N.add_assoc(h, h, x) : {Nat.mod(_, Nat.double(h)) == Nat.mod(x, Nat.double(h)) : Nat}
      %N.double_eq_add(h) : {Nat.mod(Nat.add(_, x), Nat.double(h)) == Nat.mod(x, Nat.double(h)) : Nat}
      N.add_mod_left(x, Nat.double(h))

def negif_rank(c: Bool, +n: Nat, +w: Word(1n+n), hm: N.le(Word.to_nat(1n+n, w), L.pow2(n))) ->
  {Laws.signed_rank(n, Int.Int.neg_if(1n+n, c, w)) ==
    Nat.mod(Laws.mag_rank(c, Word.to_nat(1n+n, w), L.pow2(n)), Nat.double(L.pow2(n))) : Nat}:
  match c:
    case False{}:
      rankmod(n, w)
    case True{}:
      +h = L.pow2(n)
      +z = Word.zero(1n+n)
      +v = Word.sub(1n+n, z, w)
      +m = Word.to_nat(1n+n, w)
      Equal.trans(Nat, Laws.signed_rank(n, v), Nat.mod(Nat.add(h, Word.to_nat(1n+n, v)), Nat.double(h)),
        Nat.mod(Nat.sub(h, m), Nat.double(h)), rankmod(n, v),
        (%Equal.sym(Nat, Word.to_nat(1n+n, v), Laws.wrap_sub(Word.to_nat(1n+n, z), m, L.pow2(1n+n)), Sub.word_sub_residue(1n+n, z, w)) :
          {Nat.mod(Nat.add(h, _), Nat.double(h)) == Nat.mod(Nat.sub(h, m), Nat.double(h)) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+n, z), 0n, L.word_zero_nat(1n+n)) :
            {Nat.mod(Nat.add(h, Laws.wrap_sub(_, m, L.pow2(1n+n))), Nat.double(h)) == Nat.mod(Nat.sub(h, m), Nat.double(h)) : Nat}
          neg_core(h, m, hm)))

# A rank is its own sign and magnitude.
def rank_mag_core(s: Bool, +h: Nat, +l: Nat, +hl: N.lt(l, h)) ->
  {Nat.add(L.scale(Bool.not(s), h), l) == Nat.mod(Laws.mag_rank(s, magof(s, h, l), h), Nat.double(h)) : Nat}:
  match s:
    case False{}:
      Equal.sym(Nat, Nat.mod(Nat.add(h, l), Nat.double(h)), Nat.add(h, l),
        N.mod_eq_of_lt(Nat.add(h, l), Nat.double(h),
          (%N.double_eq_add_sym(h) : N.lt(Nat.add(h, l), _)
            N.add_lt_add_left(l, h, h, hl))))
    case True{}:
      %Equal.sym(Nat, Nat.sub(h, Nat.sub(h, l)), l, N.sub_sub_self(h, l, N.le_of_lt(l, h, hl))) :
        {l == Nat.mod(_, Nat.double(h)) : Nat}
      Equal.sym(Nat, Nat.mod(l, Nat.double(h)), l, N.mod_eq_of_lt(l, Nat.double(h), lt_double(l, h, hl)))

def rank_self(+n: Nat, +w: Word(1n+n)) ->
  {Laws.signed_rank(n, w) == Nat.mod(Laws.mag_rank(Bits.top(n, w), magof(Bits.top(n, w), L.pow2(n), Bits.low(n, w)), L.pow2(n)),
    Nat.double(L.pow2(n))) : Nat}:
  %Equal.sym(Nat, Laws.signed_rank(n, w), Nat.add(L.scale(Bool.not(Bits.top(n, w)), L.pow2(n)), Bits.low(n, w)), S.rank_split(n, w)) :
    {_ == Nat.mod(Laws.mag_rank(Bits.top(n, w), magof(Bits.top(n, w), L.pow2(n), Bits.low(n, w)), L.pow2(n)), Nat.double(L.pow2(n))) : Nat}
  rank_mag_core(Bits.top(n, w), L.pow2(n), Bits.low(n, w), Bits.low_lt(n, w))

def self_rank(+n: Nat, +x: Word(1n+n)) ->
  {Laws.signed_rank(n, x) == Nat.mod(Laws.mag_rank(Nat.is_lt(Laws.signed_rank(n, x), L.pow2(n)),
    Laws.mag(Laws.signed_rank(n, x), L.pow2(n)), L.pow2(n)), Nat.double(L.pow2(n))) : Nat}:
  +h = L.pow2(n)
  +rx = Laws.signed_rank(n, x)
  %Equal.sym(Bool, Nat.is_lt(rx, h), Bits.top(n, x), rank_sign(n, x)) :
    {rx == Nat.mod(Laws.mag_rank(_, Laws.mag(rx, h), h), Nat.double(h)) : Nat}
  %Equal.sym(Nat, Laws.mag(rx, h), magof(Bits.top(n, x), h, Bits.low(n, x)), rank_mag(n, x)) :
    {rx == Nat.mod(Laws.mag_rank(Bits.top(n, x), _, h), Nat.double(h)) : Nat}
  rank_self(n, x)

# Division by zero.
def zero_q(s: Bool, +h: Nat) -> {Nat.mod(Laws.mag_rank(s, 0n, h), Nat.double(h)) == Nat.mod(Nat.add(h, 0n), Nat.double(h)) : Nat}:
  match s:
    case False{}:
      {==}
    case True{}:
      Equal.cong(Nat, Nat, v => Nat.mod(v, Nat.double(h)), Nat.sub(h, 0n), Nat.add(h, 0n),
        Equal.trans(Nat, Nat.sub(h, 0n), h, Nat.add(h, 0n), N.sub_zero(h), N.add_zero_sym(h)))

def lt_self_double(+h: Nat, hp: N.lt(0n, h)) -> N.lt(h, Nat.double(h)):
  %N.double_eq_add_sym(h) : N.lt(h, _)
  %N.add_zero(h) : N.lt(_, Nat.add(h, h))
  N.add_lt_add_left(0n, h, h, hp)

def zero_mag(+n: Nat, +y: Word(1n+n), ey: {Word.to_nat(1n+n, y) == 0n : Nat}) ->
  {Laws.mag(Laws.signed_rank(n, y), L.pow2(n)) == 0n : Nat}:
  +h = L.pow2(n)
  +er : {Laws.signed_rank(n, y) == h : Nat} = Equal.trans(Nat, Laws.signed_rank(n, y),
    Nat.mod(Nat.add(h, Word.to_nat(1n+n, y)), Nat.double(h)), h, rankmod(n, y),
    (%Equal.sym(Nat, Word.to_nat(1n+n, y), 0n, ey) : {Nat.mod(Nat.add(h, _), Nat.double(h)) == h : Nat}
      %N.add_zero_sym(h) : {Nat.mod(_, Nat.double(h)) == h : Nat}
      N.mod_eq_of_lt(h, Nat.double(h), lt_self_double(h, Nar.pow2_pos(n)))))
  %Equal.sym(Nat, Laws.signed_rank(n, y), h, er) : {Laws.mag(_, h) == 0n : Nat}
  %N.sub_self_sym(h) : {Nat.add(_, _) == 0n : Nat}
  {==}

def quot_zero(+rx: Nat, +ry: Nat, +h: Nat, e0: {Laws.mag(ry, h) == 0n : Nat}) ->
  {Laws.quot_rank(rx, ry, h) == Nat.mod(Nat.add(h, 0n), Nat.double(h)) : Nat}:
  %Equal.sym(Nat, Laws.mag(ry, h), 0n, e0) :
    {Nat.mod(Laws.mag_rank(Bool.xor(Nat.is_lt(rx, h), Nat.is_lt(ry, h)), Nat.div(Laws.mag(rx, h), _), h), Nat.double(h)) ==
      Nat.mod(Nat.add(h, 0n), Nat.double(h)) : Nat}
  zero_q(Bool.xor(Nat.is_lt(rx, h), Nat.is_lt(ry, h)), h)

def rem_zero(+rx: Nat, +ry: Nat, +h: Nat, e0: {Laws.mag(ry, h) == 0n : Nat}) ->
  {Laws.rem_rank(rx, ry, h) == Nat.mod(Laws.mag_rank(Nat.is_lt(rx, h), Laws.mag(rx, h), h), Nat.double(h)) : Nat}:
  %Equal.sym(Nat, Laws.mag(ry, h), 0n, e0) :
    {Nat.mod(Laws.mag_rank(Nat.is_lt(rx, h), Nat.mod(Laws.mag(rx, h), _), h), Nat.double(h)) ==
      Nat.mod(Laws.mag_rank(Nat.is_lt(rx, h), Laws.mag(rx, h), h), Nat.double(h)) : Nat}
  {==}

# A nonzero divisor has a positive magnitude.
def abs_pos(s: Bool, +h: Nat, +l: Nat, hl: N.lt(l, h), ez: {Nat.is_eq(Nat.add(L.scale(s, h), l), 0n) == False{} : Bool}) ->
  N.lt(0n, magof(s, h, l)):
  match s:
    case False{}:
      Div.nonzero(l, ez)
    case True{}:
      N.sub_pos_of_lt(l, h, hl)

def abs_y_pos(+n: Nat, +y: Word(1n+n), ez: {Nat.is_eq(Word.to_nat(1n+n, y), 0n) == False{} : Bool}) ->
  N.lt(0n, Word.to_nat(1n+n, Int.Int.abs(1n+n, y))):
  +h = L.pow2(n)
  %Equal.sym(Nat, Word.to_nat(1n+n, Int.Int.abs(1n+n, y)), Laws.mag(Laws.signed_rank(n, y), h), abs_value(n, y)) : N.lt(0n, _)
  %Equal.sym(Nat, Laws.mag(Laws.signed_rank(n, y), h), magof(Bits.top(n, y), h, Bits.low(n, y)), rank_mag(n, y)) : N.lt(0n, _)
  abs_pos(Bits.top(n, y), h, Bits.low(n, y), Bits.low_lt(n, y),
    (%Bits.value_split(n, y) : {Nat.is_eq(_, 0n) == False{} : Bool}
      ez))

# Fix the signs of an unsigned quotient and remainder.
def fix_case(+n: Nat, +na: Bool, nb: Bool, qr: Word(1n+n) & Word(1n+n), +a: Nat, +b: Nat,
  eq: {Word.to_nat(1n+n, Int.Int.fst(1n+n, qr)) == Nat.div(a, b) : Nat} &
    {Word.to_nat(1n+n, Int.Int.snd(1n+n, qr)) == Nat.mod(a, b) : Nat},
  +ha: N.le(a, L.pow2(n))) ->
  {Laws.signed_rank(n, Int.Int.fst(1n+n, Int.Int.sdivmod.fix(1n+n, na, nb, qr))) ==
    Nat.mod(Laws.mag_rank(Bool.xor(na, nb), Nat.div(a, b), L.pow2(n)), Nat.double(L.pow2(n))) : Nat} &
  {Laws.signed_rank(n, Int.Int.snd(1n+n, Int.Int.sdivmod.fix(1n+n, na, nb, qr))) ==
    Nat.mod(Laws.mag_rank(na, Nat.mod(a, b), L.pow2(n)), Nat.double(L.pow2(n))) : Nat}:
  (+q, +r) = qr
  (+eq1, +eq2) = eq
  +h = L.pow2(n)
  +c = Bool.xor(na, nb)
  ((%eq1 :
      {Laws.signed_rank(n, Int.Int.neg_if(1n+n, c, q)) == Nat.mod(Laws.mag_rank(c, _, h), Nat.double(h)) : Nat}
      negif_rank(c, n, q,
        (%Equal.sym(Nat, Word.to_nat(1n+n, q), Nat.div(a, b), eq1) : N.le(_, h)
          N.le_trans(Nat.div(a, b), a, h, N.div_le_self(a, b), ha)))),
    (%eq2 :
      {Laws.signed_rank(n, Int.Int.neg_if(1n+n, na, r)) == Nat.mod(Laws.mag_rank(na, _, h), Nat.double(h)) : Nat}
      negif_rank(na, n, r,
        (%Equal.sym(Nat, Word.to_nat(1n+n, r), Nat.mod(a, b), eq2) : N.le(_, h)
          N.le_trans(Nat.mod(a, b), a, h, N.mod_le(a, b), ha)))))

# Restate quotient and remainder ranks through the sign and magnitude facts.
def dm_move(+l1: Nat, +l2: Nat, +s1: Bool, +s2: Bool, +t1: Bool, +t2: Bool,
  +a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, +h: Nat,
  es: {s2 == s1 : Bool}, et: {t2 == t1 : Bool}, ea: {a2 == a1 : Nat}, eb: {b2 == b1 : Nat},
  fc: {l1 == Nat.mod(Laws.mag_rank(Bool.xor(s2, t2), Nat.div(a2, b2), h), Nat.double(h)) : Nat} &
    {l2 == Nat.mod(Laws.mag_rank(s2, Nat.mod(a2, b2), h), Nat.double(h)) : Nat}) ->
  {l1 == Nat.mod(Laws.mag_rank(Bool.xor(s1, t1), Nat.div(a1, b1), h), Nat.double(h)) : Nat} &
  {l2 == Nat.mod(Laws.mag_rank(s1, Nat.mod(a1, b1), h), Nat.double(h)) : Nat}:
  %es : {l1 == Nat.mod(Laws.mag_rank(Bool.xor(_, t1), Nat.div(a1, b1), h), Nat.double(h)) : Nat} &
    {l2 == Nat.mod(Laws.mag_rank(_, Nat.mod(a1, b1), h), Nat.double(h)) : Nat}
  %et : {l1 == Nat.mod(Laws.mag_rank(Bool.xor(s2, _), Nat.div(a1, b1), h), Nat.double(h)) : Nat} &
    {l2 == Nat.mod(Laws.mag_rank(s2, Nat.mod(a1, b1), h), Nat.double(h)) : Nat}
  %ea : {l1 == Nat.mod(Laws.mag_rank(Bool.xor(s2, t2), Nat.div(_, b1), h), Nat.double(h)) : Nat} &
    {l2 == Nat.mod(Laws.mag_rank(s2, Nat.mod(_, b1), h), Nat.double(h)) : Nat}
  %eb : {l1 == Nat.mod(Laws.mag_rank(Bool.xor(s2, t2), Nat.div(a2, _), h), Nat.double(h)) : Nat} &
    {l2 == Nat.mod(Laws.mag_rank(s2, Nat.mod(a2, _), h), Nat.double(h)) : Nat}
  fc

def sign_msb(+n: Nat, +x: Word(1n+n)) -> {Int.Int.msb(1n+n, x) == Nat.is_lt(Laws.signed_rank(n, x), L.pow2(n)) : Bool}:
  Equal.trans(Bool, Int.Int.msb(1n+n, x), Bits.top(n, x), Nat.is_lt(Laws.signed_rank(n, x), L.pow2(n)),
    Bits.msb_top(n, False{}, x), Equal.sym(Bool, Nat.is_lt(Laws.signed_rank(n, x), L.pow2(n)), Bits.top(n, x), rank_sign(n, x)))

def dm_case(z: Bool, +n: Nat, +x: Word(1n+n), +y: Word(1n+n),
  ez: {z == Nat.is_eq(Word.to_nat(1n+n, y), 0n) : Bool}) ->
  {Laws.signed_rank(n, Int.Int.fst(1n+n, Int.Int.divmod.if(z, True{}, 1n+n, x, y))) ==
    Laws.quot_rank(Laws.signed_rank(n, x), Laws.signed_rank(n, y), L.pow2(n)) : Nat} &
  {Laws.signed_rank(n, Int.Int.snd(1n+n, Int.Int.divmod.if(z, True{}, 1n+n, x, y))) ==
    Laws.rem_rank(Laws.signed_rank(n, x), Laws.signed_rank(n, y), L.pow2(n)) : Nat}:
  match z:
    case True{}:
      +h = L.pow2(n)
      +rx = Laws.signed_rank(n, x)
      +ry = Laws.signed_rank(n, y)
      +ey = N.eq_of_is_eq(Word.to_nat(1n+n, y), 0n, Equal.sym(Bool, True{}, Nat.is_eq(Word.to_nat(1n+n, y), 0n), ez))
      +e0 = zero_mag(n, y, ey)
      (Equal.trans(Nat, Laws.signed_rank(n, Word.zero(1n+n)), Nat.mod(Nat.add(h, 0n), Nat.double(h)), Laws.quot_rank(rx, ry, h),
          (%L.word_zero_nat(1n+n) : {Laws.signed_rank(n, Word.zero(1n+n)) == Nat.mod(Nat.add(h, _), Nat.double(h)) : Nat}
            rankmod(n, Word.zero(1n+n))),
          Equal.sym(Nat, Laws.quot_rank(rx, ry, h), Nat.mod(Nat.add(h, 0n), Nat.double(h)), quot_zero(rx, ry, h, e0))),
        Equal.trans(Nat, rx, Nat.mod(Laws.mag_rank(Nat.is_lt(rx, h), Laws.mag(rx, h), h), Nat.double(h)), Laws.rem_rank(rx, ry, h),
          self_rank(n, x),
          Equal.sym(Nat, Laws.rem_rank(rx, ry, h), Nat.mod(Laws.mag_rank(Nat.is_lt(rx, h), Laws.mag(rx, h), h), Nat.double(h)),
            rem_zero(rx, ry, h, e0))))
    case False{}:
      +h = L.pow2(n)
      +rx = Laws.signed_rank(n, x)
      +ry = Laws.signed_rank(n, y)
      +ax = Int.Int.abs(1n+n, x)
      +ay = Int.Int.abs(1n+n, y)
      +pos = abs_y_pos(n, y, Equal.sym(Bool, False{}, Nat.is_eq(Word.to_nat(1n+n, y), 0n), ez))
      +ha : N.le(Word.to_nat(1n+n, ax), h) = (
        %Equal.sym(Nat, Word.to_nat(1n+n, ax), Laws.mag(rx, h), abs_value(n, x)) : N.le(_, h)
        abs_le(n, x)
      )
      dm_move(Laws.signed_rank(n, Int.Int.fst(1n+n, Int.Int.sdivmod.fix(1n+n, Int.Int.msb(1n+n, x), Int.Int.msb(1n+n, y),
          Int.Int.udivmod.go(1n+n, ax, 1n+n, ay)))),
        Laws.signed_rank(n, Int.Int.snd(1n+n, Int.Int.sdivmod.fix(1n+n, Int.Int.msb(1n+n, x), Int.Int.msb(1n+n, y),
          Int.Int.udivmod.go(1n+n, ax, 1n+n, ay)))),
        Nat.is_lt(rx, h), Int.Int.msb(1n+n, x), Nat.is_lt(ry, h), Int.Int.msb(1n+n, y),
        Laws.mag(rx, h), Word.to_nat(1n+n, ax), Laws.mag(ry, h), Word.to_nat(1n+n, ay), h,
        sign_msb(n, x), sign_msb(n, y), abs_value(n, x), abs_value(n, y),
        fix_case(n, Int.Int.msb(1n+n, x), Int.Int.msb(1n+n, y), Int.Int.udivmod.go(1n+n, ax, 1n+n, ay),
          Word.to_nat(1n+n, ax), Word.to_nat(1n+n, ay),
          Div.project(1n+n, ax, ay, Int.Int.udivmod.go(1n+n, ax, 1n+n, ay), pos, Div.div_word(1n+n, 1n+n, ax, ay, pos)), ha))

def wdivmod(+n: Nat, +x: Word(1n+n), +y: Word(1n+n)) ->
  {Laws.signed_rank(n, Int.Int.div(1n+n, True{}, x, y)) ==
    Laws.quot_rank(Laws.signed_rank(n, x), Laws.signed_rank(n, y), L.pow2(n)) : Nat} &
  {Laws.signed_rank(n, Int.Int.mod(1n+n, True{}, x, y)) ==
    Laws.rem_rank(Laws.signed_rank(n, x), Laws.signed_rank(n, y), L.pow2(n)) : Nat}:
  dm_case(Int.Int.is_zero(1n+n, y), n, x, y, Div.word_zero_test(1n+n, y))

def i64_div_go(+x: Word(64n), +y: Word(64n), +h: Nat,
  spec: {Laws.signed_rank(63n, Int.Int.div(1n+63n, True{}, x, y)) ==
      Laws.quot_rank(Laws.signed_rank(63n, x), Laws.signed_rank(63n, y), h) : Nat} &
    {Laws.signed_rank(63n, Int.Int.mod(1n+63n, True{}, x, y)) ==
      Laws.rem_rank(Laws.signed_rank(63n, x), Laws.signed_rank(63n, y), h) : Nat}) ->
  {Laws.i64_rank(Int.I64.div(Int.I64{x}, Int.I64{y})) == Laws.quot_rank(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}), h) : Nat} &
  {Laws.i64_rank(Int.I64.mod(Int.I64{x}, Int.I64{y})) == Laws.rem_rank(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}), h) : Nat}:
  spec

def Laws.i64_divmod_int(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      i64_div_go(x, y, L.pow2(63n), wdivmod(63n, x, y))

# I32 runs the same algorithm on U32 operations; these bridges show it equals
# the generic Int core at 32 bits.
def negif32(c: Bool, +w: Word(32n)) -> {Int.S32.neg_if(c, U32{w}) == U32{Int.Int.neg_if(32n, c, w)} : U32}:
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

def neg_msb32(+w: Word(32n)) -> {Int.S32.is_neg(U32{w}) == Int.Int.msb(32n, w) : Bool}:
  Equal.trans(Bool, Int.S32.is_neg(U32{w}), Bits.top(31n, w), Int.Int.msb(32n, w), S.neg32(w),
    Equal.sym(Bool, Int.Int.msb.go(1n+31n, False{}, w), Bits.top(31n, w), Bits.msb_top(31n, False{}, w)))

def abs32(+w: Word(32n)) -> {Int.S32.abs(U32{w}) == U32{Int.Int.abs(32n, w)} : U32}:
  %Equal.sym(Bool, Int.S32.is_neg(U32{w}), Int.Int.msb(32n, w), neg_msb32(w)) :
    {Int.S32.neg_if(_, U32{w}) == U32{Int.Int.neg_if(32n, Int.Int.msb(32n, w), w)} : U32}
  negif32(Int.Int.msb(32n, w), w)

def fix_fst(+na: Bool, nb: Bool, qr: Word(32n) & Word(32n)) ->
  {Int.Int.fst(32n, Int.Int.sdivmod.fix(32n, na, nb, qr)) == Int.Int.neg_if(32n, Bool.xor(na, nb), Int.Int.fst(32n, qr)) : Word(32n)} &
  {Int.Int.snd(32n, Int.Int.sdivmod.fix(32n, na, nb, qr)) == Int.Int.neg_if(32n, na, Int.Int.snd(32n, qr)) : Word(32n)}:
  (q, r) = qr
  ({==}, {==})

def u32_word(+v: U32, +w: Word(32n), e: {U32.to_nat(v) == Word.to_nat(32n, w) : Nat}) -> {v == U32{w} : U32}:
  L.u32_to_nat_inj(v, U32{w}, e)

def s32_nz(+x: Word(32n), +y: Word(32n), +pos: N.lt(0n, Word.to_nat(32n, Int.Int.abs(32n, y))),
  proj: {Word.to_nat(32n, Int.Int.fst(32n, Int.Int.udivmod.go(32n, Int.Int.abs(32n, x), 32n, Int.Int.abs(32n, y)))) ==
      Nat.div(Word.to_nat(32n, Int.Int.abs(32n, x)), Word.to_nat(32n, Int.Int.abs(32n, y))) : Nat} &
    {Word.to_nat(32n, Int.Int.snd(32n, Int.Int.udivmod.go(32n, Int.Int.abs(32n, x), 32n, Int.Int.abs(32n, y)))) ==
      Nat.mod(Word.to_nat(32n, Int.Int.abs(32n, x)), Word.to_nat(32n, Int.Int.abs(32n, y))) : Nat},
  fx: {Int.Int.fst(32n, Int.Int.sdivmod.fix(32n, Int.Int.msb(32n, x), Int.Int.msb(32n, y),
        Int.Int.udivmod.go(32n, Int.Int.abs(32n, x), 32n, Int.Int.abs(32n, y)))) ==
      Int.Int.neg_if(32n, Bool.xor(Int.Int.msb(32n, x), Int.Int.msb(32n, y)),
        Int.Int.fst(32n, Int.Int.udivmod.go(32n, Int.Int.abs(32n, x), 32n, Int.Int.abs(32n, y)))) : Word(32n)} &
    {Int.Int.snd(32n, Int.Int.sdivmod.fix(32n, Int.Int.msb(32n, x), Int.Int.msb(32n, y),
        Int.Int.udivmod.go(32n, Int.Int.abs(32n, x), 32n, Int.Int.abs(32n, y)))) ==
      Int.Int.neg_if(32n, Int.Int.msb(32n, x),
        Int.Int.snd(32n, Int.Int.udivmod.go(32n, Int.Int.abs(32n, x), 32n, Int.Int.abs(32n, y)))) : Word(32n)}) ->
  {Int.S32.fst(Int.S32.divmod.if(False{}, U32{x}, U32{y})) == U32{Int.Int.fst(32n, Int.Int.divmod.if(False{}, True{}, 32n, x, y))} : U32} &
  {Int.S32.snd(Int.S32.divmod.if(False{}, U32{x}, U32{y})) == U32{Int.Int.snd(32n, Int.Int.divmod.if(False{}, True{}, 32n, x, y))} : U32}:
  (+e1, +e2) = proj
  (+f1, +f2) = fx
  +ax = Int.Int.abs(32n, x)
  +ay = Int.Int.abs(32n, y)
  +eq = u32_word(U32.div(U32{ax}, U32{ay}), Int.Int.fst(32n, Int.Int.udivmod.go(32n, ax, 32n, ay)),
    Equal.trans(Nat, U32.to_nat(U32.div(U32{ax}, U32{ay})), Nat.div(Word.to_nat(32n, ax), Word.to_nat(32n, ay)),
      Word.to_nat(32n, Int.Int.fst(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))),
      L.u32_div_nat(U32{ax}, U32{ay}, pos), Equal.sym(Nat, Word.to_nat(32n, Int.Int.fst(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))),
        Nat.div(Word.to_nat(32n, ax), Word.to_nat(32n, ay)), e1)))
  +er = u32_word(U32.mod(U32{ax}, U32{ay}), Int.Int.snd(32n, Int.Int.udivmod.go(32n, ax, 32n, ay)),
    Equal.trans(Nat, U32.to_nat(U32.mod(U32{ax}, U32{ay})), Nat.mod(Word.to_nat(32n, ax), Word.to_nat(32n, ay)),
      Word.to_nat(32n, Int.Int.snd(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))),
      L.u32_mod_nat(U32{ax}, U32{ay}, pos), Equal.sym(Nat, Word.to_nat(32n, Int.Int.snd(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))),
        Nat.mod(Word.to_nat(32n, ax), Word.to_nat(32n, ay)), e2)))
  +sx = Int.Int.msb(32n, x)
  +sy = Int.Int.msb(32n, y)
  %Equal.sym(Bool, Int.S32.is_neg(U32{x}), sx, neg_msb32(x)) :
    {Int.S32.neg_if(Bool.xor(_, Int.S32.is_neg(U32{y})), U32.div(Int.S32.abs(U32{x}), Int.S32.abs(U32{y}))) ==
      U32{Int.Int.fst(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32} &
    {Int.S32.neg_if(_, U32.mod(Int.S32.abs(U32{x}), Int.S32.abs(U32{y}))) ==
      U32{Int.Int.snd(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32}
  %Equal.sym(Bool, Int.S32.is_neg(U32{y}), sy, neg_msb32(y)) :
    {Int.S32.neg_if(Bool.xor(sx, _), U32.div(Int.S32.abs(U32{x}), Int.S32.abs(U32{y}))) ==
      U32{Int.Int.fst(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32} &
    {Int.S32.neg_if(sx, U32.mod(Int.S32.abs(U32{x}), Int.S32.abs(U32{y}))) ==
      U32{Int.Int.snd(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32}
  %Equal.sym(U32, Int.S32.abs(U32{x}), U32{ax}, abs32(x)) :
    {Int.S32.neg_if(Bool.xor(sx, sy), U32.div(_, Int.S32.abs(U32{y}))) ==
      U32{Int.Int.fst(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32} &
    {Int.S32.neg_if(sx, U32.mod(_, Int.S32.abs(U32{y}))) ==
      U32{Int.Int.snd(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32}
  %Equal.sym(U32, Int.S32.abs(U32{y}), U32{ay}, abs32(y)) :
    {Int.S32.neg_if(Bool.xor(sx, sy), U32.div(U32{ax}, _)) ==
      U32{Int.Int.fst(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32} &
    {Int.S32.neg_if(sx, U32.mod(U32{ax}, _)) ==
      U32{Int.Int.snd(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32}
  %Equal.sym(U32, U32.div(U32{ax}, U32{ay}), U32{Int.Int.fst(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))}, eq) :
    {Int.S32.neg_if(Bool.xor(sx, sy), _) ==
      U32{Int.Int.fst(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32} &
    {Int.S32.neg_if(sx, U32.mod(U32{ax}, U32{ay})) ==
      U32{Int.Int.snd(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32}
  %Equal.sym(U32, U32.mod(U32{ax}, U32{ay}), U32{Int.Int.snd(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))}, er) :
    {Int.S32.neg_if(Bool.xor(sx, sy), U32{Int.Int.fst(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))}) ==
      U32{Int.Int.fst(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32} &
    {Int.S32.neg_if(sx, _) ==
      U32{Int.Int.snd(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32}
  %Equal.sym(Word(32n), Int.Int.fst(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay))),
      Int.Int.neg_if(32n, Bool.xor(sx, sy), Int.Int.fst(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))), f1) :
    {Int.S32.neg_if(Bool.xor(sx, sy), U32{Int.Int.fst(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))}) == U32{_} : U32} &
    {Int.S32.neg_if(sx, U32{Int.Int.snd(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))}) ==
      U32{Int.Int.snd(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32}
  %Equal.sym(Word(32n), Int.Int.snd(32n, Int.Int.sdivmod.fix(32n, sx, sy, Int.Int.udivmod.go(32n, ax, 32n, ay))),
      Int.Int.neg_if(32n, sx, Int.Int.snd(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))), f2) :
    {Int.S32.neg_if(Bool.xor(sx, sy), U32{Int.Int.fst(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))}) ==
      U32{Int.Int.neg_if(32n, Bool.xor(sx, sy), Int.Int.fst(32n, Int.Int.udivmod.go(32n, ax, 32n, ay)))} : U32} &
    {Int.S32.neg_if(sx, U32{Int.Int.snd(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))}) == U32{_} : U32}
  (negif32(Bool.xor(sx, sy), Int.Int.fst(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))),
    negif32(sx, Int.Int.snd(32n, Int.Int.udivmod.go(32n, ax, 32n, ay))))

def s32_case(z: Bool, +x: Word(32n), +y: Word(32n), ez: {z == Nat.is_eq(Word.to_nat(32n, y), 0n) : Bool}) ->
  {Int.S32.fst(Int.S32.divmod.if(z, U32{x}, U32{y})) == U32{Int.Int.fst(32n, Int.Int.divmod.if(z, True{}, 32n, x, y))} : U32} &
  {Int.S32.snd(Int.S32.divmod.if(z, U32{x}, U32{y})) == U32{Int.Int.snd(32n, Int.Int.divmod.if(z, True{}, 32n, x, y))} : U32}:
  match z:
    case True{}:
      ({==}, {==})
    case False{}:
      +ax = Int.Int.abs(32n, x)
      +ay = Int.Int.abs(32n, y)
      +pos = abs_y_pos(31n, y, Equal.sym(Bool, False{}, Nat.is_eq(Word.to_nat(32n, y), 0n), ez))
      s32_nz(x, y, pos, Div.project(32n, ax, ay, Int.Int.udivmod.go(32n, ax, 32n, ay), pos, Div.div_word(32n, 32n, ax, ay, pos)),
        fix_fst(Int.Int.msb(32n, x), Int.Int.msb(32n, y), Int.Int.udivmod.go(32n, ax, 32n, ay)))

def s32_div(+x: Word(32n), +y: Word(32n)) ->
  {Int.S32.div(U32{x}, U32{y}) == U32{Int.Int.div(32n, True{}, x, y)} : U32} &
  {Int.S32.mod(U32{x}, U32{y}) == U32{Int.Int.mod(32n, True{}, x, y)} : U32}:
  s32_case(Int.Int.is_zero(32n, y), x, y, Div.word_zero_test(32n, y))

def i32_div_go(+x: Word(32n), +y: Word(32n), +h: Nat,
  bridge: {Int.S32.div(U32{x}, U32{y}) == U32{Int.Int.div(32n, True{}, x, y)} : U32} &
    {Int.S32.mod(U32{x}, U32{y}) == U32{Int.Int.mod(32n, True{}, x, y)} : U32},
  spec: {Laws.signed_rank(31n, Int.Int.div(1n+31n, True{}, x, y)) ==
      Laws.quot_rank(Laws.signed_rank(31n, x), Laws.signed_rank(31n, y), h) : Nat} &
    {Laws.signed_rank(31n, Int.Int.mod(1n+31n, True{}, x, y)) ==
      Laws.rem_rank(Laws.signed_rank(31n, x), Laws.signed_rank(31n, y), h) : Nat}) ->
  {Laws.i32_rank(Int.I32.div(Int.I32{U32{x}}, Int.I32{U32{y}})) ==
    Laws.quot_rank(Laws.i32_rank(Int.I32{U32{x}}), Laws.i32_rank(Int.I32{U32{y}}), h) : Nat} &
  {Laws.i32_rank(Int.I32.mod(Int.I32{U32{x}}, Int.I32{U32{y}})) ==
    Laws.rem_rank(Laws.i32_rank(Int.I32{U32{x}}), Laws.i32_rank(Int.I32{U32{y}}), h) : Nat}:
  (bd, bm) = bridge
  %Equal.sym(U32, Int.S32.div(U32{x}, U32{y}), U32{Int.Int.div(32n, True{}, x, y)}, bd) :
    {Laws.i32_rank(Int.I32{_}) == Laws.quot_rank(Laws.i32_rank(Int.I32{U32{x}}), Laws.i32_rank(Int.I32{U32{y}}), h) : Nat} &
    {Laws.i32_rank(Int.I32.mod(Int.I32{U32{x}}, Int.I32{U32{y}})) ==
      Laws.rem_rank(Laws.i32_rank(Int.I32{U32{x}}), Laws.i32_rank(Int.I32{U32{y}}), h) : Nat}
  %Equal.sym(U32, Int.S32.mod(U32{x}, U32{y}), U32{Int.Int.mod(32n, True{}, x, y)}, bm) :
    {Laws.i32_rank(Int.I32{U32{Int.Int.div(32n, True{}, x, y)}}) ==
      Laws.quot_rank(Laws.i32_rank(Int.I32{U32{x}}), Laws.i32_rank(Int.I32{U32{y}}), h) : Nat} &
    {Laws.i32_rank(Int.I32{_}) == Laws.rem_rank(Laws.i32_rank(Int.I32{U32{x}}), Laws.i32_rank(Int.I32{U32{y}}), h) : Nat}
  spec

def Laws.i32_divmod_int(a, b):
  match a b:
    case Int.I32{U32{+x}} Int.I32{U32{+y}}:
      i32_div_go(x, y, L.pow2(31n), s32_div(x, y), wdivmod(31n, x, y))

# Checked division fails on a zero divisor, and otherwise exactly for MIN / -1:
# the one quotient whose magnitude reaches h with a positive sign.
def disc(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def clash(e: {False{} == True{} : Bool}) -> Empty:
  %e : disc(_)
  Unit{}

def not_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, clash(h))

def ne_of_lt(+a: Nat, +b: Nat, +h: N.lt(a, b)) -> {Nat.is_eq(a, b) == False{} : Bool}:
  +c : {True{} == Bool.and(True{}, Bool.not(Nat.is_eq(a, b))) : Bool} = (
    %N.le_of_lt(a, b, h) : {True{} == Bool.and(_, Bool.not(Nat.is_eq(a, b))) : Bool}
    %h : {_ == Bool.and(Nat.is_le(a, b), Bool.not(Nat.is_eq(a, b))) : Bool}
    N.lt_iff_le_and_ne(a, b)
  )
  not_true(Nat.is_eq(a, b), Equal.sym(Bool, True{}, Bool.not(Nat.is_eq(a, b)), c))

def and_false(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def and_true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# A quotient of p <= h by b >= 1 reaches h only for p = h and b = 1.
def quot_out(+h: Nat, +p: Nat, b: Nat, hp: N.le(p, h), hb: N.lt(0n, b), hh: N.lt(0n, h)) ->
  {Nat.is_le(h, Nat.div(p, b)) == Bool.and(Nat.is_eq(p, h), Nat.is_eq(b, 1n)) : Bool}:
  match b:
    case 0n:
      Empty.absurd({Nat.is_le(h, Nat.div(p, 0n)) == Bool.and(Nat.is_eq(p, h), Nat.is_eq(0n, 1n)) : Bool}, N.lt_irrefl(0n)(hb))
    case 1n+c:
      match c:
        case 0n:
          %N.div_one_sym(p) : {Nat.is_le(h, _) == Bool.and(Nat.is_eq(p, h), True{}) : Bool}
          %Equal.sym(Bool, Bool.and(Nat.is_eq(p, h), True{}), Nat.is_eq(p, h), and_true(Nat.is_eq(p, h))) :
            {Nat.is_le(h, p) == _ : Bool}
          %N.le_iff_lt_or_eq_sym(h, p) : {_ == Nat.is_eq(p, h) : Bool}
          %Equal.sym(Bool, Nat.is_lt(h, p), False{}, N.not_lt_of_le(p, h, hp)) : {Bool.or(_, Nat.is_eq(h, p)) == Nat.is_eq(p, h) : Bool}
          N.is_eq_comm(h, p)
        case 1n+ +d:
          +m = Nat.mul(h, 1n+(1n+d))
          +pos : N.lt(0n, Nat.mul(h, 1n+d)) =
            N.lt_of_lt_of_le(0n, h, Nat.mul(h, 1n+d), hh, N.le_mul_of_pos_right(h, d))
          +big : N.lt(h, m) = (
            %N.mul_succ_sym(h, 1n+d) : N.lt(h, _)
            N.add_lt_add_right(0n, Nat.mul(h, 1n+d), h, pos)
          )
          %Equal.sym(Bool, Bool.and(Nat.is_eq(p, h), False{}), False{}, and_false(Nat.is_eq(p, h))) :
            {Nat.is_le(h, Nat.div(p, 1n+(1n+d))) == _ : Bool}
          %N.le_div_iff_mul_le_sym(h, p, 1n+d) : {_ == False{} : Bool}
          N.not_le_of_lt(p, m, N.lt_of_le_of_lt(p, h, m, hp, big))

def sub_eq_h(+h: Nat, +l: Nat, hl: N.le(l, h)) -> {Nat.is_eq(Nat.sub(h, l), h) == Nat.is_eq(l, 0n) : Bool}:
  Equal.trans(Bool, Nat.is_eq(Nat.sub(h, l), h), Nat.is_eq(Nat.add(Nat.sub(h, l), l), Nat.add(h, l)), Nat.is_eq(l, 0n),
    N.add_right_cancel_iff(Nat.sub(h, l), h, l),
    (%Equal.sym(Nat, Nat.add(Nat.sub(h, l), l), h, N.sub_add_cancel(h, l, hl)) :
      {Nat.is_eq(_, Nat.add(h, l)) == Nat.is_eq(l, 0n) : Bool}
      %N.add_zero(h) : {Nat.is_eq(_, Nat.add(h, l)) == Nat.is_eq(l, 0n) : Bool}
      %N.add_left_cancel_iff(h, 0n, l) : {_ == Nat.is_eq(l, 0n) : Bool}
      N.is_eq_comm(0n, l)))

def sub_eq_1(+h: Nat, +l: Nat, hl: N.le(l, h)) -> {Nat.is_eq(Nat.sub(h, l), 1n) == Nat.is_eq(1n+l, h) : Bool}:
  Equal.trans(Bool, Nat.is_eq(Nat.sub(h, l), 1n), Nat.is_eq(Nat.add(Nat.sub(h, l), l), Nat.add(1n, l)), Nat.is_eq(1n+l, h),
    N.add_right_cancel_iff(Nat.sub(h, l), 1n, l),
    (%Equal.sym(Nat, Nat.add(Nat.sub(h, l), l), h, N.sub_add_cancel(h, l, hl)) :
      {Nat.is_eq(_, Nat.add(1n, l)) == Nat.is_eq(1n+l, h) : Bool}
      N.is_eq_comm(h, 1n+l)))

def min_eq(+h: Nat, +l: Nat) -> {Nat.is_eq(Nat.add(h, l), h) == Nat.is_eq(l, 0n) : Bool}:
  %N.add_zero(h) : {Nat.is_eq(Nat.add(h, l), _) == Nat.is_eq(l, 0n) : Bool}
  N.add_left_cancel_iff_sym(h, l, 0n)

def ones_eq(+h: Nat, +l: Nat, +o: Nat, eo: {1n+o == Nat.double(h) : Nat}) ->
  {Nat.is_eq(Nat.add(h, l), o) == Nat.is_eq(1n+l, h) : Bool}:
  +e : {Nat.is_eq(1n+Nat.add(h, l), 1n+o) == Nat.is_eq(1n+l, h) : Bool} = (
    %Equal.sym(Nat, 1n+o, Nat.double(h), eo) : {Nat.is_eq(1n+Nat.add(h, l), _) == Nat.is_eq(1n+l, h) : Bool}
    %N.add_succ(h, l) : {Nat.is_eq(_, Nat.double(h)) == Nat.is_eq(1n+l, h) : Bool}
    %N.double_eq_add_sym(h) : {Nat.is_eq(Nat.add(h, 1n+l), _) == Nat.is_eq(1n+l, h) : Bool}
    N.add_left_cancel_iff_sym(h, 1n+l, h)
  )
  e

def ones_ge(+h: Nat, +o: Nat, eo: {1n+o == Nat.double(h) : Nat}, hh: N.lt(0n, h)) -> N.le(h, o):
  N.le_of_lt_succ(h, o,
    (%Equal.sym(Nat, 1n+o, Nat.double(h), eo) : N.lt(h, _)
      lt_self_double(h, hh)))

def divov_core(sx: Bool, sy: Bool, +h: Nat, +lx: Nat, +ly: Nat, +o: Nat,
  +hlx: N.lt(lx, h), +hly: N.lt(ly, h), +hh: N.lt(0n, h), +eo: {1n+o == Nat.double(h) : Nat}) ->
  {Bool.or(Nat.is_eq(Nat.add(L.scale(sy, h), ly), 0n),
      Bool.and(Nat.is_eq(Nat.add(L.scale(sx, h), lx), h), Nat.is_eq(Nat.add(L.scale(sy, h), ly), o))) ==
    Bool.or(Nat.is_eq(magof(sy, h, ly), 0n),
      Laws.mag_out(Bool.xor(sx, sy), Nat.div(magof(sx, h, lx), magof(sy, h, ly)), h)) : Bool}:
  match sx sy:
    case False{} False{}:
      +d = Nat.div(lx, ly)
      %Equal.sym(Bool, Nat.is_eq(lx, h), False{}, ne_of_lt(lx, h, hlx)) :
        {Bool.or(Nat.is_eq(ly, 0n), Bool.and(_, Nat.is_eq(ly, o))) == Bool.or(Nat.is_eq(ly, 0n), Nat.is_le(h, d)) : Bool}
      %Equal.sym(Bool, Nat.is_le(h, d), False{}, N.not_le_of_lt(d, h, N.lt_of_le_of_lt(d, lx, h, N.div_le_self(lx, ly), hlx))) :
        {Bool.or(Nat.is_eq(ly, 0n), False{}) == Bool.or(Nat.is_eq(ly, 0n), _) : Bool}
      {==}
    case False{} True{}:
      +b = Nat.sub(h, ly)
      +d = Nat.div(lx, b)
      %Equal.sym(Bool, Nat.is_eq(lx, h), False{}, ne_of_lt(lx, h, hlx)) :
        {Bool.or(Nat.is_eq(Nat.add(h, ly), 0n), Bool.and(_, Nat.is_eq(Nat.add(h, ly), o))) == Bool.or(Nat.is_eq(b, 0n), Nat.is_lt(h, d)) : Bool}
      %Equal.sym(Bool, Nat.is_lt(h, d), False{}, N.not_lt_of_le(d, h, N.le_trans(d, lx, h, N.div_le_self(lx, b), N.le_of_lt(lx, h, hlx)))) :
        {Bool.or(Nat.is_eq(Nat.add(h, ly), 0n), False{}) == Bool.or(Nat.is_eq(b, 0n), _) : Bool}
      %Equal.sym(Bool, Nat.is_eq(Nat.add(h, ly), 0n), False{},
        L.pos_not_zero(Nat.add(h, ly), N.lt_of_lt_of_le(0n, h, Nat.add(h, ly), hh, N.le_add_right(h, ly)))) :
        {Bool.or(_, False{}) == Bool.or(Nat.is_eq(b, 0n), False{}) : Bool}
      %Equal.sym(Bool, Nat.is_eq(b, 0n), False{}, L.pos_not_zero(b, N.sub_pos_of_lt(ly, h, hly))) :
        {Bool.or(False{}, False{}) == Bool.or(_, False{}) : Bool}
      {==}
    case True{} False{}:
      +a = Nat.sub(h, lx)
      +d = Nat.div(a, ly)
      %Equal.sym(Bool, Nat.is_eq(ly, o), False{}, ne_of_lt(ly, o, N.lt_of_lt_of_le(ly, h, o, hly, ones_ge(h, o, eo, hh)))) :
        {Bool.or(Nat.is_eq(ly, 0n), Bool.and(Nat.is_eq(Nat.add(h, lx), h), _)) == Bool.or(Nat.is_eq(ly, 0n), Nat.is_lt(h, d)) : Bool}
      %Equal.sym(Bool, Bool.and(Nat.is_eq(Nat.add(h, lx), h), False{}), False{}, and_false(Nat.is_eq(Nat.add(h, lx), h))) :
        {Bool.or(Nat.is_eq(ly, 0n), _) == Bool.or(Nat.is_eq(ly, 0n), Nat.is_lt(h, d)) : Bool}
      %Equal.sym(Bool, Nat.is_lt(h, d), False{}, N.not_lt_of_le(d, h, N.le_trans(d, a, h, N.div_le_self(a, ly), N.sub_le(h, lx)))) :
        {Bool.or(Nat.is_eq(ly, 0n), False{}) == Bool.or(Nat.is_eq(ly, 0n), _) : Bool}
      {==}
    case True{} True{}:
      +a = Nat.sub(h, lx)
      +b = Nat.sub(h, ly)
      %Equal.sym(Bool, Nat.is_eq(Nat.add(h, ly), 0n), False{},
        L.pos_not_zero(Nat.add(h, ly), N.lt_of_lt_of_le(0n, h, Nat.add(h, ly), hh, N.le_add_right(h, ly)))) :
        {Bool.or(_, Bool.and(Nat.is_eq(Nat.add(h, lx), h), Nat.is_eq(Nat.add(h, ly), o))) ==
          Bool.or(Nat.is_eq(b, 0n), Nat.is_le(h, Nat.div(a, b))) : Bool}
      %Equal.sym(Bool, Nat.is_eq(b, 0n), False{}, L.pos_not_zero(b, N.sub_pos_of_lt(ly, h, hly))) :
        {Bool.or(False{}, Bool.and(Nat.is_eq(Nat.add(h, lx), h), Nat.is_eq(Nat.add(h, ly), o))) ==
          Bool.or(_, Nat.is_le(h, Nat.div(a, b))) : Bool}
      %Equal.sym(Bool, Nat.is_le(h, Nat.div(a, b)), Bool.and(Nat.is_eq(a, h), Nat.is_eq(b, 1n)),
        quot_out(h, a, b, N.sub_le(h, lx), N.sub_pos_of_lt(ly, h, hly), hh)) :
        {Bool.and(Nat.is_eq(Nat.add(h, lx), h), Nat.is_eq(Nat.add(h, ly), o)) == _ : Bool}
      %Equal.sym(Bool, Nat.is_eq(a, h), Nat.is_eq(lx, 0n), sub_eq_h(h, lx, N.le_of_lt(lx, h, hlx))) :
        {Bool.and(Nat.is_eq(Nat.add(h, lx), h), Nat.is_eq(Nat.add(h, ly), o)) == Bool.and(_, Nat.is_eq(b, 1n)) : Bool}
      %Equal.sym(Bool, Nat.is_eq(b, 1n), Nat.is_eq(1n+ly, h), sub_eq_1(h, ly, N.le_of_lt(ly, h, hly))) :
        {Bool.and(Nat.is_eq(Nat.add(h, lx), h), Nat.is_eq(Nat.add(h, ly), o)) == Bool.and(Nat.is_eq(lx, 0n), _) : Bool}
      %Equal.sym(Bool, Nat.is_eq(Nat.add(h, lx), h), Nat.is_eq(lx, 0n), min_eq(h, lx)) :
        {Bool.and(_, Nat.is_eq(Nat.add(h, ly), o)) == Bool.and(Nat.is_eq(lx, 0n), Nat.is_eq(1n+ly, h)) : Bool}
      %Equal.sym(Bool, Nat.is_eq(Nat.add(h, ly), o), Nat.is_eq(1n+ly, h), ones_eq(h, ly, o, eo)) :
        {Bool.and(Nat.is_eq(lx, 0n), _) == Bool.and(Nat.is_eq(lx, 0n), Nat.is_eq(1n+ly, h)) : Bool}
      {==}

# MIN has value h and -1 has value 2h - 1.
def minval(+n: Nat) -> {Word.to_nat(1n+n, Int.Int.min(1n+n, True{})) == L.pow2(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, Nat.double, Word.to_nat(1n+p, Int.Int.min(1n+p, True{})), L.pow2(p), minval(p))

def onesval(+n: Nat) -> {1n+Word.to_nat(1n+n, Int.Int.ones(1n+n)) == Nat.double(L.pow2(n)) : Nat}:
  +o = Word.to_nat(1n+n, Int.Int.ones(1n+n))
  %N.add_zero(o) : {1n+_ == Nat.double(L.pow2(n)) : Nat}
  %L.word_zero_nat(1n+n) : {1n+Nat.add(o, _) == Nat.double(L.pow2(n)) : Nat}
  L.word_not_nat(1n+n, Word.zero(1n+n))

def divov_move(+z1: Bool, +z2: Bool, +m1: Bool, +m2: Bool, +o1: Bool, +o2: Bool, +y1: Bool, +y2: Bool,
  +s1: Bool, +s2: Bool, +t1: Bool, +t2: Bool, +a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, +h: Nat,
  ez: {z2 == z1 : Bool}, em: {m2 == m1 : Bool}, eo: {o2 == o1 : Bool}, ey: {y2 == y1 : Bool},
  es: {s2 == s1 : Bool}, et: {t2 == t1 : Bool}, ea: {a2 == a1 : Nat}, eb: {b2 == b1 : Nat},
  core: {Bool.or(z2, Bool.and(m2, o2)) == Bool.or(y2, Laws.mag_out(Bool.xor(s2, t2), Nat.div(a2, b2), h)) : Bool}) ->
  {Bool.or(z1, Bool.and(m1, o1)) == Bool.or(y1, Laws.mag_out(Bool.xor(s1, t1), Nat.div(a1, b1), h)) : Bool}:
  %ez : {Bool.or(_, Bool.and(m1, o1)) == Bool.or(y1, Laws.mag_out(Bool.xor(s1, t1), Nat.div(a1, b1), h)) : Bool}
  %em : {Bool.or(z2, Bool.and(_, o1)) == Bool.or(y1, Laws.mag_out(Bool.xor(s1, t1), Nat.div(a1, b1), h)) : Bool}
  %eo : {Bool.or(z2, Bool.and(m2, _)) == Bool.or(y1, Laws.mag_out(Bool.xor(s1, t1), Nat.div(a1, b1), h)) : Bool}
  %ey : {Bool.or(z2, Bool.and(m2, o2)) == Bool.or(_, Laws.mag_out(Bool.xor(s1, t1), Nat.div(a1, b1), h)) : Bool}
  %es : {Bool.or(z2, Bool.and(m2, o2)) == Bool.or(y2, Laws.mag_out(Bool.xor(_, t1), Nat.div(a1, b1), h)) : Bool}
  %et : {Bool.or(z2, Bool.and(m2, o2)) == Bool.or(y2, Laws.mag_out(Bool.xor(s2, _), Nat.div(a1, b1), h)) : Bool}
  %ea : {Bool.or(z2, Bool.and(m2, o2)) == Bool.or(y2, Laws.mag_out(Bool.xor(s2, t2), Nat.div(_, b1), h)) : Bool}
  %eb : {Bool.or(z2, Bool.and(m2, o2)) == Bool.or(y2, Laws.mag_out(Bool.xor(s2, t2), Nat.div(a2, _), h)) : Bool}
  core

def eq_value(+n: Nat, +x: Word(1n+n), +w: Word(1n+n), +v: Nat, ew: {Word.to_nat(1n+n, w) == v : Nat}) ->
  {Nat.is_eq(Nat.add(L.scale(Bits.top(n, x), L.pow2(n)), Bits.low(n, x)), v) == Int.Int.is_eq(1n+n, x, w) : Bool}:
  %ew : {Nat.is_eq(Nat.add(L.scale(Bits.top(n, x), L.pow2(n)), Bits.low(n, x)), _) == Int.Int.is_eq(1n+n, x, w) : Bool}
  %Bits.value_split(n, x) : {Nat.is_eq(_, Word.to_nat(1n+n, w)) == Int.Int.is_eq(1n+n, x, w) : Bool}
  Equal.sym(Bool, Int.Int.is_eq(1n+n, x, w), Nat.is_eq(Word.to_nat(1n+n, x), Word.to_nat(1n+n, w)), Mul.word_eq_nat(1n+n, x, w))

def wdivov(+n: Nat, +x: Word(1n+n), +y: Word(1n+n)) ->
  {Int.Int.div_ov(1n+n, True{}, x, y) == Laws.div_out(Laws.signed_rank(n, x), Laws.signed_rank(n, y), L.pow2(n)) : Bool}:
  +h = L.pow2(n)
  +rx = Laws.signed_rank(n, x)
  +ry = Laws.signed_rank(n, y)
  +sx = Bits.top(n, x)
  +sy = Bits.top(n, y)
  +lx = Bits.low(n, x)
  +ly = Bits.low(n, y)
  +o = Word.to_nat(1n+n, Int.Int.ones(1n+n))
  divov_move(Int.Int.is_zero(1n+n, y), Nat.is_eq(Nat.add(L.scale(sy, h), ly), 0n),
    Int.Int.is_eq(1n+n, x, Int.Int.min(1n+n, True{})), Nat.is_eq(Nat.add(L.scale(sx, h), lx), h),
    Int.Int.is_eq(1n+n, y, Int.Int.ones(1n+n)), Nat.is_eq(Nat.add(L.scale(sy, h), ly), o),
    Nat.is_eq(Laws.mag(ry, h), 0n), Nat.is_eq(magof(sy, h, ly), 0n),
    Nat.is_lt(rx, h), sx, Nat.is_lt(ry, h), sy, Laws.mag(rx, h), magof(sx, h, lx), Laws.mag(ry, h), magof(sy, h, ly), h,
    (%Equal.sym(Bool, Int.Int.is_zero(1n+n, y), Nat.is_eq(Word.to_nat(1n+n, y), 0n), Div.word_zero_test(1n+n, y)) :
      {Nat.is_eq(Nat.add(L.scale(sy, h), ly), 0n) == _ : Bool}
      %Equal.sym(Nat, Word.to_nat(1n+n, y), Nat.add(L.scale(sy, h), ly), Bits.value_split(n, y)) :
        {Nat.is_eq(Nat.add(L.scale(sy, h), ly), 0n) == Nat.is_eq(_, 0n) : Bool}
      {==}),
    eq_value(n, x, Int.Int.min(1n+n, True{}), h, minval(n)),
    eq_value(n, y, Int.Int.ones(1n+n), o, {==}),
    Equal.cong(Nat, Bool, v => Nat.is_eq(v, 0n), magof(sy, h, ly), Laws.mag(ry, h),
      Equal.sym(Nat, Laws.mag(ry, h), magof(sy, h, ly), rank_mag(n, y))),
    Equal.sym(Bool, Nat.is_lt(rx, h), sx, rank_sign(n, x)),
    Equal.sym(Bool, Nat.is_lt(ry, h), sy, rank_sign(n, y)),
    Equal.sym(Nat, Laws.mag(rx, h), magof(sx, h, lx), rank_mag(n, x)),
    Equal.sym(Nat, Laws.mag(ry, h), magof(sy, h, ly), rank_mag(n, y)),
    divov_core(sx, sy, h, lx, ly, o, Bits.low_lt(n, x), Bits.low_lt(n, y), Nar.pow2_pos(n), onesval(n)))

def choice64c(f: Bool, +w: Word(64n)) ->
  {Int.I64.some(Int.Int.checked(64n, (f, w))) == Laws.checked_value(Int.I64, f, Int.I64{w}) : Maybe<&2, Int.I64>}:
  match f:
    case False{}:
      {==}
    case True{}:
      {==}

def choice32c(f: Bool, +v: U32) ->
  {Int.I32.some(Int.Nar.opt(f, v)) == Laws.checked_value(Int.I32, f, Int.I32{v}) : Maybe<&2, Int.I32>}:
  match f:
    case False{}:
      {==}
    case True{}:
      {==}

def i64_cdiv_go(+x: Word(64n), +y: Word(64n), +h: Nat,
  e: {Int.Int.div_ov(1n+63n, True{}, x, y) == Laws.div_out(Laws.signed_rank(63n, x), Laws.signed_rank(63n, y), h) : Bool}) ->
  {Int.I64.checked_div(Int.I64{x}, Int.I64{y}) ==
    Laws.checked_value(Int.I64, Laws.div_out(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}), h), Int.I64.div(Int.I64{x}, Int.I64{y})) :
    Maybe<&2, Int.I64>} &
  {Int.I64.checked_mod(Int.I64{x}, Int.I64{y}) ==
    Laws.checked_value(Int.I64, Laws.div_out(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}), h), Int.I64.mod(Int.I64{x}, Int.I64{y})) :
    Maybe<&2, Int.I64>}:
  %e : {Int.I64.checked_div(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, _, Int.I64.div(Int.I64{x}, Int.I64{y})) :
      Maybe<&2, Int.I64>} &
    {Int.I64.checked_mod(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, _, Int.I64.mod(Int.I64{x}, Int.I64{y})) :
      Maybe<&2, Int.I64>}
  (choice64c(Int.Int.div_ov(1n+63n, True{}, x, y), Int.Int.div(64n, True{}, x, y)),
    choice64c(Int.Int.div_ov(1n+63n, True{}, x, y), Int.Int.mod(64n, True{}, x, y)))

def Laws.i64_checked_divmod_int(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      i64_cdiv_go(x, y, L.pow2(63n), wdivov(63n, x, y))

def i32_cdiv_go(+x: Word(32n), +y: Word(32n), +h: Nat,
  e: {Int.Int.div_ov(1n+31n, True{}, x, y) == Laws.div_out(Laws.signed_rank(31n, x), Laws.signed_rank(31n, y), h) : Bool}) ->
  {Int.I32.checked_div(Int.I32{U32{x}}, Int.I32{U32{y}}) ==
    Laws.checked_value(Int.I32, Laws.div_out(Laws.i32_rank(Int.I32{U32{x}}), Laws.i32_rank(Int.I32{U32{y}}), h),
      Int.I32.div(Int.I32{U32{x}}, Int.I32{U32{y}})) : Maybe<&2, Int.I32>} &
  {Int.I32.checked_mod(Int.I32{U32{x}}, Int.I32{U32{y}}) ==
    Laws.checked_value(Int.I32, Laws.div_out(Laws.i32_rank(Int.I32{U32{x}}), Laws.i32_rank(Int.I32{U32{y}}), h),
      Int.I32.mod(Int.I32{U32{x}}, Int.I32{U32{y}})) : Maybe<&2, Int.I32>}:
  %e : {Int.I32.checked_div(Int.I32{U32{x}}, Int.I32{U32{y}}) ==
      Laws.checked_value(Int.I32, _, Int.I32.div(Int.I32{U32{x}}, Int.I32{U32{y}})) : Maybe<&2, Int.I32>} &
    {Int.I32.checked_mod(Int.I32{U32{x}}, Int.I32{U32{y}}) ==
      Laws.checked_value(Int.I32, _, Int.I32.mod(Int.I32{U32{x}}, Int.I32{U32{y}})) : Maybe<&2, Int.I32>}
  (choice32c(Int.Int.div_ov(1n+31n, True{}, x, y), Int.S32.div(U32{x}, U32{y})),
    choice32c(Int.Int.div_ov(1n+31n, True{}, x, y), Int.S32.mod(U32{x}, U32{y})))

def Laws.i32_checked_divmod_int(a, b):
  match a b:
    case Int.I32{U32{+x}} Int.I32{U32{+y}}:
      i32_cdiv_go(x, y, L.pow2(31n), wdivov(31n, x, y))
