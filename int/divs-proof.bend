import Base
import ./int.bend as Int
import ./LAWS.bend as Laws
import ./sub-proof.bend as Sub
import ./div-proof.bend as Div
import ./narrow-proof.bend as Nar
import ./sign-proof.bend as S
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
  +s = S.top(n, w)
  +l = S.low(n, w)
  %Equal.sym(Nat, Laws.signed_rank(n, w), Nat.add(L.scale(Bool.not(s), h), l), S.rank_split(n, w)) :
    {_ == Nat.mod(Nat.add(h, Word.to_nat(1n+n, w)), Nat.double(h)) : Nat}
  %Equal.sym(Nat, Word.to_nat(1n+n, w), Nat.add(L.scale(s, h), l), S.value_split(n, w)) :
    {Nat.add(L.scale(Bool.not(s), h), l) == Nat.mod(Nat.add(h, _), Nat.double(h)) : Nat}
  rankmod_core(s, h, l, S.low_lt(n, w))

def sign_core(s: Bool, +h: Nat, +l: Nat, hl: N.lt(l, h)) -> {Nat.is_lt(Nat.add(L.scale(Bool.not(s), h), l), h) == s : Bool}:
  match s:
    case False{}:
      N.not_lt_of_le(h, Nat.add(h, l), N.le_add_right(h, l))
    case True{}:
      hl

def rank_sign(+n: Nat, +w: Word(1n+n)) -> {Nat.is_lt(Laws.signed_rank(n, w), L.pow2(n)) == S.top(n, w) : Bool}:
  %Equal.sym(Nat, Laws.signed_rank(n, w), Nat.add(L.scale(Bool.not(S.top(n, w)), L.pow2(n)), S.low(n, w)), S.rank_split(n, w)) :
    {Nat.is_lt(_, L.pow2(n)) == S.top(n, w) : Bool}
  sign_core(S.top(n, w), L.pow2(n), S.low(n, w), S.low_lt(n, w))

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
  {Laws.mag(Laws.signed_rank(n, w), L.pow2(n)) == magof(S.top(n, w), L.pow2(n), S.low(n, w)) : Nat}:
  %Equal.sym(Nat, Laws.signed_rank(n, w), Nat.add(L.scale(Bool.not(S.top(n, w)), L.pow2(n)), S.low(n, w)), S.rank_split(n, w)) :
    {Laws.mag(_, L.pow2(n)) == magof(S.top(n, w), L.pow2(n), S.low(n, w)) : Nat}
  mag_core(S.top(n, w), L.pow2(n), S.low(n, w), S.low_lt(n, w))

# A word whose sign bit is set has value h + l.
def value_at(s: Bool, +n: Nat, +w: Word(1n+n), es: {S.top(n, w) == s : Bool}) ->
  {Word.to_nat(1n+n, w) == Nat.add(L.scale(s, L.pow2(n)), S.low(n, w)) : Nat}:
  %es : {Word.to_nat(1n+n, w) == Nat.add(L.scale(_, L.pow2(n)), S.low(n, w)) : Nat}
  S.value_split(n, w)

def neg_value(+n: Nat, +w: Word(1n+n), es: {S.top(n, w) == True{} : Bool}) ->
  {Word.to_nat(1n+n, Word.sub(1n+n, Word.zero(1n+n), w)) == Nat.sub(L.pow2(n), S.low(n, w)) : Nat}:
  +h = L.pow2(n)
  +l = S.low(n, w)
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

def abs_core(s: Bool, +n: Nat, +w: Word(1n+n), es: {S.top(n, w) == s : Bool}) ->
  {Word.to_nat(1n+n, Int.Int.neg_if(1n+n, s, w)) == magof(s, L.pow2(n), S.low(n, w)) : Nat}:
  match s:
    case False{}:
      value_at(False{}, n, w, es)
    case True{}:
      neg_value(n, w, es)

# |w| as a word has value mag(rank w).
def abs_value(+n: Nat, +w: Word(1n+n)) ->
  {Word.to_nat(1n+n, Int.Int.abs(1n+n, w)) == Laws.mag(Laws.signed_rank(n, w), L.pow2(n)) : Nat}:
  +m = magof(S.top(n, w), L.pow2(n), S.low(n, w))
  Equal.trans(Nat, Word.to_nat(1n+n, Int.Int.abs(1n+n, w)), m, Laws.mag(Laws.signed_rank(n, w), L.pow2(n)),
    (%Equal.sym(Bool, Int.Int.msb.go(1n+n, False{}, w), S.top(n, w), S.msb_top(n, False{}, w)) :
      {Word.to_nat(1n+n, Int.Int.neg_if(1n+n, _, w)) == m : Nat}
      abs_core(S.top(n, w), n, w, {==})),
    Equal.sym(Nat, Laws.mag(Laws.signed_rank(n, w), L.pow2(n)), m, rank_mag(n, w)))

def abs_le(+n: Nat, +w: Word(1n+n)) -> N.le(Laws.mag(Laws.signed_rank(n, w), L.pow2(n)), L.pow2(n)):
  %Equal.sym(Nat, Laws.mag(Laws.signed_rank(n, w), L.pow2(n)), magof(S.top(n, w), L.pow2(n), S.low(n, w)), rank_mag(n, w)) :
    N.le(_, L.pow2(n))
  mag_le(S.top(n, w), L.pow2(n), S.low(n, w), S.low_lt(n, w))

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
  {Laws.signed_rank(n, w) == Nat.mod(Laws.mag_rank(S.top(n, w), magof(S.top(n, w), L.pow2(n), S.low(n, w)), L.pow2(n)),
    Nat.double(L.pow2(n))) : Nat}:
  %Equal.sym(Nat, Laws.signed_rank(n, w), Nat.add(L.scale(Bool.not(S.top(n, w)), L.pow2(n)), S.low(n, w)), S.rank_split(n, w)) :
    {_ == Nat.mod(Laws.mag_rank(S.top(n, w), magof(S.top(n, w), L.pow2(n), S.low(n, w)), L.pow2(n)), Nat.double(L.pow2(n))) : Nat}
  rank_mag_core(S.top(n, w), L.pow2(n), S.low(n, w), S.low_lt(n, w))

def self_rank(+n: Nat, +x: Word(1n+n)) ->
  {Laws.signed_rank(n, x) == Nat.mod(Laws.mag_rank(Nat.is_lt(Laws.signed_rank(n, x), L.pow2(n)),
    Laws.mag(Laws.signed_rank(n, x), L.pow2(n)), L.pow2(n)), Nat.double(L.pow2(n))) : Nat}:
  +h = L.pow2(n)
  +rx = Laws.signed_rank(n, x)
  %Equal.sym(Bool, Nat.is_lt(rx, h), S.top(n, x), rank_sign(n, x)) :
    {rx == Nat.mod(Laws.mag_rank(_, Laws.mag(rx, h), h), Nat.double(h)) : Nat}
  %Equal.sym(Nat, Laws.mag(rx, h), magof(S.top(n, x), h, S.low(n, x)), rank_mag(n, x)) :
    {rx == Nat.mod(Laws.mag_rank(S.top(n, x), _, h), Nat.double(h)) : Nat}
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
  %Equal.sym(Nat, Laws.mag(Laws.signed_rank(n, y), h), magof(S.top(n, y), h, S.low(n, y)), rank_mag(n, y)) : N.lt(0n, _)
  abs_pos(S.top(n, y), h, S.low(n, y), S.low_lt(n, y),
    (%S.value_split(n, y) : {Nat.is_eq(_, 0n) == False{} : Bool}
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
  Equal.trans(Bool, Int.Int.msb(1n+n, x), S.top(n, x), Nat.is_lt(Laws.signed_rank(n, x), L.pow2(n)),
    S.msb_top(n, False{}, x), Equal.sym(Bool, Nat.is_lt(Laws.signed_rank(n, x), L.pow2(n)), S.top(n, x), rank_sign(n, x)))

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
  Equal.trans(Bool, Int.S32.is_neg(U32{w}), S.top(31n, w), Int.Int.msb(32n, w), S.neg32(w),
    Equal.sym(Bool, Int.Int.msb.go(1n+31n, False{}, w), S.top(31n, w), S.msb_top(31n, False{}, w)))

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
