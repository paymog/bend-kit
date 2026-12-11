import Base
import ./int.bend as Int
import ./LAWS.bend as Laws
import ./add-proof.bend as Add
import ./div-core-proof.bend as Div
import ./mul-proof.bend as Mul
import ./narrow-proof.bend as Nar
import ./radix-proof.bend as RP
import ./sign-proof.bend as S
import ./sign-bit-proof.bend as Bits
import ./divs-proof.bend as D
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Radix text for U64 and I64 (Word-backed, digits from Int.udivmod) and for
# I32 (U32-backed, digits from Nar). b is the radix as a word of n bits.

def pair_eta(p: Nat & Nat) -> {p == (Pair.fst(Nat, Nat, p), Pair.snd(Nat, Nat, p)) : Nat & Nat}:
  (a, c) = p
  {==}

def b2n_mod(m: Nat, h: N.lt(m, 2n)) -> {L.b2n(Nat.is_eq(m, 1n)) == m : Nat}:
  match m:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+ +k:
      Empty.absurd({L.b2n(Nat.is_eq(2n+k, 1n)) == 2n+k : Nat}, N.lt_irrefl(k)(N.lt_of_lt_of_le(k, 0n, k, h, N.zero_le(k))))

# k is its low bit on top of k / 2.
def bit_half(+k: Nat) -> {L.bit(Nat.is_eq(Nat.mod(k, 2n), 1n), Nat.div(k, 2n)) == k : Nat}:
  +c = Nat.is_eq(Nat.mod(k, 2n), 1n)
  +dv = Nat.div(k, 2n)
  +md = Nat.mod(k, 2n)
  %Equal.sym(Nat, L.bit(c, dv), Nat.add(L.b2n(c), Nat.double(dv)), L.bit_nat(c, dv)) : {_ == k : Nat}
  %Equal.sym(Nat, L.b2n(c), md, b2n_mod(md, N.mod_lt(k, 1n))) : {Nat.add(_, Nat.double(dv)) == k : Nat}
  %Equal.trans(Nat, Nat.mul(2n, dv), Nat.add(dv, dv), Nat.double(dv), N.two_mul(dv), N.double_eq_add_sym(dv)) :
    {Nat.add(md, _) == k : Nat}
  %N.add_comm(Nat.mul(2n, dv), md) : {_ == k : Nat}
  N.div_add_mod(k, 2n)

# Int.bits(n, k) holds k mod 2^n.
def bits_val(+n: Nat, +k: Nat) -> {Word.to_nat(n, Int.Int.bits.go(n, Nat.divmod(k, 2n))) == Nat.mod(k, L.pow2(n)) : Nat}:
  match n:
    case 0n:
      Equal.sym(Nat, Nat.mod(k, 1n), 0n, N.mod_one(k))
    case 1n+ +p:
      +c = Nat.is_eq(Nat.mod(k, 2n), 1n)
      +dv = Nat.div(k, 2n)
      +t = Int.Int.bits.go(p, Nat.divmod(dv, 2n))
      +m = Nat.double(L.pow2(p))
      %Equal.sym(Nat & Nat, Nat.divmod(k, 2n), (dv, Nat.mod(k, 2n)), pair_eta(Nat.divmod(k, 2n))) :
        {Word.to_nat(1n+p, Int.Int.bits.go(1n+p, _)) == Nat.mod(k, m) : Nat}
      Equal.trans(Nat, Word.to_nat(1n+p, WCon{c, t}), L.bit(c, Word.to_nat(p, t)), Nat.mod(k, m),
        Equal.sym(Nat, L.bit(c, Word.to_nat(p, t)), Word.to_nat(1n+p, WCon{c, t}), L.to_nat_con(p, c, t)),
        Equal.trans(Nat, L.bit(c, Word.to_nat(p, t)), L.bit(c, Nat.mod(dv, L.pow2(p))), Nat.mod(k, m),
          Equal.cong(Nat, Nat, v => L.bit(c, v), Word.to_nat(p, t), Nat.mod(dv, L.pow2(p)), bits_val(p, dv)),
          Equal.trans(Nat, L.bit(c, Nat.mod(dv, L.pow2(p))), Nat.mod(L.bit(c, dv), m), Nat.mod(k, m),
            Nar.bit_mod(c, dv, L.pow2(p), Nar.pow2_pos(p)),
            Equal.cong(Nat, Nat, v => Nat.mod(v, m), L.bit(c, dv), k, bit_half(k)))))

def bits_small(+n: Nat, +k: Nat, h: N.lt(k, L.pow2(n))) -> {Word.to_nat(n, Int.Int.bits(n, k)) == k : Nat}:
  Equal.trans(Nat, Word.to_nat(n, Int.Int.bits(n, k)), Nat.mod(k, L.pow2(n)), k, bits_val(n, k), N.mod_eq_of_lt(k, L.pow2(n), h))

def zero_word(+n: Nat, +w: Word(n), e: {Word.to_nat(n, w) == 0n : Nat}) -> {w == Word.zero(n) : Word(n)}:
  L.word_to_nat_inj(n, w, Word.zero(n),
    Equal.trans(Nat, Word.to_nat(n, w), 0n, Word.to_nat(n, Word.zero(n)), e, Equal.sym(Nat, Word.to_nat(n, Word.zero(n)), 0n, L.word_zero_nat(n))))

def zero_test(+n: Nat, +w: Word(n), h: {Int.Int.is_zero(n, w) == True{} : Bool}) -> {w == Word.zero(n) : Word(n)}:
  zero_word(n, w, N.eq_of_is_eq(Word.to_nat(n, w), 0n,
    Equal.trans(Bool, Nat.is_eq(Word.to_nat(n, w), 0n), Int.Int.is_zero(n, w), True{},
      Equal.sym(Bool, Int.Int.is_zero(n, w), Nat.is_eq(Word.to_nat(n, w), 0n), Div.word_zero_test(n, w)), h)))

def zero_fuel(+n: Nat, +w: Word(n), h: N.lt(Word.to_nat(n, w), 1n)) -> {w == Word.zero(n) : Word(n)}:
  +a = Word.to_nat(n, w)
  zero_word(n, w, N.le_antisymm(a, 0n, N.le_of_lt_succ(a, 0n, h), N.zero_le(a)))

# -(-w) = w for a nonzero word.
def negneg(+n: Nat, +w: Word(n), pos: N.lt(0n, Word.to_nat(n, w))) -> {Int.Int.neg(n, Int.Int.neg(n, w)) == w : Word(n)}:
  +m = L.pow2(n)
  +a = Word.to_nat(n, w)
  +z = Word.zero(n)
  +nw = Word.sub(n, z, w)
  +ha = L.word_to_nat_lt(n, w)
  +ez = Equal.sym(Nat, Word.to_nat(n, z), 0n, L.word_zero_nat(n))
  +e1 : {Word.to_nat(n, nw) == Nat.sub(m, a) : Nat} =
    Equal.trans(Nat, Word.to_nat(n, nw), Nat.sub(Nat.add(Word.to_nat(n, z), m), a), Nat.sub(m, a),
      L.word_sub_wrap(n, z, w, (%ez : N.lt(_, a)
        pos)),
      (%ez : {Nat.sub(Nat.add(_, m), a) == Nat.sub(m, a) : Nat}
        {==}))
  +p2 : N.lt(Word.to_nat(n, z), Word.to_nat(n, nw)) = (
    %ez : N.lt(_, Word.to_nat(n, nw))
    %Equal.sym(Nat, Word.to_nat(n, nw), Nat.sub(m, a), e1) : N.lt(0n, _)
    N.sub_pos_of_lt(a, m, ha)
  )
  L.word_to_nat_inj(n, Word.sub(n, z, nw), w,
    Equal.trans(Nat, Word.to_nat(n, Word.sub(n, z, nw)), Nat.sub(Nat.add(Word.to_nat(n, z), m), Word.to_nat(n, nw)), a,
      L.word_sub_wrap(n, z, nw, p2),
      (%ez : {Nat.sub(Nat.add(_, m), Word.to_nat(n, nw)) == a : Nat}
        %Equal.sym(Nat, Word.to_nat(n, nw), Nat.sub(m, a), e1) : {Nat.sub(m, _) == a : Nat}
        N.sub_sub_self(m, a, N.le_of_lt(a, m, ha)))))

# A word with its sign bit set is positive and negates to at most MIN.
def top_pos(+f: Nat, +w: Word(1n+f), es: {Bits.top(f, w) == True{} : Bool}) -> N.lt(0n, Word.to_nat(1n+f, w)):
  +h = L.pow2(f)
  +l = Bits.low(f, w)
  %Equal.sym(Nat, Word.to_nat(1n+f, w), Nat.add(h, l), D.value_at(True{}, f, w, es)) : N.lt(0n, _)
  N.lt_of_lt_of_le(0n, h, Nat.add(h, l), Nar.pow2_pos(f), N.le_add_right(h, l))

def neg_le_min(+f: Nat, +w: Word(1n+f), +es: {Bits.top(f, w) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp(1n+f, Int.Int.neg(1n+f, w), Int.Int.min(1n+f, True{}))) == True{} : Bool}:
  +h = L.pow2(f)
  +nw = Int.Int.neg(1n+f, w)
  +mn = Int.Int.min(1n+f, True{})
  %Equal.sym(Cmp, Word.cmp(1n+f, nw, mn), Nat.cmp(Word.to_nat(1n+f, nw), Word.to_nat(1n+f, mn)), L.word_cmp_nat(1n+f, nw, mn)) :
    {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Nat, Word.to_nat(1n+f, nw), Nat.sub(h, Bits.low(f, w)), D.neg_value(f, w, es)) :
    {Cmp.is_le(Nat.cmp(_, Word.to_nat(1n+f, mn))) == True{} : Bool}
  %Equal.sym(Nat, Word.to_nat(1n+f, mn), h, D.minval(f)) :
    {Cmp.is_le(Nat.cmp(Nat.sub(h, Bits.low(f, w)), _)) == True{} : Bool}
  N.sub_le(h, Bits.low(f, w))

def not_gt(c: Cmp, h: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_gt(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({True{} == False{} : Bool}, D.clash(h))

# Reading one digit d of value r appends it: q * b + r = w.
def radd(+n: Nat, +b: Word(n), +q: Word(n), +dw: Word(n), +w: Word(n),
  +e: {Nat.add(Nat.mul(Word.to_nat(n, q), Word.to_nat(n, b)), Word.to_nat(n, dw)) == Word.to_nat(n, w) : Nat}) ->
  {Int.Int.read.add(n, dw, Int.Int.mul_ov(n, False{}, q, b)) == Some{w} : Maybe<&2, Word(n)>}:
  +m = L.pow2(n)
  +qb = Nat.mul(Word.to_nat(n, q), Word.to_nat(n, b))
  +dn = Word.to_nat(n, dw)
  +wn = Word.to_nat(n, w)
  +mw = Word.mul(n, q, b)
  +hsum : N.lt(Nat.add(qb, dn), m) = (
    %Equal.sym(Nat, Nat.add(qb, dn), wn, e) : N.lt(_, m)
    L.word_to_nat_lt(n, w)
  )
  +hqb = N.lt_of_le_of_lt(qb, Nat.add(qb, dn), m, N.le_add_right(qb, dn), hsum)
  +emw : {Word.to_nat(n, mw) == qb : Nat} = Equal.trans(Nat, Word.to_nat(n, mw), Nat.mod(qb, m), qb,
    L.word_mul_mod(n, q, b), N.mod_eq_of_lt(qb, m, hqb))
  +hs2 : N.lt(Nat.add(Word.to_nat(n, mw), dn), m) = (
    %Equal.sym(Nat, Word.to_nat(n, mw), qb, emw) : N.lt(Nat.add(_, dn), m)
    hsum
  )
  +fm = Bool.or(Bool.and(Bool.not(Int.Int.is_zero(n, b)), Bool.not(Int.Int.is_eq(n, Int.Int.div(n, False{}, mw, b), q))), False{})
  +em : {fm == False{} : Bool} = Equal.trans(Bool, fm, Bool.not(Nat.is_lt(qb, m)), False{}, Mul.mul_overflow(n, q, b),
    (%Equal.sym(Bool, Nat.is_lt(qb, m), True{}, hqb) : {Bool.not(_) == False{} : Bool}
      {==}))
  +fa = Cmp.is_lt(Word.cmp(n, Word.add(n, mw, dw), mw))
  +ea : {fa == False{} : Bool} = Equal.trans(Bool, fa, Bool.not(Nat.is_lt(Nat.add(Word.to_nat(n, mw), dn), m)), False{},
    Add.word_add_overflow(n, mw, dw),
    (%Equal.sym(Bool, Nat.is_lt(Nat.add(Word.to_nat(n, mw), dn), m), True{}, hs2) : {Bool.not(_) == False{} : Bool}
      {==}))
  +ew : {Word.add(n, mw, dw) == w : Word(n)} = L.word_to_nat_inj(n, Word.add(n, mw, dw), w,
    Equal.trans(Nat, Word.to_nat(n, Word.add(n, mw, dw)), Nat.add(Word.to_nat(n, mw), dn), wn, L.word_add_nat(n, mw, dw, hs2),
      (%Equal.sym(Nat, Word.to_nat(n, mw), qb, emw) : {Nat.add(_, dn) == wn : Nat}
        e)))
  %Equal.sym(Bool, fm, False{}, em) : {Int.Int.read.add(n, dw, (_, mw)) == Some{w} : Maybe<&2, Word(n)>}
  %Equal.sym(Bool, fa, False{}, ea) : {Int.Int.checked(n, (_, Word.add(n, mw, dw))) == Some{w} : Maybe<&2, Word(n)>}
  %Equal.sym(Word(n), Word.add(n, mw, dw), w, ew) : {Int.Int.checked(n, (False{}, _)) == Some{w} : Maybe<&2, Word(n)>}
  {==}

def wstep_props(+n: Nat, +b: Word(n), +r: U32, +q: Word(n), +w: Word(n), c: Char) -> Type:
  match c:
    case Chr{x}:
      {Int.Int.read.step(n, b, r, Some{q}, x) == Some{w} : Maybe<&2, Word(n)>}

def wdigit(+n: Nat, +b: Word(n), +r: U32, +q: Word(n), +w: Word(n), +d: U32, c: Char,
  decl: RP.digit_props(d, c, SNil{}), dl: N.lt(U32.to_nat(d), U32.to_nat(r)),
  e: {Nat.add(Nat.mul(Word.to_nat(n, q), Word.to_nat(n, b)), Word.to_nat(n, Int.Int.bits(n, U32.to_nat(d)))) == Word.to_nat(n, w) : Nat}) ->
  wstep_props(n, b, r, q, w, c):
  match c:
    case Chr{+x}:
      (decode, unused) = decl
      %Equal.sym(U32, Int.Radix.value(x), d, decode) :
        {Int.Int.read.dig(U32.is_lt(_, r), n, b, q, _) == Some{w} : Maybe<&2, Word(n)>}
      %Equal.sym(Bool, U32.is_lt(d, r), True{},
        Equal.trans(Bool, U32.is_lt(d, r), Nat.is_lt(U32.to_nat(d), U32.to_nat(r)), True{}, L.u32_is_lt_nat(d, r), dl)) :
        {Int.Int.read.dig(_, n, b, q, d) == Some{w} : Maybe<&2, Word(n)>}
      radd(n, b, q, Int.Int.bits(n, U32.to_nat(d)), w, e)

def wpeel(+n: Nat, +b: Word(n), +r: U32, +q: Word(n), +w: Word(n), c: Char, +t: String,
  st: wstep_props(n, b, r, q, w, c)) ->
  {Int.Int.read.go(SCon{c, t}, n, b, r, Some{q}) == Int.Int.read.go(t, n, b, r, Some{w}) : Maybe<&2, Word(n)>}:
  match c:
    case Chr{x}:
      Equal.cong(Maybe<&2, Word(n)>, Maybe<&2, Word(n)>, s => Int.Int.read.go(t, n, b, r, s),
        Int.Int.read.step(n, b, r, Some{q}, x), Some{w}, st)

def sign_of(+d: U32, c: Char, +t: String, p: RP.digit_props(d, c, t)) ->
  {Int.Radix.sign(SCon{c, t}) == (False{}, SCon{c, t}) : Bool & String}:
  match c:
    case Chr{+x}:
      (unused, e) = p
      e

# A remainder below the radix is a digit: its U32 has the same value.
def rem_lt(+n: Nat, +r: U32, +x: Word(n), +hn: N.lt(U32.to_nat(r), L.pow2(n)),
  hx: N.lt(Word.to_nat(n, x), Word.to_nat(n, Int.Int.bits(n, U32.to_nat(r))))) -> N.lt(Word.to_nat(n, x), U32.to_nat(r)):
  %bits_small(n, U32.to_nat(r), hn) : N.lt(Word.to_nat(n, x), _)
  hx

def dnat(+n: Nat, +r: U32, +x: Word(n), +hn: N.lt(U32.to_nat(r), L.pow2(n)),
  hx: N.lt(Word.to_nat(n, x), Word.to_nat(n, Int.Int.bits(n, U32.to_nat(r))))) ->
  {U32.to_nat(U32.from_nat(Word.to_nat(n, x))) == Word.to_nat(n, x) : Nat}:
  +xn = Word.to_nat(n, x)
  +rn = U32.to_nat(r)
  L.u32_to_from_nat(xn, N.lt_of_lt_of_le(xn, rn, L.pow2(32n), rem_lt(n, r, x, hn, hx),
    N.le_of_lt(rn, L.pow2(32n), L.u32_to_nat_lt(r))))

def dlt(+n: Nat, +r: U32, +x: Word(n), +hn: N.lt(U32.to_nat(r), L.pow2(n)),
  +hx: N.lt(Word.to_nat(n, x), Word.to_nat(n, Int.Int.bits(n, U32.to_nat(r))))) ->
  N.lt(U32.to_nat(U32.from_nat(Word.to_nat(n, x))), U32.to_nat(r)):
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Word.to_nat(n, x))), Word.to_nat(n, x), dnat(n, r, x, hn, hx)) :
    N.lt(_, U32.to_nat(r))
  rem_lt(n, r, x, hn, hx)

def wdig_sign(+n: Nat, +r: U32, +x: Word(n), +t: String, +hi: N.le(U32.to_nat(r), 36n), +hn: N.lt(U32.to_nat(r), L.pow2(n)),
  +hx: N.lt(Word.to_nat(n, x), Word.to_nat(n, Int.Int.bits(n, U32.to_nat(r))))) ->
  {Int.Radix.sign(SCon{Int.Radix.digit(U32.from_nat(Word.to_nat(n, x))), t}) ==
    (False{}, SCon{Int.Radix.digit(U32.from_nat(Word.to_nat(n, x))), t}) : Bool & String}:
  +d = U32.from_nat(Word.to_nat(n, x))
  sign_of(d, Int.Radix.digit(d), t,
    RP.digit(d, t, N.lt_of_lt_of_le(U32.to_nat(d), U32.to_nat(r), 36n, dlt(n, r, x, hn, hx), hi)))

def wdig_step(+n: Nat, +r: U32, +q: Word(n), +x: Word(n), +w: Word(n), +hi: N.le(U32.to_nat(r), 36n),
  +hn: N.lt(U32.to_nat(r), L.pow2(n)),
  +e: {Nat.add(Nat.mul(Word.to_nat(n, q), Word.to_nat(n, Int.Int.bits(n, U32.to_nat(r)))), Word.to_nat(n, x)) == Word.to_nat(n, w) : Nat},
  +hx: N.lt(Word.to_nat(n, x), Word.to_nat(n, Int.Int.bits(n, U32.to_nat(r))))) ->
  wstep_props(n, Int.Int.bits(n, U32.to_nat(r)), r, q, w, Int.Radix.digit(U32.from_nat(Word.to_nat(n, x)))):
  +b = Int.Int.bits(n, U32.to_nat(r))
  +d = U32.from_nat(Word.to_nat(n, x))
  +qb = Nat.mul(Word.to_nat(n, q), Word.to_nat(n, b))
  +dl = dlt(n, r, x, hn, hx)
  +hdn = N.lt_of_lt_of_le(U32.to_nat(d), U32.to_nat(r), L.pow2(n), dl, N.le_of_lt(U32.to_nat(r), L.pow2(n), hn))
  wdigit(n, b, r, q, w, d, Int.Radix.digit(d),
    RP.digit(d, SNil{}, N.lt_of_lt_of_le(U32.to_nat(d), U32.to_nat(r), 36n, dl, hi)), dl,
    (%Equal.sym(Nat, Word.to_nat(n, Int.Int.bits(n, U32.to_nat(d))), U32.to_nat(d), bits_small(n, U32.to_nat(d), hdn)) :
       {Nat.add(qb, _) == Word.to_nat(n, w) : Nat}
     %Equal.sym(Nat, U32.to_nat(d), Word.to_nat(n, x), dnat(n, r, x, hn, hx)) : {Nat.add(qb, _) == Word.to_nat(n, w) : Nat}
     e))

def bpos(+n: Nat, +r: U32, lo: N.le(2n, U32.to_nat(r)), hn: N.lt(U32.to_nat(r), L.pow2(n))) ->
  N.lt(0n, Word.to_nat(n, Int.Int.bits(n, U32.to_nat(r)))):
  %Equal.sym(Nat, Word.to_nat(n, Int.Int.bits(n, U32.to_nat(r))), U32.to_nat(r), bits_small(n, U32.to_nat(r), hn)) : N.lt(0n, _)
  N.lt_of_lt_of_le(0n, 2n, U32.to_nat(r), {==}, lo)

# The quotient has one digit less fuel.
def qfuel(+n: Nat, +r: U32, +q: Word(n), +x: Word(n), +w: Word(n), +p: Nat,
  lo: N.le(2n, U32.to_nat(r)), hn: N.lt(U32.to_nat(r), L.pow2(n)),
  e: {Nat.add(Nat.mul(Word.to_nat(n, q), Word.to_nat(n, Int.Int.bits(n, U32.to_nat(r)))), Word.to_nat(n, x)) == Word.to_nat(n, w) : Nat},
  fuel: N.lt(Word.to_nat(n, w), L.pow2(1n+p))) -> N.lt(Word.to_nat(n, q), L.pow2(p)):
  +bn = Word.to_nat(n, Int.Int.bits(n, U32.to_nat(r)))
  +qb = Nat.mul(Word.to_nat(n, q), bn)
  RP.quotient_half_nat(Word.to_nat(n, q), bn, Word.to_nat(n, w), L.pow2(p),
    (%Equal.sym(Nat, bn, U32.to_nat(r), bits_small(n, U32.to_nat(r), hn)) : N.le(2n, _)
      lo),
    fuel,
    (%e : N.le(qb, _)
      N.le_add_right(qb, Word.to_nat(n, x))))

# Shown text has no sign, and reading it back gives what the shown digits encode.
def rspec(+n: Nat, +r: U32, +s: String, +m: Maybe<&2, Word(n)>) -> Type:
  {Int.Radix.sign(s) == (False{}, s) : Bool & String} &
  {Int.Int.read.u(n, Int.Int.bits(n, U32.to_nat(r)), r, s) == m : Maybe<&2, Word(n)>}

def rjoin(+n: Nat, +r: U32, +s: String, +m1: Maybe<&2, Word(n)>, +m2: Maybe<&2, Word(n)>,
  sp: rspec(n, r, s, m1), e: {m1 == m2 : Maybe<&2, Word(n)>}) -> rspec(n, r, s, m2):
  (sg, rd) = sp
  (sg, Equal.trans(Maybe<&2, Word(n)>, Int.Int.read.u(n, Int.Int.bits(n, U32.to_nat(r)), r, s), m1, m2, rd, e))

def rshow(f: Nat, z: Bool, +n: Nat, +r: U32, +w: Word(n), qr: Word(n) & Word(n), c0: Char, +t0: String,
  +lo: N.le(2n, U32.to_nat(r)), +hi: N.le(U32.to_nat(r), 36n), +hn: N.lt(U32.to_nat(r), L.pow2(n)),
  hs: {Int.Radix.sign(SCon{c0, t0}) == (False{}, SCon{c0, t0}) : Bool & String},
  spec: Div.div_spec(n, n, w, Int.Int.bits(n, U32.to_nat(r)), qr),
  fuel: N.lt(Word.to_nat(n, w), L.pow2(f)),
  empty: {z == True{} : Bool} -> {w == Word.zero(n) : Word(n)}) ->
  rspec(n, r, Int.Int.show.go(f, n, Int.Int.bits(n, U32.to_nat(r)), SCon{c0, t0}, z, qr),
    Int.Int.read.go(SCon{c0, t0}, n, Int.Int.bits(n, U32.to_nat(r)), r, Some{w})):
  match f z:
    case 0n _:
      %Equal.sym(Word(n), w, Word.zero(n), zero_fuel(n, w, fuel)) :
        rspec(n, r, SCon{c0, t0}, Int.Int.read.go(SCon{c0, t0}, n, Int.Int.bits(n, U32.to_nat(r)), r, Some{_}))
      (hs, {==})
    case 1n+p True{}:
      %Equal.sym(Word(n), w, Word.zero(n), empty({==})) :
        rspec(n, r, SCon{c0, t0}, Int.Int.read.go(SCon{c0, t0}, n, Int.Int.bits(n, U32.to_nat(r)), r, Some{_}))
      (hs, {==})
    case 1n+ +p False{}:
      (+q, +x) = qr
      (+e, +hx) = spec
      +b = Int.Int.bits(n, U32.to_nat(r))
      +acc = {SCon{c0, t0} : String}
      +c = Int.Radix.digit(U32.from_nat(Word.to_nat(n, x)))
      rjoin(n, r, Int.Int.show.go(p, n, b, SCon{c, acc}, Int.Int.is_zero(n, q), Int.Int.udivmod.go(n, q, n, b)),
        Int.Int.read.go(SCon{c, acc}, n, b, r, Some{q}), Int.Int.read.go(acc, n, b, r, Some{w}),
        rshow(p, Int.Int.is_zero(n, q), n, r, q, Int.Int.udivmod.go(n, q, n, b), c, acc, lo, hi, hn,
          wdig_sign(n, r, x, acc, hi, hn, hx), Div.div_word(n, n, q, b, bpos(n, r, lo, hn)),
          qfuel(n, r, q, x, w, p, lo, hn, e, fuel), h => zero_test(n, q, h)),
        wpeel(n, b, r, q, w, c, acc, wdig_step(n, r, q, x, w, hi, hn, e, hx)))

# The first digit is always shown, so its text is nonempty.
def wfirst(+f: Nat, +r: U32, +w: Word(1n+f), qr: Word(1n+f) & Word(1n+f),
  +lo: N.le(2n, U32.to_nat(r)), +hi: N.le(U32.to_nat(r), 36n), +hn: N.lt(U32.to_nat(r), L.pow2(1n+f)),
  spec: Div.div_spec(1n+f, 1n+f, w, Int.Int.bits(1n+f, U32.to_nat(r)), qr),
  fuel: N.lt(Word.to_nat(1n+f, w), L.pow2(1n+f))) ->
  rspec(1n+f, r, Int.Int.show.go(1n+f, 1n+f, Int.Int.bits(1n+f, U32.to_nat(r)), SNil{}, False{}, qr), Some{w}):
  (+q, +x) = qr
  (+e, +hx) = spec
  +n = {1n+f : Nat}
  +b = Int.Int.bits(n, U32.to_nat(r))
  +c = Int.Radix.digit(U32.from_nat(Word.to_nat(n, x)))
  rjoin(n, r, Int.Int.show.go(f, n, b, SCon{c, SNil{}}, Int.Int.is_zero(n, q), Int.Int.udivmod.go(n, q, n, b)),
    Int.Int.read.go(SCon{c, SNil{}}, n, b, r, Some{q}), Some{w},
    rshow(f, Int.Int.is_zero(n, q), n, r, q, Int.Int.udivmod.go(n, q, n, b), c, SNil{}, lo, hi, hn,
      wdig_sign(n, r, x, SNil{}, hi, hn, hx), Div.div_word(n, n, q, b, bpos(n, r, lo, hn)),
      qfuel(n, r, q, x, w, f, lo, hn, e, fuel), h => zero_test(n, q, h)),
    wpeel(n, b, r, q, w, c, SNil{}, wdig_step(n, r, q, x, w, hi, hn, e, hx)))

def wround(+f: Nat, +r: U32, +w: Word(1n+f),
  +lo: N.le(2n, U32.to_nat(r)), +hi: N.le(U32.to_nat(r), 36n), +hn: N.lt(U32.to_nat(r), L.pow2(1n+f))) ->
  rspec(1n+f, r, Int.Int.show.u(1n+f, Int.Int.bits(1n+f, U32.to_nat(r)), w), Some{w}):
  +b = Int.Int.bits(1n+f, U32.to_nat(r))
  wfirst(f, r, w, Int.Int.udivmod.go(1n+f, w, 1n+f, b), lo, hi, hn,
    Div.div_word(1n+f, 1n+f, w, b, bpos(1n+f, r, lo, hn)), L.word_to_nat_lt(1n+f, w))

def ufin(+n: Nat, +r: U32, +s: String, +m: Maybe<&2, Word(n)>, sp: rspec(n, r, s, m)) ->
  {Int.Int.read.split(False{}, n, r, Int.Radix.sign(s)) == m : Maybe<&2, Word(n)>}:
  (sg, rd) = sp
  %Equal.sym(Bool & String, Int.Radix.sign(s), (False{}, s), sg) :
    {Int.Int.read.split(False{}, n, r, _) == m : Maybe<&2, Word(n)>}
  rd

def spos(+n: Nat, +r: U32, +s: String, +w: Word(n), sp: rspec(n, r, s, Some{w}), em: {Int.Int.msb(n, w) == False{} : Bool}) ->
  {Int.Int.read.split(True{}, n, r, Int.Radix.sign(s)) == Some{w} : Maybe<&2, Word(n)>}:
  (sg, rd) = sp
  %Equal.sym(Bool & String, Int.Radix.sign(s), (False{}, s), sg) :
    {Int.Int.read.split(True{}, n, r, _) == Some{w} : Maybe<&2, Word(n)>}
  %Equal.sym(Maybe<&2, Word(n)>, Int.Int.read.u(n, Int.Int.bits(n, U32.to_nat(r)), r, s), Some{w}, rd) :
    {Int.Int.read.pos(n, _) == Some{w} : Maybe<&2, Word(n)>}
  %Equal.sym(Bool, Int.Int.msb(n, w), False{}, em) : {Int.Int.read.fit(_, n, w) == Some{w} : Maybe<&2, Word(n)>}
  {==}

def sneg(+n: Nat, +r: U32, +t: String, +w: Word(n), +nw: Word(n), sp: rspec(n, r, t, Some{nw}),
  eg: {Cmp.is_gt(Word.cmp(n, nw, Int.Int.min(n, True{}))) == False{} : Bool}, en: {Int.Int.neg(n, nw) == w : Word(n)}) ->
  {Int.Int.read.split(True{}, n, r, (True{}, t)) == Some{w} : Maybe<&2, Word(n)>}:
  (sg, rd) = sp
  %Equal.sym(Maybe<&2, Word(n)>, Int.Int.read.u(n, Int.Int.bits(n, U32.to_nat(r)), r, t), Some{nw}, rd) :
    {Int.Int.read.neg(n, _) == Some{w} : Maybe<&2, Word(n)>}
  %Equal.sym(Bool, Cmp.is_gt(Word.cmp(n, nw, Int.Int.min(n, True{}))), False{}, eg) :
    {Int.Int.read.fit(_, n, Int.Int.neg(n, nw)) == Some{w} : Maybe<&2, Word(n)>}
  %Equal.sym(Word(n), Int.Int.neg(n, nw), w, en) : {Int.Int.read.fit(False{}, n, _) == Some{w} : Maybe<&2, Word(n)>}
  {==}

def scase(m: Bool, +f: Nat, +r: U32, +w: Word(1n+f),
  +lo: N.le(2n, U32.to_nat(r)), +hi: N.le(U32.to_nat(r), 36n), +hn: N.lt(U32.to_nat(r), L.pow2(1n+f)),
  em: {Int.Int.msb(1n+f, w) == m : Bool}) ->
  {Int.Int.read.split(True{}, 1n+f, r, Int.Radix.sign(Int.Int.show.if(m, 1n+f, Int.Int.bits(1n+f, U32.to_nat(r)), w))) ==
    Some{w} : Maybe<&2, Word(1n+f)>}:
  match m:
    case False{}:
      spos(1n+f, r, Int.Int.show.u(1n+f, Int.Int.bits(1n+f, U32.to_nat(r)), w), w, wround(f, r, w, lo, hi, hn), em)
    case True{}:
      +es : {Bits.top(f, w) == True{} : Bool} =
        Equal.trans(Bool, Bits.top(f, w), Int.Int.msb(1n+f, w), True{}, Equal.sym(Bool, Int.Int.msb.go(1n+f, False{}, w), Bits.top(f, w), Bits.msb_top(f, False{}, w)), em)
      +nw = Int.Int.neg(1n+f, w)
      sneg(1n+f, r, Int.Int.show.u(1n+f, Int.Int.bits(1n+f, U32.to_nat(r)), nw), w, nw, wround(f, r, nw, lo, hi, hn),
        not_gt(Word.cmp(1n+f, nw, Int.Int.min(1n+f, True{})), neg_le_min(f, w, es)),
        negneg(1n+f, w, top_pos(f, w, es)))

# r <= 36 fits any width of at least 32 bits.
def lift(k: Nat, +m: Nat, +x: Nat, h: N.lt(x, L.pow2(m))) -> N.lt(x, L.pow2(Nat.add(k, m))):
  match k:
    case 0n:
      h
    case 1n+ +j:
      N.lt_of_lt_of_le(x, L.pow2(Nat.add(j, m)), Nat.double(L.pow2(Nat.add(j, m))), lift(j, m, x, h),
        N.le_double(L.pow2(Nat.add(j, m))))

# Stated over 1n+f so a law instance never compares two forms of 2^64 (bendlang/bend#1071).
def lift_f(+f: Nat, +k: Nat, +x: Nat, h: N.lt(x, L.pow2(k)), hf: N.le(k, 1n+f)) -> N.lt(x, L.pow2(1n+f)):
  %N.sub_add_cancel(1n+f, k, hf) : N.lt(x, L.pow2(_))
  lift(Nat.sub(1n+f, k), k, x, h)

# Word round trips for widths 1+f, given r below 2^(1+f).
def uread(+f: Nat, +r: U32, +w: Word(1n+f),
  +lo: N.le(2n, U32.to_nat(r)), +hi: N.le(U32.to_nat(r), 36n), +hn: N.lt(U32.to_nat(r), L.pow2(1n+f))) ->
  {Int.Int.read(1n+f, False{}, r, Int.Int.show(1n+f, False{}, r, w)) == Some{w} : Maybe<&2, Word(1n+f)>}:
  +s = Int.Int.show.u(1n+f, Int.Int.bits(1n+f, U32.to_nat(r)), w)
  %Equal.sym(U32, Int.Radix.clamp(r), r, RP.clamp_id(r, lo, hi)) :
    {Int.Int.read(1n+f, False{}, r, Int.Int.show.u(1n+f, Int.Int.bits(1n+f, U32.to_nat(_)), w)) == Some{w} : Maybe<&2, Word(1n+f)>}
  %Equal.sym(Bool, Int.Radix.ok(r), True{}, RP.radix_ok(r, lo, hi)) :
    {Int.Int.read.if(_, 1n+f, False{}, r, s) == Some{w} : Maybe<&2, Word(1n+f)>}
  ufin(1n+f, r, s, Some{w}, wround(f, r, w, lo, hi, hn))

def sread(+f: Nat, +r: U32, +w: Word(1n+f),
  +lo: N.le(2n, U32.to_nat(r)), +hi: N.le(U32.to_nat(r), 36n), +hn: N.lt(U32.to_nat(r), L.pow2(1n+f))) ->
  {Int.Int.read(1n+f, True{}, r, Int.Int.show(1n+f, True{}, r, w)) == Some{w} : Maybe<&2, Word(1n+f)>}:
  +b = Int.Int.bits(1n+f, U32.to_nat(r))
  %Equal.sym(U32, Int.Radix.clamp(r), r, RP.clamp_id(r, lo, hi)) :
    {Int.Int.read(1n+f, True{}, r, Int.Int.show.if(Int.Int.msb(1n+f, w), 1n+f, Int.Int.bits(1n+f, U32.to_nat(_)), w)) == Some{w} :
      Maybe<&2, Word(1n+f)>}
  %Equal.sym(Bool, Int.Radix.ok(r), True{}, RP.radix_ok(r, lo, hi)) :
    {Int.Int.read.if(_, 1n+f, True{}, r, Int.Int.show.if(Int.Int.msb(1n+f, w), 1n+f, b, w)) == Some{w} : Maybe<&2, Word(1n+f)>}
  scase(Int.Int.msb(1n+f, w), f, r, w, lo, hi, hn, {==})

def Laws.u64_radix_inverse(r, a, lo, hi):
  match a:
    case Int.U64{+x}:
      Equal.cong(Maybe<&2, Word(64n)>, Maybe<&2, Int.U64>, Int.U64.some,
        Int.Int.read(64n, False{}, r, Int.Int.show(64n, False{}, r, x)), Some{x},
        uread(63n, r, x, lo, hi, lift_f(63n, 32n, U32.to_nat(r), L.u32_to_nat_lt(r), {==})))

def Laws.i64_radix_inverse(r, a, lo, hi):
  match a:
    case Int.I64{+x}:
      Equal.cong(Maybe<&2, Word(64n)>, Maybe<&2, Int.I64>, Int.I64.some,
        Int.Int.read(64n, True{}, r, Int.Int.show(64n, True{}, r, x)), Some{x},
        sread(63n, r, x, lo, hi, lift_f(63n, 32n, U32.to_nat(r), L.u32_to_nat_lt(r), {==})))

# I32 shows its magnitude with Nar and reads it back below 2^31.
def nsign(f: Nat, z: Bool, +r: U32, +acc: String, +x: U32, +lo: N.le(2n, U32.to_nat(r)), +hi: N.le(U32.to_nat(r), 36n),
  hs: {Int.Radix.sign(acc) == (False{}, acc) : Bool & String}) ->
  {Int.Radix.sign(Int.Nar.show.go(f, r, acc, z, x)) == (False{}, Int.Nar.show.go(f, r, acc, z, x)) : Bool & String}:
  match f z:
    case 0n _:
      hs
    case 1n+p True{}:
      hs
    case 1n+ +p False{}:
      +positive = N.lt_of_lt_of_le(0n, 2n, U32.to_nat(r), {==}, lo)
      +q = U32.div(x, r)
      +d = U32.mod(x, r)
      +c = Int.Radix.digit(d)
      nsign(p, U32.is_zero(q), r, SCon{c, acc}, q, lo, hi,
        sign_of(d, c, acc, RP.digit(d, acc, RP.remainder_small(r, x, hi, L.u32_divmod_nat(x, r, positive)))))

def nread(+r: U32, +m: U32, +x: U32, +lo: N.le(2n, U32.to_nat(r)), +hi: N.le(U32.to_nat(r), 36n),
  valid: {U32.is_le(x, m) == True{} : Bool}) -> {Int.Nar.read.u(r, m, Int.Nar.show(r, x)) == Some{x} : Maybe<&2, U32>}:
  +s = Int.Nar.show(r, x)
  +sg : {Int.Radix.sign(s) == (False{}, s) : Bool & String} = (
    %Equal.sym(U32, Int.Radix.clamp(r), r, RP.clamp_id(r, lo, hi)) :
      {Int.Radix.sign(Int.Nar.show.go(32n, _, SNil{}, False{}, x)) == (False{}, Int.Nar.show.go(32n, _, SNil{}, False{}, x)) : Bool & String}
    nsign(32n, False{}, r, SNil{}, x, lo, hi, {==})
  )
  Equal.trans(Maybe<&2, U32>, Int.Nar.read.u(r, m, s), Int.Nar.read(r, m, s), Some{x},
    (%Equal.sym(Bool, Int.Radix.ok(r), True{}, RP.radix_ok(r, lo, hi)) :
       {Int.Nar.read.u(r, m, s) == Int.Nar.read.if(_, r, m, s) : Maybe<&2, U32>}
     %Equal.sym(Bool & String, Int.Radix.sign(s), (False{}, s), sg) :
       {Int.Nar.read.u(r, m, s) == Int.Nar.read.split(r, m, _) : Maybe<&2, U32>}
     {==}),
    RP.narrow_radix_in_range(r, m, x, lo, hi, valid))

# A word is at most 0111...1 exactly when its sign bit is clear.
def lowones(n: Nat) -> Word(1n+n):
  match n:
    case 0n:
      WCon{False{}, WNil{}}
    case 1n+p:
      WCon{True{}, lowones(p)}

def le_fin(c: Cmp, h: Bool) -> {Cmp.is_le(Word.cmp.fin(h, True{}, c)) == Cmp.is_le(c) : Bool}:
  match c h:
    case LT{} _:
      {==}
    case EQ{} False{}:
      {==}
    case EQ{} True{}:
      {==}
    case GT{} _:
      {==}

def le_top(+n: Nat, w: Word(1n+n)) -> {Cmp.is_le(Word.cmp(1n+n, w, lowones(n))) == Bool.not(Bits.top(n, w)) : Bool}:
  match n w:
    case 0n WCon{False{}, WNil{}}:
      {==}
    case 0n WCon{True{}, WNil{}}:
      {==}
    case 1n+ +p WCon{h, +t}:
      Equal.trans(Bool, Cmp.is_le(Word.cmp(1n+(1n+p), WCon{h, t}, lowones(1n+p))),
        Cmp.is_le(Word.cmp(1n+p, t, lowones(p))), Bool.not(Bits.top(p, t)),
        le_fin(Word.cmp(1n+p, t, lowones(p)), h), le_top(p, t))

def i32_case(t: Bool, +r: U32, +w: Word(32n), +lo: N.le(2n, U32.to_nat(r)), +hi: N.le(U32.to_nat(r), 36n),
  +et: {Bits.top(31n, w) == t : Bool}) ->
  {Int.S32.read(r, Int.S32.show.if(t, r, U32{w})) == Some{U32{w}} : Maybe<&2, U32>}:
  match t:
    case False{}:
      +s = Int.Nar.show(r, U32{w})
      +sg : {Int.Radix.sign(s) == (False{}, s) : Bool & String} = (
        %Equal.sym(U32, Int.Radix.clamp(r), r, RP.clamp_id(r, lo, hi)) :
          {Int.Radix.sign(Int.Nar.show.go(32n, _, SNil{}, False{}, U32{w})) ==
            (False{}, Int.Nar.show.go(32n, _, SNil{}, False{}, U32{w})) : Bool & String}
        nsign(32n, False{}, r, SNil{}, U32{w}, lo, hi, {==})
      )
      %Equal.sym(Bool, Int.Radix.ok(r), True{}, RP.radix_ok(r, lo, hi)) :
        {Int.S32.read.if(_, r, s) == Some{U32{w}} : Maybe<&2, U32>}
      %Equal.sym(Bool & String, Int.Radix.sign(s), (False{}, s), sg) :
        {Int.S32.read.split(r, _) == Some{U32{w}} : Maybe<&2, U32>}
      nread(r, 2147483647, U32{w}, lo, hi,
        Equal.trans(Bool, Cmp.is_le(Word.cmp(1n+31n, w, lowones(31n))), Bool.not(Bits.top(31n, w)), True{}, le_top(31n, w),
          (%Equal.sym(Bool, Bits.top(31n, w), False{}, et) : {Bool.not(_) == True{} : Bool}
            {==})))
    case True{}:
      +nw = Int.Int.neg(32n, w)
      %Equal.sym(Bool, Int.Radix.ok(r), True{}, RP.radix_ok(r, lo, hi)) :
        {Int.S32.read.if(_, r, SCon{Chr{45}, Int.Nar.show(r, U32{nw})}) == Some{U32{w}} : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Int.Nar.read.u(r, Int.S32.MIN(), Int.Nar.show(r, U32{nw})), Some{U32{nw}},
        nread(r, Int.S32.MIN(), U32{nw}, lo, hi, neg_le_min(31n, w, et))) :
        {Int.S32.read.neg(_) == Some{U32{w}} : Maybe<&2, U32>}
      Equal.cong(Word(32n), Maybe<&2, U32>, v => Some{U32{v}}, Int.Int.neg(32n, nw), w, negneg(32n, w, top_pos(31n, w, et)))

def Laws.i32_radix_inverse(r, a, lo, hi):
  match a:
    case Int.I32{U32{+w}}:
      %Equal.sym(Bool, Int.S32.is_neg(U32{w}), Bits.top(31n, w), S.neg32(w)) :
        {Int.I32.some(Int.S32.read(r, Int.S32.show.if(_, r, U32{w}))) == Some{Int.I32{U32{w}}} : Maybe<&2, Int.I32>}
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Int.I32>, Int.I32.some,
        Int.S32.read(r, Int.S32.show.if(Bits.top(31n, w), r, U32{w})), Some{U32{w}}, i32_case(Bits.top(31n, w), r, w, lo, hi, {==}))
