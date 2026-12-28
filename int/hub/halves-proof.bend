# Generated from int/halves-proof.bend by python3 scripts/gen-int-hub-proof.py.
import Base
import bend-kit-int@0.3.0.0/int.bend as New
import ../word-model.bend as M
import ./append-proof.bend as A
import ../carry-proof.bend as Carry
import ../../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The bits of two U32 halves, lowest first. Each lemma shows that a W64
# operation computes the bit-list operation of the same name.
def word(w: New.W64) -> Word(64n):
  match w:
    case New.W64{U32{hi}, U32{lo}}:
      A.append(32n, 32n, lo, hi)

def ref_not(a: New.W64) -> {word(New.W64.not(a)) == Word.not(64n, word(a)) : Word(64n)}:
  match a:
    case New.W64{U32{+h}, U32{+l}}:
      Equal.sym(Word(64n), Word.not(64n, A.append(32n, 32n, l, h)), A.append(32n, 32n, Word.not(32n, l), Word.not(32n, h)),
        A.not(32n, 32n, l, h))

def ref_and(a: New.W64, b: New.W64) -> {word(New.W64.and(a, b)) == Word.and(64n, word(a), word(b)) : Word(64n)}:
  match a b:
    case New.W64{U32{+h}, U32{+l}} New.W64{U32{+i}, U32{+m}}:
      Equal.sym(Word(64n), Word.and(64n, A.append(32n, 32n, l, h), A.append(32n, 32n, m, i)),
        A.append(32n, 32n, Word.and(32n, l, m), Word.and(32n, h, i)), A.and(32n, 32n, l, h, m, i))

def ref_or(a: New.W64, b: New.W64) -> {word(New.W64.or(a, b)) == Word.or(64n, word(a), word(b)) : Word(64n)}:
  match a b:
    case New.W64{U32{+h}, U32{+l}} New.W64{U32{+i}, U32{+m}}:
      Equal.sym(Word(64n), Word.or(64n, A.append(32n, 32n, l, h), A.append(32n, 32n, m, i)),
        A.append(32n, 32n, Word.or(32n, l, m), Word.or(32n, h, i)), A.or(32n, 32n, l, h, m, i))

def ref_xor(a: New.W64, b: New.W64) -> {word(New.W64.xor(a, b)) == Word.xor(64n, word(a), word(b)) : Word(64n)}:
  match a b:
    case New.W64{U32{+h}, U32{+l}} New.W64{U32{+i}, U32{+m}}:
      Equal.sym(Word(64n), Word.xor(64n, A.append(32n, 32n, l, h), A.append(32n, 32n, m, i)),
        A.append(32n, 32n, Word.xor(32n, l, m), Word.xor(32n, h, i)), A.xor(32n, 32n, l, h, m, i))

def ref_ucmp(a: New.W64, b: New.W64) -> {New.W64.ucmp(a, b) == Word.cmp(64n, word(a), word(b)) : Cmp}:
  match a b:
    case New.W64{U32{+h}, U32{+l}} New.W64{U32{+i}, U32{+m}}:
      Equal.sym(Cmp, Word.cmp(64n, A.append(32n, 32n, l, h), A.append(32n, 32n, m, i)),
        New.W64.cmp.then(Word.cmp(32n, h, i), Word.cmp(32n, l, m)), A.cmp(32n, 32n, l, h, m, i))

# Addition
# --------

def inc_adc(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.inc(n, Word.adc(n, a, b, False{}, False{})) == Word.adc(n, a, b, False{}, True{}) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+p WCon{False{}, t} WCon{False{}, u}:
      {==}
    case 1n+ +p WCon{False{}, +t} WCon{True{}, +u}:
      A.con(p, False{}, Word.inc(p, Word.adc(p, t, u, False{}, False{})), Word.adc(p, t, u, False{}, True{}), inc_adc(p, t, u))
    case 1n+ +p WCon{True{}, +t} WCon{False{}, +u}:
      A.con(p, False{}, Word.inc(p, Word.adc(p, t, u, False{}, False{})), Word.adc(p, t, u, False{}, True{}), inc_adc(p, t, u))
    case 1n+p WCon{True{}, t} WCon{True{}, u}:
      {==}

def carry_in(+x: Word(32n), +y: Word(32n), c: Bool) ->
  {U32{Word.adc(32n, x, y, False{}, c)} == U32.add(U32.add(U32{x}, U32{y}), New.W64.bit(c)) : U32}:
  match c:
    case False{}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.add(32n, x, y), Word.adc(32n, Word.add(32n, x, y), Word.zero(32n), False{}, False{}),
        Equal.sym(Word(32n), Word.adc(32n, Word.add(32n, x, y), Word.zero(32n), False{}, False{}), Word.add(32n, x, y),
          L.adc_zero(32n, Word.add(32n, x, y), False{})))
    case True{}:
      Equal.trans(U32, U32{Word.adc(32n, x, y, False{}, True{})}, U32{Word.inc(32n, Word.add(32n, x, y))}, U32.add(U32{Word.add(32n, x, y)}, 1),
        Equal.cong(Word(32n), U32, w => U32{w}, Word.adc(32n, x, y, False{}, True{}), Word.inc(32n, Word.add(32n, x, y)),
          Equal.sym(Word(32n), Word.inc(32n, Word.add(32n, x, y)), Word.adc(32n, x, y, False{}, True{}), inc_adc(32n, x, y))),
        Equal.sym(U32, U32.add(U32{Word.add(32n, x, y)}, 1), U32{Word.inc(32n, Word.add(32n, x, y))}, L.u32_add_one(U32{Word.add(32n, x, y)})))

# The carry is set exactly when the full sum s reaches m.
def carry_out(c: Bool, +r: Nat, +m: Nat, +s: Nat, hr: N.lt(r, m), +e: {Nat.add(r, L.scale(c, m)) == s : Nat}) ->
  {c == Bool.not(Nat.is_lt(s, m)) : Bool}:
  match c:
    case False{}:
      %e : {False{} == Bool.not(Nat.is_lt(_, m)) : Bool}
      %N.add_zero_sym(r) : {False{} == Bool.not(Nat.is_lt(_, m)) : Bool}
      %Equal.sym(Bool, Nat.is_lt(r, m), True{}, hr) : {False{} == Bool.not(_) : Bool}
      {==}
    case True{}:
      %e : {True{} == Bool.not(Nat.is_lt(_, m)) : Bool}
      %Equal.sym(Bool, Nat.is_lt(Nat.add(r, m), m), False{}, N.not_lt_of_le(m, Nat.add(r, m), N.le_add_left(m, r))) :
        {True{} == Bool.not(_) : Bool}
      {==}

def add_carry(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {Cmp.is_lt(Word.cmp(n, Word.add(n, a, b), a)) == L.carry(n, a, b, False{}) : Bool}:
  +s = Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))
  Equal.trans(Bool, Cmp.is_lt(Word.cmp(n, Word.add(n, a, b), a)), Bool.not(Nat.is_lt(s, L.pow2(n))), L.carry(n, a, b, False{}),
    Carry.word_add_overflow(n, a, b),
    Equal.sym(Bool, L.carry(n, a, b, False{}), Bool.not(Nat.is_lt(s, L.pow2(n))),
      carry_out(L.carry(n, a, b, False{}), Word.to_nat(n, Word.add(n, a, b)), L.pow2(n), s,
        L.word_to_nat_lt(n, Word.add(n, a, b)), L.word_adc_nat(n, a, b, False{}))))

def halves_add(+ah: Word(32n), +al: Word(32n), +bh: Word(32n), +bl: Word(32n)) ->
  {word(New.W64.add(New.W64{U32{ah}, U32{al}}, New.W64{U32{bh}, U32{bl}})) ==
    A.append(32n, 32n, Word.add(32n, al, bl), Word.adc(32n, ah, bh, False{}, L.carry(32n, al, bl, False{}))) : Word(64n)}:
  +lo = Word.add(32n, al, bl)
  %Equal.sym(Bool, Cmp.is_lt(Word.cmp(32n, lo, al)), L.carry(32n, al, bl, False{}), add_carry(32n, al, bl)) :
    {word(New.W64{U32.add(U32.add(U32{ah}, U32{bh}), New.W64.bit(_)), U32{lo}}) ==
      A.append(32n, 32n, lo, Word.adc(32n, ah, bh, False{}, L.carry(32n, al, bl, False{}))) : Word(64n)}
  %carry_in(ah, bh, L.carry(32n, al, bl, False{})) :
    {word(New.W64{_, U32{lo}}) == A.append(32n, 32n, lo, Word.adc(32n, ah, bh, False{}, L.carry(32n, al, bl, False{}))) : Word(64n)}
  {==}

def ref_add(a: New.W64, b: New.W64) -> {word(New.W64.add(a, b)) == Word.add(64n, word(a), word(b)) : Word(64n)}:
  match a b:
    case New.W64{U32{+ah}, U32{+al}} New.W64{U32{+bh}, U32{+bl}}:
      %Equal.sym(Word(64n), Word.adc(64n, A.append(32n, 32n, al, ah), A.append(32n, 32n, bl, bh), False{}, False{}),
        A.append(32n, 32n, Word.add(32n, al, bl), Word.adc(32n, ah, bh, False{}, L.carry(32n, al, bl, False{}))),
        A.adc(32n, 32n, al, ah, bl, bh, False{})) :
        {word(New.W64.add(New.W64{U32{ah}, U32{al}}, New.W64{U32{bh}, U32{bl}})) == _ : Word(64n)}
      halves_add(ah, al, bh, bl)

# Subtraction
# -----------

def ge_not_lt(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def borrow_nat(+a: Nat, +b: Nat, +nb: Nat, +m: Nat, hn: {1n+Nat.add(nb, b) == m : Nat}) ->
  {Nat.is_lt(1n+Nat.add(a, nb), m) == Nat.is_lt(a, b) : Bool}:
  %hn : {Nat.is_lt(1n+Nat.add(a, nb), _) == Nat.is_lt(a, b) : Bool}
  %N.add_comm(b, nb) : {Nat.is_lt(Nat.add(a, nb), _) == Nat.is_lt(a, b) : Bool}
  N.add_lt_add_iff_right_sym(a, b, nb)

def sub_carry(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {Cmp.is_ge(Word.cmp(n, a, b)) == L.carry(n, a, Word.not(n, b), True{}) : Bool}:
  +an = Word.to_nat(n, a)
  +bn = Word.to_nat(n, b)
  +nb = Word.to_nat(n, Word.not(n, b))
  +m = L.pow2(n)
  +c = L.carry(n, a, Word.not(n, b), True{})
  Equal.trans(Bool, Cmp.is_ge(Word.cmp(n, a, b)), Bool.not(Nat.is_lt(an, bn)), c,
    Equal.trans(Bool, Cmp.is_ge(Word.cmp(n, a, b)), Bool.not(Cmp.is_lt(Word.cmp(n, a, b))), Bool.not(Nat.is_lt(an, bn)),
      ge_not_lt(Word.cmp(n, a, b)),
      Equal.cong(Cmp, Bool, v => Bool.not(Cmp.is_lt(v)), Word.cmp(n, a, b), Nat.cmp(an, bn), L.word_cmp_nat(n, a, b))),
    (%borrow_nat(an, bn, nb, m, L.word_not_nat(n, b)) : {Bool.not(_) == c : Bool}
      Equal.sym(Bool, c, Bool.not(Nat.is_lt(1n+Nat.add(an, nb), m)),
        carry_out(c, Word.to_nat(n, Word.adc(n, a, Word.not(n, b), False{}, True{})), m, 1n+Nat.add(an, nb),
          L.word_to_nat_lt(n, Word.adc(n, a, Word.not(n, b), False{}, True{})), L.word_adc_nat(n, a, Word.not(n, b), True{})))))

def halves_sub(+ah: Word(32n), +al: Word(32n), +bh: Word(32n), +bl: Word(32n)) ->
  {word(New.W64.sub(New.W64{U32{ah}, U32{al}}, New.W64{U32{bh}, U32{bl}})) ==
    A.append(32n, 32n, Word.adc(32n, al, Word.not(32n, bl), False{}, True{}),
      Word.adc(32n, ah, Word.not(32n, bh), False{}, L.carry(32n, al, Word.not(32n, bl), True{}))) : Word(64n)}:
  +c = L.carry(32n, al, Word.not(32n, bl), True{})
  %L.word_sub_not(32n, al, bl, True{}) :
    {word(New.W64.sub(New.W64{U32{ah}, U32{al}}, New.W64{U32{bh}, U32{bl}})) ==
      A.append(32n, 32n, _, Word.adc(32n, ah, Word.not(32n, bh), False{}, c)) : Word(64n)}
  %Equal.sym(Bool, Cmp.is_ge(Word.cmp(32n, al, bl)), c, sub_carry(32n, al, bl)) :
    {word(New.W64{U32.add(U32.add(U32{ah}, U32{Word.not(32n, bh)}), New.W64.bit(_)), U32{Word.sub(32n, al, bl)}}) ==
      A.append(32n, 32n, Word.sub(32n, al, bl), Word.adc(32n, ah, Word.not(32n, bh), False{}, c)) : Word(64n)}
  %carry_in(ah, Word.not(32n, bh), c) :
    {word(New.W64{_, U32{Word.sub(32n, al, bl)}}) ==
      A.append(32n, 32n, Word.sub(32n, al, bl), Word.adc(32n, ah, Word.not(32n, bh), False{}, c)) : Word(64n)}
  {==}

def ref_sub(a: New.W64, b: New.W64) -> {word(New.W64.sub(a, b)) == Word.sub(64n, word(a), word(b)) : Word(64n)}:
  match a b:
    case New.W64{U32{+ah}, U32{+al}} New.W64{U32{+bh}, U32{+bl}}:
      +x = A.append(32n, 32n, al, ah)
      +y = A.append(32n, 32n, bl, bh)
      +lhs = word(New.W64.sub(New.W64{U32{ah}, U32{al}}, New.W64{U32{bh}, U32{bl}}))
      %Equal.sym(Word(64n), Word.sub(64n, x, y), Word.adc(64n, x, Word.not(64n, y), False{}, True{}), L.word_sub_not(64n, x, y, True{})) :
        {lhs == _ : Word(64n)}
      %Equal.sym(Word(64n), Word.not(64n, y), A.append(32n, 32n, Word.not(32n, bl), Word.not(32n, bh)), A.not(32n, 32n, bl, bh)) :
        {lhs == Word.adc(64n, x, _, False{}, True{}) : Word(64n)}
      %Equal.sym(Word(64n), Word.adc(64n, x, A.append(32n, 32n, Word.not(32n, bl), Word.not(32n, bh)), False{}, True{}),
        A.append(32n, 32n, Word.adc(32n, al, Word.not(32n, bl), False{}, True{}),
          Word.adc(32n, ah, Word.not(32n, bh), False{}, L.carry(32n, al, Word.not(32n, bl), True{}))),
        A.adc(32n, 32n, al, ah, Word.not(32n, bl), Word.not(32n, bh), True{})) :
        {lhs == _ : Word(64n)}
      halves_sub(ah, al, bh, bl)

def ref_neg(a: New.W64) -> {word(New.W64.neg(a)) == M.Int.neg(64n, word(a)) : Word(64n)}:
  ref_sub(New.W64{0, 0}, a)

def ref_neg_if(c: Bool, a: New.W64) -> {word(New.W64.neg_if(c, a)) == M.Int.neg_if(64n, c, word(a)) : Word(64n)}:
  match c:
    case True{}:
      ref_neg(a)
    case False{}:
      {==}

# Back to halves
# --------------

# The 64-bit laws, carried from the bit-list model to the two halves.
def low_word(k: Nat, -m: Nat, w: Word(Nat.add(k, m))) -> Word(k):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          WCon{b, low_word(p, m, t)}

def high_word(k: Nat, -m: Nat, w: Word(Nat.add(k, m))) -> Word(m):
  match k:
    case 0n:
      w
    case 1n+p:
      match w:
        case WCon{b, t}:
          high_word(p, m, t)

def low_append(k: Nat, +m: Nat, a: Word(k), +b: Word(m)) -> {low_word(k, m, A.append(k, m, a, b)) == a : Word(k)}:
  match k a:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{+x, +t}:
      A.con(p, x, low_word(p, m, A.append(p, m, t, b)), t, low_append(p, m, t, b))

def high_append(k: Nat, +m: Nat, a: Word(k), +b: Word(m)) -> {high_word(k, m, A.append(k, m, a, b)) == b : Word(m)}:
  match k a:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{x, +t}:
      high_append(p, m, t, b)

def halves(+w: Word(64n)) -> New.W64:
  New.W64{U32{high_word(32n, 32n, w)}, U32{low_word(32n, 32n, w)}}

def halves_word(w: New.W64) -> {halves(word(w)) == w : New.W64}:
  match w:
    case New.W64{U32{+h}, U32{+l}}:
      %Equal.sym(Word(32n), high_word(32n, 32n, A.append(32n, 32n, l, h)), h, high_append(32n, 32n, l, h)) :
        {New.W64{U32{_}, U32{low_word(32n, 32n, A.append(32n, 32n, l, h))}} == New.W64{U32{h}, U32{l}} : New.W64}
      %Equal.sym(Word(32n), low_word(32n, 32n, A.append(32n, 32n, l, h)), l, low_append(32n, 32n, l, h)) :
        {New.W64{U32{h}, U32{_}} == New.W64{U32{h}, U32{l}} : New.W64}
      {==}

def append_split(k: Nat, +m: Nat, w: Word(Nat.add(k, m))) -> {A.append(k, m, low_word(k, m, w), high_word(k, m, w)) == w : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      {==}
    case 1n+ +p:
      match w:
        case WCon{+x, +t}:
          A.con(Nat.add(p, m), x, A.append(p, m, low_word(p, m, t), high_word(p, m, t)), t, append_split(p, m, t))

def word_halves(+w: Word(64n)) -> {word(halves(w)) == w : Word(64n)}:
  append_split(32n, 32n, w)
