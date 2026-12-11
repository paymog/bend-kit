import Base
import ./int.bend as Int
import ./LAWS.bend as Laws
import ./add-proof.bend as Add
import ./div-core-proof.bend as Div
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def or_false(v: Bool) -> {Bool.or(v, False{}) == v : Bool}:
  match v:
    case False{}:
      {==}
    case True{}:
      {==}

def lt_not_eq(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case GT{}:
      {==}
    case EQ{}:
      Equal.sym(Bool, False{}, True{}, h)

# For a positive divisor b, dividing the wrapped product back by b recovers
# a exactly when reduction has not removed any multiple of the modulus.
def mul_test(+b: Nat, fits: Bool, +a: Nat, +r: Nat, +m: Nat,
  flag: {fits == Nat.is_lt(Nat.mul(a, b), m) : Bool},
  eq: {r == Nat.mod(Nat.mul(a, b), m) : Nat}, hr: N.lt(r, m)) ->
  {Bool.and(Bool.not(Nat.is_eq(b, 0n)), Bool.not(Nat.is_eq(Nat.div(r, b), a))) == Bool.not(fits) : Bool}:
  match b fits:
    case 0n _:
      +pos = N.lt_of_le_of_lt(0n, r, m, N.zero_le(r), hr)
      %Equal.sym(Bool, fits, Nat.is_lt(Nat.mul(a, 0n), m), flag) : {False{} == Bool.not(_) : Bool}
      %Equal.sym(Nat, Nat.mul(a, 0n), 0n, N.mul_zero(a)) : {False{} == Bool.not(Nat.is_lt(_, m)) : Bool}
      %Equal.sym(Bool, Nat.is_lt(0n, m), True{}, pos) : {False{} == Bool.not(_) : Bool}
      {==}
    case 1n+ +p True{}:
      +product = Nat.mul(a, 1n+p)
      +hp = Equal.sym(Bool, True{}, Nat.is_lt(product, m), flag)
      +same = Equal.trans(Nat, r, Nat.mod(product, m), product, eq, N.mod_eq_of_lt(product, m, hp))
      %Equal.sym(Nat, r, product, same) : {Bool.not(Nat.is_eq(Nat.div(_, 1n+p), a)) == False{} : Bool}
      %Equal.sym(Nat, Nat.div(product, 1n+p), a, N.mul_div_cancel(a, p)) : {Bool.not(Nat.is_eq(_, a)) == False{} : Bool}
      %Equal.sym(Bool, Nat.is_eq(a, a), True{}, N.is_eq_refl(a)) : {Bool.not(_) == False{} : Bool}
      {==}
    case 1n+ +p False{}:
      +b = {1n+p : Nat}
      +product = Nat.mul(a, b)
      +q = Nat.div(r, b)
      +too_big = N.le_of_not_lt(product, m, Equal.sym(Bool, False{}, Nat.is_lt(product, m), flag))
      +short = N.lt_of_mul_lt_mul_right(q, a, b,
        N.lt_of_le_of_lt(Nat.mul(q, b), r, product, N.div_mul_le_self(r, b), N.lt_of_lt_of_le(r, m, product, hr, too_big)))
      %Equal.sym(Bool, Nat.is_eq(q, a), False{}, lt_not_eq(Nat.cmp(q, a), short)) : {Bool.not(_) == True{} : Bool}
      {==}

def word_eq_nat(+n: Nat, +x: Word(n), +y: Word(n)) ->
  {Int.Int.is_eq(n, x, y) == Nat.is_eq(Word.to_nat(n, x), Word.to_nat(n, y)) : Bool}:
  Equal.cong(Cmp, Bool, Cmp.is_eq, Word.cmp(n, x, y), Nat.cmp(Word.to_nat(n, x), Word.to_nat(n, y)), L.word_cmp_nat(n, x, y))

def div_nat(+n: Nat, +x: Word(n), +y: Word(n),
  proof: {Word.to_nat(n, Int.Int.div(n, False{}, x, y)) == Nat.div(Word.to_nat(n, x), Word.to_nat(n, y)) : Nat} &
    {Word.to_nat(n, Int.Int.mod(n, False{}, x, y)) == Nat.mod(Word.to_nat(n, x), Word.to_nat(n, y)) : Nat}) ->
  {Word.to_nat(n, Int.Int.div(n, False{}, x, y)) == Nat.div(Word.to_nat(n, x), Word.to_nat(n, y)) : Nat}:
  (quotient, remainder) = proof
  quotient

def mul_overflow(+n: Nat, +x: Word(n), +y: Word(n)) ->
  {Bool.or(Bool.and(Bool.not(Int.Int.is_zero(n, y)),
    Bool.not(Int.Int.is_eq(n, Int.Int.div(n, False{}, Word.mul(n, x, y), y), x))), False{}) ==
    Bool.not(Nat.is_lt(Nat.mul(Word.to_nat(n, x), Word.to_nat(n, y)), L.pow2(n))) : Bool}:
  +r = Word.mul(n, x, y)
  +a = Word.to_nat(n, x)
  +b = Word.to_nat(n, y)
  +rv = Word.to_nat(n, r)
  +m = L.pow2(n)
  +q = Int.Int.div(n, False{}, r, y)
  +f = Bool.not(Nat.is_lt(Nat.mul(a, b), m))
  %Equal.sym(Bool, Int.Int.is_zero(n, y), Nat.is_eq(b, 0n), Div.word_zero_test(n, y)) :
    {Bool.or(Bool.and(Bool.not(_), Bool.not(Int.Int.is_eq(n, q, x))), False{}) == f : Bool}
  %Equal.sym(Bool, Int.Int.is_eq(n, q, x), Nat.is_eq(Word.to_nat(n, q), a), word_eq_nat(n, q, x)) :
    {Bool.or(Bool.and(Bool.not(Nat.is_eq(b, 0n)), Bool.not(_)), False{}) == f : Bool}
  %Equal.sym(Nat, Word.to_nat(n, q), Nat.div(rv, b),
    div_nat(n, r, y, Div.word_divmod_case(Int.Int.is_zero(n, y), n, r, y, Div.word_zero_test(n, y)))) :
    {Bool.or(Bool.and(Bool.not(Nat.is_eq(b, 0n)), Bool.not(Nat.is_eq(_, a))), False{}) == f : Bool}
  +test = Bool.and(Bool.not(Nat.is_eq(b, 0n)), Bool.not(Nat.is_eq(Nat.div(rv, b), a)))
  Equal.trans(Bool, Bool.or(test, False{}), test, f, or_false(test),
    mul_test(b, Nat.is_lt(Nat.mul(a, b), m), a, rv, m, {==}, L.word_mul_mod(n, x, y), L.word_to_nat_lt(n, r)))

def Laws.u64_mul_overflow_nat(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      +a = {Int.U64{x} : Int.U64}
      +b = {Int.U64{y} : Int.U64}
      +w = Word.mul(64n, x, y)
      +f = Bool.or(Bool.and(Bool.not(Int.Int.is_zero(64n, y)),
        Bool.not(Int.Int.is_eq(64n, Int.Int.div(64n, False{}, w, y), x))), False{})
      +product = Nat.mul(Int.U64.to_nat(a), Int.U64.to_nat(b))
      +m = L.pow2(64n)
      %Add.add_overflow_wrap(product, Nat.mul(Word.to_nat(64n, x), Word.to_nat(64n, y)), m, f,
        {==}, mul_overflow(64n, x, y)) :
        {Int.U64.checked_mul(a, b) == Laws.checked_value(Int.U64, _, Int.U64.mul(a, b)) : Maybe<&2, Int.U64>} &
        {Int.U64.saturating_mul(a, b) == Bool.pick(Int.U64, _, Int.U64.MAX(), Int.U64.mul(a, b)) : Int.U64}
      Add.add_choice(f, w)
