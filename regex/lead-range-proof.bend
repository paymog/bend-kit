import Base
import ./regex.bend as R
import ./lead-bit-proof.bend as B
import ./lead-table-proof.bend as T
import ./lead-scan-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The right shift of an all-ones word leaves an inclusive upper endpoint.
def upper(+n: Nat, +b: Nat, +j: Nat, hb: N.le(b, n)) ->
    {Nat.is_lt(Nat.add(Nat.sub(n, b), j), 1n+n) == Nat.is_le(j, b) : Bool}:
  match n b j:
    case 0n 0n 0n:
      {==}
    case 0n 0n 1n+q:
      S.below.zero(q)
    case 0n 1n+p _:
      Empty.absurd({Nat.is_lt(j, 1n) == Nat.is_le(j, 1n+p) : Bool}, N.internal_false_ne_true(hb))
    case 1n+p 0n _:
      %Equal.sym(Nat, Nat.sub(1n+p, 0n), 1n+p, N.sub_zero(1n+p)) :
        {Nat.is_lt(Nat.add(_, j), 2n+p) == Nat.is_le(j, 0n) : Bool}
      %N.sub_zero(p) : {Nat.is_lt(Nat.add(_, j), 1n+p) == Nat.is_le(j, 0n) : Bool}
      upper(p, 0n, j, N.zero_le(p))
    case 1n+p 1n+q 0n:
      %Equal.sym(Nat, Nat.add(Nat.sub(p, q), 0n), Nat.sub(p, q), N.add_zero(Nat.sub(p, q))) :
        {Nat.is_lt(_, 2n+p) == True{} : Bool}
      N.lt_of_le_of_lt(Nat.sub(p, q), p, 2n+p, N.sub_le(p, q), N.lt_trans(p, 1n+p, 2n+p, N.lt_succ_self(p), N.lt_succ_self(1n+p)))
    case 1n+p 1n+q 1n+r:
      %Equal.sym(Nat, Nat.add(Nat.sub(p, q), 1n+r), 1n+Nat.add(Nat.sub(p, q), r), N.add_succ(Nat.sub(p, q), r)) :
        {Nat.is_lt(_, 2n+p) == Nat.is_le(r, q) : Bool}
      upper(p, q, r, hb)

def and.true(+a: Bool) -> {Bool.and(a, True{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def left(+a: Nat, +j: Nat, +hj: N.lt(j, 32n)) ->
    {B.bit(32n, j, B.word(U32.shln(4294967295, a))) == Nat.is_le(a, j) : Bool}:
  +x = B.word(4294967295)
  +k = Nat.sub(j, a)
  +b = Nat.is_le(a, j)
  +v = B.bit(32n, k, x)
  %Equal.sym(Bool, B.bit(32n, j, B.word(U32.shln(4294967295, a))), Bool.and(b, v), B.shln(a, j, 4294967295, hj)) :
    {_ == b : Bool}
  %Equal.sym(Bool, v, Nat.is_lt(k, 32n), B.ones(32n, k)) : {Bool.and(b, _) == b : Bool}
  %Equal.sym(Bool, Nat.is_lt(k, 32n), True{}, N.lt_of_le_of_lt(k, j, 32n, N.sub_le(j, a), hj)) : {Bool.and(b, _) == b : Bool}
  and.true(b)

def right(+b: U32, +j: Nat, +hb: N.le(U32.to_nat(b), 31n)) ->
    {B.bit(32n, j, B.word(U32.shrn(4294967295, U32.to_nat(U32.sub(31, b))))) == Nat.is_le(j, U32.to_nat(b)) : Bool}:
  +s = U32.to_nat(U32.sub(31, b))
  +v = B.word(4294967295)
  %Equal.sym(Bool, B.bit(32n, j, B.word(U32.shrn(4294967295, s))), B.bit(32n, Nat.add(s, j), v), B.shrn(s, j, 4294967295)) :
    {_ == Nat.is_le(j, U32.to_nat(b)) : Bool}
  %Equal.sym(Bool, B.bit(32n, Nat.add(s, j), v), Nat.is_lt(Nat.add(s, j), 32n), B.ones(32n, Nat.add(s, j))) :
    {_ == Nat.is_le(j, U32.to_nat(b)) : Bool}
  %Equal.sym(Nat, s, Nat.sub(31n, U32.to_nat(b)), L.u32_sub_nat(31, b, hb)) :
    {Nat.is_lt(Nat.add(_, j), 32n) == Nat.is_le(j, U32.to_nat(b)) : Bool}
  upper(31n, U32.to_nat(b), j, hb)

def word.and(+x: U32, +y: U32) -> {B.word(U32.and(x, y)) == Word.and(32n, B.word(x), B.word(y)) : Word(32n)}:
  match x y:
    case U32{_} U32{_}:
      {==}

def mask(+a: U32, +b: U32, +j: Nat, hj: N.lt(j, 32n), hb: N.le(U32.to_nat(b), 31n)) ->
    {B.bit(32n, j, B.word(R.rng.mask(False{}, a, b))) == Bool.and(Nat.is_le(U32.to_nat(a), j), Nat.is_le(j, U32.to_nat(b))) : Bool}:
  +x = U32.shln(4294967295, U32.to_nat(a))
  +y = U32.shrn(4294967295, U32.to_nat(U32.sub(31, b)))
  +lo = Nat.is_le(U32.to_nat(a), j)
  +hi = Nat.is_le(j, U32.to_nat(b))
  %Equal.sym(Word(32n), B.word(U32.and(x, y)), Word.and(32n, B.word(x), B.word(y)), word.and(x, y)) : {B.bit(32n, j, _) == Bool.and(lo, hi) : Bool}
  %left(U32.to_nat(a), j, hj) : {B.bit(32n, j, Word.and(32n, B.word(x), B.word(y))) == Bool.and(_, hi) : Bool}
  %right(b, j, hb) : {B.bit(32n, j, Word.and(32n, B.word(x), B.word(y))) == Bool.and(B.bit(32n, j, B.word(x)), _) : Bool}
  B.and(32n, j, B.word(x), B.word(y))

def compare(+a: U32, +b: U32, +bit: Bool, e: {U32.is_lt(a, b) == bit : Bool}) ->
    {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == bit : Bool}:
  %L.u32_is_lt_nat(a, b) : {_ == bit : Bool}
  e

def below(+a: U32, +b: U32, e: {U32.is_lt(a, b) == True{} : Bool}) -> N.lt(U32.to_nat(a), U32.to_nat(b)):
  compare(a, b, True{}, e)

def above(+a: U32, +b: U32, e: {U32.is_lt(a, b) == False{} : Bool}) -> N.le(U32.to_nat(b), U32.to_nat(a)):
  N.le_of_not_lt(U32.to_nat(a), U32.to_nat(b), compare(a, b, False{}, e))

def strip(base: Nat, +l: Nat, +r: Nat) -> {Nat.is_le(Nat.add(base, l), Nat.add(base, r)) == Nat.is_le(l, r) : Bool}:
  match base:
    case 0n:
      {==}
    case 1n+p:
      strip(p, l, r)

def delta(+base: U32, +x: U32, +beneath: N.le(U32.to_nat(base), U32.to_nat(x))) ->
    {Nat.add(U32.to_nat(base), U32.to_nat(U32.sub(x, base))) == U32.to_nat(x) : Nat}:
  +b = U32.to_nat(base)
  +n = U32.to_nat(x)
  +de = Nat.sub(n, b)
  %Equal.sym(Nat, U32.to_nat(U32.sub(x, base)), de, L.u32_sub_nat(x, base, beneath)) : {Nat.add(b, _) == n : Nat}
  %Equal.sym(Nat, Nat.add(b, de), Nat.add(de, b), N.add_comm(b, de)) : {_ == n : Nat}
  N.sub_add_cancel(n, b, beneath)

def low.exact(+base: U32, +lo: U32, +j: Nat, h: N.le(U32.to_nat(base), U32.to_nat(lo))) ->
    {Nat.is_le(U32.to_nat(U32.sub(lo, base)), j) == Nat.is_le(U32.to_nat(lo), Nat.add(U32.to_nat(base), j)) : Bool}:
  %delta(base, lo, h) : {Nat.is_le(U32.to_nat(U32.sub(lo, base)), j) == Nat.is_le(_, Nat.add(U32.to_nat(base), j)) : Bool}
  Equal.sym(Bool, Nat.is_le(Nat.add(U32.to_nat(base), U32.to_nat(U32.sub(lo, base))), Nat.add(U32.to_nat(base), j)),
    Nat.is_le(U32.to_nat(U32.sub(lo, base)), j), strip(U32.to_nat(base), U32.to_nat(U32.sub(lo, base)), j))

def high.exact(+base: U32, +hi: U32, +j: Nat, h: N.le(U32.to_nat(base), U32.to_nat(hi))) ->
    {Nat.is_le(j, U32.to_nat(U32.sub(hi, base))) == Nat.is_le(Nat.add(U32.to_nat(base), j), U32.to_nat(hi)) : Bool}:
  %delta(base, hi, h) : {Nat.is_le(j, U32.to_nat(U32.sub(hi, base))) == Nat.is_le(Nat.add(U32.to_nat(base), j), _) : Bool}
  Equal.sym(Bool, Nat.is_le(Nat.add(U32.to_nat(base), j), Nat.add(U32.to_nat(base), U32.to_nat(U32.sub(hi, base)))),
    Nat.is_le(j, U32.to_nat(U32.sub(hi, base))), strip(U32.to_nat(base), j, U32.to_nat(U32.sub(hi, base))))

def max.pick(+a: U32, +b: U32) -> {U32.max(a, b) == Bool.pick(U32, U32.is_lt(a, b), b, a) : U32}:
  match a b:
    case U32{_} U32{_}:
      {==}

def low.pick(take: Bool, +base: U32, +lo: U32, +j: Nat, e: {U32.is_lt(lo, base) == take : Bool}) ->
    {Nat.is_le(U32.to_nat(U32.sub(Bool.pick(U32, take, base, lo), base)), j) ==
      Nat.is_le(U32.to_nat(lo), Nat.add(U32.to_nat(base), j)) : Bool}:
  match take:
    case False{}:
      low.exact(base, lo, j, above(lo, base, e))
    case True{}:
      +b = U32.to_nat(base)
      +l = U32.to_nat(lo)
      +n = Nat.add(b, j)
      +s = U32.to_nat(U32.sub(base, base))
      %Equal.sym(Nat, s, Nat.sub(b, b), L.u32_sub_nat(base, base, N.le_refl(b))) :
        {Nat.is_le(_, j) == Nat.is_le(l, n) : Bool}
      %Equal.sym(Nat, Nat.sub(b, b), 0n, N.sub_self(b)) : {Nat.is_le(_, j) == Nat.is_le(l, n) : Bool}
      %Equal.sym(Bool, Nat.is_le(0n, j), True{}, N.zero_le(j)) : {_ == Nat.is_le(l, n) : Bool}
      Equal.sym(Bool, Nat.is_le(l, n), True{}, N.le_trans(l, b, n, N.le_of_lt(l, b, below(lo, base, e)), N.le_add_right(b, j)))

def low.clip(+base: U32, +lo: U32, +j: Nat) ->
    {Nat.is_le(U32.to_nat(U32.sub(U32.max(lo, base), base)), j) == Nat.is_le(U32.to_nat(lo), Nat.add(U32.to_nat(base), j)) : Bool}:
  %Equal.sym(U32, U32.max(lo, base), Bool.pick(U32, U32.is_lt(lo, base), base, lo), max.pick(lo, base)) :
    {Nat.is_le(U32.to_nat(U32.sub(_, base)), j) == Nat.is_le(U32.to_nat(lo), Nat.add(U32.to_nat(base), j)) : Bool}
  low.pick(U32.is_lt(lo, base), base, lo, j, {==})

def high.clip(take: Bool, +base: U32, +top: U32, +hi: U32, +j: Nat, +hj: N.le(j, 31n),
    +end: {U32.to_nat(top) == Nat.add(U32.to_nat(base), 31n) : Nat},
    h: N.le(U32.to_nat(base), U32.to_nat(hi)), e: {U32.is_lt(hi, top) == take : Bool}) ->
    {Nat.is_le(j, U32.to_nat(U32.sub(Bool.pick(U32, take, hi, top), base))) ==
      Nat.is_le(Nat.add(U32.to_nat(base), j), U32.to_nat(hi)) : Bool}:
  match take:
    case True{}:
      high.exact(base, hi, j, h)
    case False{}:
      +b = U32.to_nat(base)
      +t = U32.to_nat(top)
      +n = Nat.add(b, j)
      +r = U32.to_nat(hi)
      +back = Equal.sym(Nat, t, Nat.add(b, 31n), end)
      base_top : N.le(b, t) = (%back : N.le(b, _); N.le_add_right(b, 31n))
      +le_top : N.le(n, t) = (%back : N.le(n, _); N.add_le_add_left(j, 31n, b, hj))
      %Equal.sym(Bool, Nat.is_le(n, r), True{}, N.le_trans(n, t, r, le_top, above(hi, top, e))) :
        {Nat.is_le(j, U32.to_nat(U32.sub(top, base))) == _ : Bool}
      %Equal.sym(Bool, Nat.is_le(j, U32.to_nat(U32.sub(top, base))), Nat.is_le(n, t), high.exact(base, top, j, base_top)) :
        {_ == True{} : Bool}
      le_top

def delta.fit(+base: U32, +top: U32, +x: U32, start: N.le(U32.to_nat(base), U32.to_nat(x)),
    end: {U32.to_nat(top) == Nat.add(U32.to_nat(base), 31n) : Nat}, fit: N.le(U32.to_nat(x), U32.to_nat(top))) ->
    N.le(U32.to_nat(U32.sub(x, base)), 31n):
  +b = U32.to_nat(base)
  +d = U32.to_nat(U32.sub(x, base))
  +last = Nat.add(b, 31n)
  %strip(b, d, 31n) : {_ == True{} : Bool}
  %Equal.sym(Nat, Nat.add(b, d), U32.to_nat(x), delta(base, x, start)) : N.le(_, last)
  %end : N.le(U32.to_nat(x), _)
  fit

def high.fit(take: Bool, +base: U32, +top: U32, +hi: U32, +h: N.le(U32.to_nat(base), U32.to_nat(hi)),
    +end: {U32.to_nat(top) == Nat.add(U32.to_nat(base), 31n) : Nat}, e: {U32.is_lt(hi, top) == take : Bool}) ->
    N.le(U32.to_nat(U32.sub(Bool.pick(U32, take, hi, top), base)), 31n):
  match take:
    case True{}:
      delta.fit(base, top, hi, h, end, N.le_of_lt(U32.to_nat(hi), U32.to_nat(top), below(hi, top, e)))
    case False{}:
      +b = U32.to_nat(base)
      +t = U32.to_nat(top)
      delta.fit(base, top, top,
        (%Equal.sym(Nat, t, Nat.add(b, 31n), end) : N.le(b, _); N.le_add_right(b, 31n)), end, N.le_refl(t))

def and.false(+a: Bool) -> {False{} == Bool.and(a, False{}) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def word.in(leftout: Bool, rightout: Bool, +base: U32, +top: U32, +lo: U32, +hi: U32, +j: Nat,
    +hj: N.lt(j, 32n), +end: {U32.to_nat(top) == Nat.add(U32.to_nat(base), 31n) : Nat},
    el: {U32.is_lt(hi, base) == leftout : Bool}, er: {U32.is_lt(top, lo) == rightout : Bool}) ->
    {B.bit(32n, j, B.word(R.rng.mask(Bool.or(leftout, rightout), U32.sub(U32.max(lo, base), base),
      U32.sub(Bool.pick(U32, U32.is_lt(hi, top), hi, top), base)))) ==
      Bool.and(Nat.is_le(U32.to_nat(lo), Nat.add(U32.to_nat(base), j)), Nat.is_le(Nat.add(U32.to_nat(base), j), U32.to_nat(hi))) : Bool}:
  match leftout rightout:
    case True{} _:
      +b = U32.to_nat(base)
      +n = Nat.add(b, j)
      +h = U32.to_nat(hi)
      +l = Nat.is_le(U32.to_nat(lo), n)
      %Equal.sym(Bool, Nat.is_le(n, h), False{}, N.not_le_of_lt(h, n, N.lt_of_lt_of_le(h, b, n, below(hi, base, el), N.le_add_right(b, j)))) :
        {B.bit(32n, j, B.word(0)) == Bool.and(l, _) : Bool}
      %Equal.sym(Bool, B.bit(32n, j, B.word(0)), False{}, B.zero(32n, j)) : {_ == Bool.and(l, False{}) : Bool}
      and.false(l)
    case False{} True{}:
      +b = U32.to_nat(base)
      +n = Nat.add(b, j)
      +t = U32.to_nat(top)
      +l = U32.to_nat(lo)
      nn : N.le(n, t) = (%Equal.sym(Nat, t, Nat.add(b, 31n), end) : N.le(n, _); N.add_le_add_left(j, 31n, b, N.le_of_lt_succ(j, 31n, hj)))
      %Equal.sym(Bool, Nat.is_le(l, n), False{}, N.not_le_of_lt(n, l, N.lt_of_le_of_lt(n, t, l, nn, below(top, lo, er)))) :
        {B.bit(32n, j, B.word(0)) == Bool.and(_, Nat.is_le(n, U32.to_nat(hi))) : Bool}
      B.zero(32n, j)
    case False{} False{}:
      +b = U32.to_nat(base)
      +n = Nat.add(b, j)
      +take = U32.is_lt(hi, top)
      +a = U32.sub(U32.max(lo, base), base)
      +z = U32.sub(Bool.pick(U32, take, hi, top), base)
      +w = B.bit(32n, j, B.word(R.rng.mask(False{}, a, z)))
      +inside = above(hi, base, el)
      %low.clip(base, lo, j) : {w == Bool.and(_, Nat.is_le(n, U32.to_nat(hi))) : Bool}
      %high.clip(take, base, top, hi, j, N.le_of_lt_succ(j, 31n, hj), end, inside, {==}) :
        {w == Bool.and(Nat.is_le(U32.to_nat(a), j), _) : Bool}
      mask(a, z, j, hj, high.fit(take, base, top, hi, inside, end, {==}))

def word(+base: U32, +lo: U32, +hi: U32, +c: U32, +j: Nat, hj: N.lt(j, 32n),
    end: {U32.to_nat(U32.add(base, 31)) == Nat.add(U32.to_nat(base), 31n) : Nat},
    loc: {Nat.add(U32.to_nat(base), j) == U32.to_nat(c) : Nat}) ->
    {B.bit(32n, j, B.word(R.rng.word(base, lo, hi))) == R.item.has(R.Rng{lo, hi}, c) : Bool}:
  +v = B.bit(32n, j, B.word(R.rng.word(base, lo, hi)))
  +top = U32.add(base, 31)
  %Equal.sym(Bool, U32.is_le(lo, c), Nat.is_le(U32.to_nat(lo), U32.to_nat(c)), L.u32_is_le_nat(lo, c)) :
    {v == Bool.and(_, U32.is_le(c, hi)) : Bool}
  %Equal.sym(Bool, U32.is_le(c, hi), Nat.is_le(U32.to_nat(c), U32.to_nat(hi)), L.u32_is_le_nat(c, hi)) :
    {v == Bool.and(Nat.is_le(U32.to_nat(lo), U32.to_nat(c)), _) : Bool}
  %loc : {v == Bool.and(Nat.is_le(U32.to_nat(lo), _), Nat.is_le(_, U32.to_nat(hi))) : Bool}
  word.in(U32.is_lt(hi, base), U32.is_lt(top, lo), base, top, lo, hi, j, hj, end, {==}, {==})

def AtRow(+k: U32, +j: Nat, +lo: U32, +hi: U32, +c: U32) -> Type:
  @_: N.lt(j, 32n) -> @_ : {Nat.add(Nat.mul(U32.to_nat(k), 32n), j) == U32.to_nat(c) : Nat} ->
    {B.bit(32n, j, B.word(R.asc.word(k, R.item.asc(R.Rng{lo, hi})))) == R.item.has(R.Rng{lo, hi}, c) : Bool}

def at.row(-k: U32, r: T.Row<k>, +j: Nat, +lo: U32, +hi: U32, +c: U32) -> AtRow(k, j, lo, hi, c):
  match r:
    case T.Row0{eq}:
      %Equal.sym(U32, k, 0, eq) : AtRow(_, j, lo, hi, c)
      fit => loc => word(0, lo, hi, c, j, fit, {==}, loc)
    case T.Row1{eq}:
      %Equal.sym(U32, k, 1, eq) : AtRow(_, j, lo, hi, c)
      fit => loc => word(32, lo, hi, c, j, fit, {==}, loc)
    case T.Row2{eq}:
      %Equal.sym(U32, k, 2, eq) : AtRow(_, j, lo, hi, c)
      fit => loc => word(64, lo, hi, c, j, fit, {==}, loc)
    case T.Row3{eq}:
      %Equal.sym(U32, k, 3, eq) : AtRow(_, j, lo, hi, c)
      fit => loc => word(96, lo, hi, c, j, fit, {==}, loc)

def range(+lo: U32, +hi: U32, +c: U32, h: N.lt(U32.to_nat(c), 128n)) ->
    {T.observe(c, R.item.asc(R.Rng{lo, hi})) == R.item.has(R.Rng{lo, hi}, c) : Bool}:
  at.row(U32.shrn(c, 5n), T.row(c, h), T.slot(c), lo, hi, c)(T.slot.fit(c))(T.index.nat(c))
