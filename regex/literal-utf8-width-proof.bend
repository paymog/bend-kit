import Base
import ./regex.bend as R
import ./literal-utf8-atom-proof.bend as Atom
import ./byte-boundary-partition-proof.bend as Width
import ../encoding/utf8-arithmetic-proof.bend as A
import ../bytes/canonical-model.bend as M
import ../bits/field-proof.bend as W
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def w3(mid: Bool) -> U32:
  Bool.pick(U32, mid, 3, 4)

def w2(small: Bool, mid: Bool) -> U32:
  Bool.pick(U32, small, 2, w3(mid))

def w1(ascii: Bool, small: Bool, mid: Bool) -> U32:
  Bool.pick(U32, ascii, 1, w2(small, mid))

def max4(ascii: Bool, small: Bool, mid: Bool) -> N.le(U32.to_nat(w1(ascii, small, mid)), 4n):
  match ascii small mid:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def max2(ascii: Bool, +mid: Bool) -> N.le(U32.to_nat(w1(ascii, True{}, mid)), 2n):
  match ascii:
    case True{}:
      {==}
    case False{}:
      {==}

def max3(ascii: Bool, small: Bool) -> N.le(U32.to_nat(w1(ascii, small, True{})), 3n):
  match ascii small:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def fits.three(mid: Bool, +hi: U32, +c: U32, test: {U32.is_lt(hi, 65536) == mid : Bool}, le: {U32.is_le(c, hi) == True{} : Bool}) ->
    N.le(U32.to_nat(R.u8w(c)), U32.to_nat(w3(mid))):
  match mid:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(c, 65536), True{}, A.le.under(c, hi, 65536, le, test)) : N.le(U32.to_nat(w1(U32.is_lt(c, 128), U32.is_lt(c, 2048), _)), 3n)
      max3(U32.is_lt(c, 128), U32.is_lt(c, 2048))
    case False{}:
      max4(U32.is_lt(c, 128), U32.is_lt(c, 2048), U32.is_lt(c, 65536))

def fits.two(small: Bool, +hi: U32, +c: U32, test: {U32.is_lt(hi, 2048) == small : Bool}, le: {U32.is_le(c, hi) == True{} : Bool}) ->
    N.le(U32.to_nat(R.u8w(c)), U32.to_nat(w2(small, U32.is_lt(hi, 65536)))):
  match small:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(c, 2048), True{}, A.le.under(c, hi, 2048, le, test)) : N.le(U32.to_nat(w1(U32.is_lt(c, 128), _, U32.is_lt(c, 65536))), 2n)
      max2(U32.is_lt(c, 128), U32.is_lt(c, 65536))
    case False{}:
      fits.three(U32.is_lt(hi, 65536), hi, c, {==}, le)

def fits.one(ascii: Bool, +hi: U32, +c: U32, test: {U32.is_lt(hi, 128) == ascii : Bool}, le: {U32.is_le(c, hi) == True{} : Bool}) ->
    N.le(U32.to_nat(R.u8w(c)), U32.to_nat(w1(ascii, U32.is_lt(hi, 2048), U32.is_lt(hi, 65536)))):
  match ascii:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(c, 128), True{}, A.le.under(c, hi, 128, le, test)) : N.le(U32.to_nat(w1(_, U32.is_lt(c, 2048), U32.is_lt(c, 65536))), 1n)
      {==}
    case False{}:
      fits.two(U32.is_lt(hi, 2048), hi, c, {==}, le)

def max.hi(+c: U32, +hi: U32, +acc: U32, le: {U32.is_le(c, hi) == True{} : Bool}) ->
    N.le(U32.to_nat(R.u8w(c)), U32.to_nat(U32.max(acc, R.u8w(hi)))):
  +h = R.u8w(hi)
  +m = U32.max(acc, h)
  N.le_trans(U32.to_nat(R.u8w(c)), U32.to_nat(h), U32.to_nat(m), fits.one(U32.is_lt(hi, 128), hi, c, {==}, le), A.le.nat(h, m, L.u32_le_max_r(acc, h)))

def max.acc(+c: U32, +hi: U32, +acc: U32, old: N.le(U32.to_nat(R.u8w(c)), U32.to_nat(acc))) ->
    N.le(U32.to_nat(R.u8w(c)), U32.to_nat(U32.max(acc, R.u8w(hi)))):
  +h = R.u8w(hi)
  +m = U32.max(acc, h)
  N.le_trans(U32.to_nat(R.u8w(c)), U32.to_nat(acc), U32.to_nat(m), old, A.le.nat(acc, m, L.u32_le_max_l(acc, h)))

def stayed(already: Bool, +c: U32, +hi: U32, +acc: U32,
    held: {already || Nat.is_le(U32.to_nat(R.u8w(c)), U32.to_nat(acc)) == True{} : Bool}) ->
    {already || Nat.is_le(U32.to_nat(R.u8w(c)), U32.to_nat(U32.max(acc, R.u8w(hi)))) == True{} : Bool}:
  match already:
    case True{}:
      {==}
    case False{}:
      max.acc(c, hi, acc, held)

def either(found: Bool, +lo: U32, +hi: U32, +c: U32, +tail: List<&2, R.Item>, +acc: U32,
    eq: {(U32.is_le(lo, c) && U32.is_le(c, hi)) == found : Bool},
    held: {(found || R.items.has(tail, c)) || Nat.is_le(U32.to_nat(R.u8w(c)), U32.to_nat(acc)) == True{} : Bool}) ->
    {R.items.has(tail, c) || Nat.is_le(U32.to_nat(R.u8w(c)), U32.to_nat(U32.max(acc, R.u8w(hi)))) == True{} : Bool}:
  match found:
    case True{}:
      +fit = max.hi(c, hi, acc, M.and_right(U32.is_le(lo, c), U32.is_le(c, hi), eq))
      %Equal.sym(Bool, Nat.is_le(U32.to_nat(R.u8w(c)), U32.to_nat(U32.max(acc, R.u8w(hi)))), True{}, fit) : {R.items.has(tail, c) || _ == True{} : Bool}
      B.or_true(R.items.has(tail, c))
    case False{}:
      +test = R.items.has(tail, c)
      stayed(test, c, hi, acc, held)

def items(xs: List<&2, R.Item>, +c: U32, +acc: U32,
    held: {R.items.has(xs, c) || Nat.is_le(U32.to_nat(R.u8w(c)), U32.to_nat(acc)) == True{} : Bool}) ->
    N.le(U32.to_nat(R.u8w(c)), U32.to_nat(R.items.w(xs, acc))):
  match xs:
    case Nil{}:
      held
    case Con{R.Rng{+lo, +hi}, +tail}:
      items(tail, c, U32.max(acc, R.u8w(hi)), either(U32.is_le(lo, c) && U32.is_le(c, hi), lo, hi, c, tail, acc, {==}, held))
    case Con{R.Prop{_, _}, _}:
      max4(U32.is_lt(c, 128), U32.is_lt(c, 2048), U32.is_lt(c, 65536))
    case Con{R.Fold{_, _}, _}:
      max4(U32.is_lt(c, 128), U32.is_lt(c, 2048), U32.is_lt(c, 65536))

def positive(+xs: List<&2, R.Item>, +c: U32, held: {R.items.has(xs, c) == True{} : Bool}) ->
    N.le(String.length(Atom.octets(c)), U32.to_nat(R.items.w(xs, 1))):
  +hit = R.items.has(xs, c)
  +fit = Nat.is_le(U32.to_nat(R.u8w(c)), 1n)
  %Width.width.nat(c) : N.le(_, U32.to_nat(R.items.w(xs, 1)))
  items(xs, c, 1, (%Equal.sym(Bool, hit, True{}, held) : {_ || fit == True{} : Bool}; {==}))

def negative(+c: U32) -> N.le(String.length(Atom.octets(c)), 4n):
  %Width.width.nat(c) : N.le(_, 4n)
  max4(U32.is_lt(c, 128), U32.is_lt(c, 2048), U32.is_lt(c, 65536))

def room(+c: U32) -> N.lt(String.length(Atom.octets(c)), L.pow2(32n)):
  N.lt_of_le_of_lt(String.length(Atom.octets(c)), L.pow2(3n), L.pow2(32n),
    N.le_trans(String.length(Atom.octets(c)), 4n, L.pow2(3n), negative(c), {==}), W.pow2_lt(3n, 32n, {==}))
