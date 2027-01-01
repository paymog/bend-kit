import Base
import ./tar.bend as Tar
import ./pax-decimal-proof.bend as Dec
import ../bytes/decimal-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def le_nat(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> N.le(U32.to_nat(a), U32.to_nat(b)):
  %L.u32_is_le_nat(a, b) : {_ == True{} : Bool}
  h

def lt_nat(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> N.lt(U32.to_nat(a), U32.to_nat(b)):
  %L.u32_is_lt_nat(a, b) : {_ == True{} : Bool}
  h

def lt_word(+a: U32, +b: U32, h: N.lt(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_lt(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), L.u32_is_lt_nat(a, b)) : {_ == True{} : Bool}
  h

def le_trans(+a: U32, +b: U32, +c: U32, x: {U32.is_le(a, b) == True{} : Bool}, y: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  Dec.le.word(a, c, N.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), le_nat(a, b, x), le_nat(b, c, y)))

def quotient_le(+v: U32) -> {U32.is_le(D.quotient(v), v) == True{} : Bool}:
  Dec.le.word(D.quotient(v), v,
    (%Equal.sym(Nat, U32.to_nat(D.quotient(v)), Nat.div(U32.to_nat(v), 10n), L.u32_div_nat(v, 10, {==})) : N.le(_, U32.to_nat(v));
     N.div_le_self(U32.to_nat(v), 10n)))

def divide_le_self(f: Nat, +v: U32) -> {U32.is_le(D.divide(f, v), v) == True{} : Bool}:
  match f:
    case 0n: Dec.le.word(v, v, N.le_refl(U32.to_nat(v)))
    case 1n+ +k:
      le_trans(D.divide(k, D.quotient(v)), D.quotient(v), v, divide_le_self(k, D.quotient(v)), quotient_le(v))

def Plus(f: Nat, +c: U32) -> U32:
  match f:
    case 0n: c
    case 1n+k: Plus(k, U32.add(c, 1))

def enough(f: Nat, +v: U32) -> Bool:
  match f:
    case 0n: True{}
    case 1n+k: U32.is_le(10, D.divide(k, v))

def Lower(+f: Nat, +v: U32) -> Type:
  {enough(f, v) == True{} : Bool}

def stop(f: Nat, +v: U32, +c: U32, +small: {U32.is_lt(v, 10) == True{} : Bool}) -> {Tar.digits.go(f, v, c) == c : U32}:
  match f:
    case 0n: {==}
    case 1n+k:
      %Equal.sym(Bool, U32.is_le(10, v), False{}, Dec.threshold(True{}, v, small)) :
        {Tar.digits.go(k, D.quotient(v), Bool.pick(U32, _, U32.add(c, 1), c)) == c : U32}
      %Equal.sym(U32, D.quotient(v), 0, D.small_quotient(v, small)) : {Tar.digits.go(k, _, c) == c : U32}
      Dec.count.zero(k, c)

def lower_next(f: Nat, +v: U32, h: {U32.is_le(10, D.divide(f, v)) == True{} : Bool}) -> Lower(f, D.quotient(v)):
  match f:
    case 0n: {==}
    case 1n+k: h

def exact(f: Nat, +extra: Nat, +v: U32, +c: U32, +low: {enough(f, v) == True{} : Bool}, high: {U32.is_lt(D.divide(f, v), 10) == True{} : Bool}) ->
    {Tar.digits.go(Nat.add(f, extra), v, c) == Plus(f, c) : U32}:
  match f:
    case 0n: stop(extra, v, c, high)
    case 1n+ +k:
      %Equal.sym(Bool, U32.is_le(10, v), True{}, le_trans(10, D.divide(k, v), v, low, divide_le_self(k, v))) :
        {Tar.digits.go(Nat.add(k, extra), D.quotient(v), Bool.pick(U32, _, U32.add(c, 1), c)) == Plus(k, U32.add(c, 1)) : U32}
      exact(k, extra, D.quotient(v), U32.add(c, 1), lower_next(k, v, low), high)

def interval_low(f: Nat, +lo: U32, +v: U32, h: Lower(f, lo), le: {U32.is_le(lo, v) == True{} : Bool}) -> Lower(f, v):
  match f:
    case 0n: {==}
    case 1n+ +k: le_trans(10, D.divide(k, lo), D.divide(k, v), h, D.divide_le(k, lo, v, le))

def interval(+f: Nat, +extra: Nat, +lo: U32, +v: U32, +hi: U32,
    low: Lower(f, lo), high: {U32.is_lt(D.divide(f, hi), 10) == True{} : Bool},
    a: {U32.is_le(lo, v) == True{} : Bool}, b: {U32.is_le(v, hi) == True{} : Bool}, rounds: {Nat.add(f, extra) == 9n : Nat}) ->
    {Tar.digits(v) == Plus(f, 1) : U32}:
  +x = D.divide(f, v)
  +y = D.divide(f, hi)
  %rounds : {Tar.digits.go(_, v, 1) == Plus(f, 1) : U32}
  exact(f, extra, v, 1, interval_low(f, lo, v, low, a),
    lt_word(x, 10, N.lt_of_le_of_lt(U32.to_nat(x), U32.to_nat(y), 10n, le_nat(x, y, D.divide_le(f, v, hi, b)), lt_nat(y, 10, high))))
