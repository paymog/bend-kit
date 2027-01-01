import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word(+v: U32) -> Word(32n):
  match v:
    case U32{x}: x

def add_words(+n: Nat, +x: Word(n), +y: Word(n), no: {L.carry(n, x, y, False{}) == False{} : Bool}) ->
    {Word.to_nat(n, Word.add(n, x, y)) == Nat.add(Word.to_nat(n, x), Word.to_nat(n, y)) : Nat}:
  +out = Word.to_nat(n, Word.add(n, x, y))
  +sum = Nat.add(Word.to_nat(n, x), Word.to_nat(n, y))
  +carry = L.carry(n, x, y, False{})
  +p = L.pow2(n)
  +z : {L.scale(carry, p) == 0n : Nat} = Equal.cong(Bool, Nat, c => L.scale(c, p), carry, False{}, no)
  Equal.trans(Nat, out, Nat.add(out, 0n), sum, Equal.sym(Nat, Nat.add(out, 0n), out, N.add_zero(out)),
    (%z : {Nat.add(out, _) == sum : Nat}; L.word_adc_nat(n, x, y, False{})))

def add_exact(+a: U32, +b: U32, no: {L.carry(32n, word(a), word(b), False{}) == False{} : Bool}) ->
    {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+x} U32{+y}: add_words(32n, x, y, no)

def add(+a: U32, +b: U32, +c: U32, carry: {L.carry(32n, word(a), word(b), False{}) == False{} : Bool},
    equal: {U32.add(a, b) == c : U32}) -> {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(c) : Nat}:
  %equal : {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(_) : Nat}
  Equal.sym(Nat, U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), add_exact(a, b, carry))

def scale_add(+r: Nat, +s: Nat, +k: Nat, +b: Nat, +x: U32, +y: U32, +z: U32, e: {Nat.add(r, s) == k : Nat},
    p: {Nat.mul(r, b) == U32.to_nat(x) : Nat}, q: {Nat.mul(s, b) == U32.to_nat(y) : Nat},
    sum: {Nat.add(U32.to_nat(x), U32.to_nat(y)) == U32.to_nat(z) : Nat}) -> {Nat.mul(k, b) == U32.to_nat(z) : Nat}:
  %e : {Nat.mul(_, b) == U32.to_nat(z) : Nat}
  %Equal.sym(Nat, Nat.mul(Nat.add(r, s), b), Nat.add(Nat.mul(r, b), Nat.mul(s, b)), N.add_mul(r, s, b)) : {_ == U32.to_nat(z) : Nat}
  %Equal.sym(Nat, Nat.mul(r, b), U32.to_nat(x), p) : {Nat.add(_, Nat.mul(s, b)) == U32.to_nat(z) : Nat}
  %Equal.sym(Nat, Nat.mul(s, b), U32.to_nat(y), q) : {Nat.add(U32.to_nat(x), _) == U32.to_nat(z) : Nat}
  sum

def scale_twice(+r: Nat, +k: Nat, +b: Nat, +x: U32, +y: U32, e: {Nat.add(r, r) == k : Nat}, +p: {Nat.mul(r, b) == U32.to_nat(x) : Nat},
    sum: {Nat.add(U32.to_nat(x), U32.to_nat(x)) == U32.to_nat(y) : Nat}) -> {Nat.mul(k, b) == U32.to_nat(y) : Nat}:
  scale_add(r, r, k, b, x, x, y, e, p, p, sum)
