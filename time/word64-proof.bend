import Base
import ../int/word-model.bend as M
import ../int/hub/halves-proof.bend as H
import ../int/hub/halves-shift-proof.bend as Shift
import ../int/hub/halves-mul-proof.bend as Mul
import ../int/hub/halves-ops-proof.bend as O
import bend-kit-int@0.3.0.0/int.bend as I
import bend-mathlib@0.8.0.0/nat.bend as N

# I64 values as 64-bit words. The timestamp proofs reason over Word(64n).
def bits(x: I.I64) -> Word(64n):
  match x:
    case I.I64{w}: H.word(w)

def of(+w: Word(64n)) -> I.I64:
  I.I64{H.halves(w)}

def of_bits(x: I.I64) -> {of(bits(x)) == x : I.I64}:
  match x:
    case I.I64{+w}:
      Equal.cong(I.W64,I.I64,v => I.I64{v},H.halves(H.word(w)),w,H.halves_word(w))

def bits_of(+w: Word(64n)) -> {bits(of(w)) == w : Word(64n)}:
  H.word_halves(w)

def by_bits(+x: I.I64,+y: I.I64,e: {bits(x) == bits(y) : Word(64n)}) -> {x == y : I.I64}:
  %of_bits(x) : {_ == y : I.I64}
  %of_bits(y) : {of(bits(x)) == _ : I.I64}
  %e : {of(bits(x)) == of(_) : I.I64}
  {==}

def add(x: I.I64,y: I.I64) -> {bits(I.I64.add(x,y)) == Word.add(64n,bits(x),bits(y)) : Word(64n)}:
  match x y:
    case I.I64{a} I.I64{b}: H.ref_add(a,b)

def sub(x: I.I64,y: I.I64) -> {bits(I.I64.sub(x,y)) == Word.sub(64n,bits(x),bits(y)) : Word(64n)}:
  match x y:
    case I.I64{a} I.I64{b}: H.ref_sub(a,b)

def mul(x: I.I64,y: I.I64) -> {bits(I.I64.mul(x,y)) == Word.mul(64n,bits(x),bits(y)) : Word(64n)}:
  match x y:
    case I.I64{a} I.I64{b}: Mul.ref_mul(a,b)

def div(x: I.I64,y: I.I64) -> {bits(I.I64.div(x,y)) == M.Int.div(64n,True{},bits(x),bits(y)) : Word(64n)}:
  match x y:
    case I.I64{+a} I.I64{+b}: O.ref_div(True{},a,b)

def mod(x: I.I64,y: I.I64) -> {bits(I.I64.mod(x,y)) == M.Int.mod(64n,True{},bits(x),bits(y)) : Word(64n)}:
  match x y:
    case I.I64{+a} I.I64{+b}: O.ref_mod(True{},a,b)

def cmp(x: I.I64,y: I.I64) -> {I.I64.cmp(x,y) == M.Int.cmp(64n,True{},bits(x),bits(y)) : Cmp}:
  match x y:
    case I.I64{+a} I.I64{+b}: O.ref_cmp(True{},a,b)

def is_neg(+w: Word(64n)) -> {I.I64.is_neg(of(w)) == M.Int.msb(64n,w) : Bool}:
  %bits_of(w) : {I.I64.is_neg(of(w)) == M.Int.msb(64n,_) : Bool}
  Shift.ref_msb(H.halves(w))

# A result whose bits are w is of(w).
def result(+x: I.I64,+w: Word(64n),e: {bits(x) == w : Word(64n)}) -> {x == of(w) : I.I64}:
  %e : {x == of(_) : I.I64}
  Equal.sym(I.I64,of(bits(x)),x,of_bits(x))

def add_of(+a: Word(64n),+b: Word(64n)) -> {of(Word.add(64n,a,b)) == I.I64.add(of(a),of(b)) : I.I64}:
  Equal.sym(I.I64,I.I64.add(of(a),of(b)),of(Word.add(64n,a,b)),result(I.I64.add(of(a),of(b)),Word.add(64n,a,b),
    (%Equal.sym(Word(64n),bits(I.I64.add(of(a),of(b))),Word.add(64n,bits(of(a)),bits(of(b))),add(of(a),of(b))) : {_ == Word.add(64n,a,b) : Word(64n)};
     %Equal.sym(Word(64n),bits(of(a)),a,bits_of(a)) : {Word.add(64n,_,bits(of(b))) == Word.add(64n,a,b) : Word(64n)};
     %Equal.sym(Word(64n),bits(of(b)),b,bits_of(b)) : {Word.add(64n,a,_) == Word.add(64n,a,b) : Word(64n)}; {==})))

def sub_right(+a: Word(64n),+y: I.I64) -> {I.I64.sub(of(a),y) == of(Word.sub(64n,a,bits(y))) : I.I64}:
  result(I.I64.sub(of(a),y),Word.sub(64n,a,bits(y)),
    (%Equal.sym(Word(64n),bits(I.I64.sub(of(a),y)),Word.sub(64n,bits(of(a)),bits(y)),sub(of(a),y)) : {_ == Word.sub(64n,a,bits(y)) : Word(64n)};
     %Equal.sym(Word(64n),bits(of(a)),a,bits_of(a)) : {Word.sub(64n,_,bits(y)) == Word.sub(64n,a,bits(y)) : Word(64n)}; {==}))

# The low half of a sum is the sum of the low halves.
def low_add(x: I.I64,y: I.I64) -> {I.I64.to_u32(I.I64.add(x,y)) == U32.add(I.I64.to_u32(x),I.I64.to_u32(y)) : U32}:
  match x y:
    case I.I64{I.W64{a,+b}} I.I64{I.W64{c,d}}: {==}

def value(+x: U32) -> {Word.to_nat(64n,H.word(I.W64{0,x})) == U32.to_nat(x) : Nat}:
  %Shift.ref_to_nat(I.W64{0,x}) : {_ == U32.to_nat(x) : Nat}
  N.add_zero(U32.to_nat(x))
