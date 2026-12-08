# Aligned word packing and bounded number reconstruction for journal fields.
import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/word-proof.bend as WordProof
import ../bytes/lane-proof.bend as Lane
import ../bits/field-proof.bend as Field
import ./model.bend as R
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as MNat

# The byte writes of an aligned u32 fill a single packed word.
def put.word(+old: U32, +v: U32) -> U32:
  WordProof.write(WordProof.write(WordProof.write(WordProof.write(old, v, 0n),
    U32.shrn(v, 8n), 1n), U32.shrn(v, 16n), 2n), U32.shrn(v, 24n), 3n)

def lanes.equal(+a: U32, +v: U32,
    e0: {WordProof.read(a, 0n) == WordProof.read(v, 0n) : U32},
    e1: {WordProof.read(a, 1n) == WordProof.read(v, 1n) : U32},
    e2: {WordProof.read(a, 2n) == WordProof.read(v, 2n) : U32},
    e3: {WordProof.read(a, 3n) == WordProof.read(v, 3n) : U32}) -> {Lane.lanes(4n, a) == Lane.lanes(4n, v) : String}:
  %e0 : {Lane.lanes(4n, a) == SCon{Chr{_}, Lane.lanes(3n, U32.shrn(v, 8n))} : String}
  %e1 : {Lane.lanes(4n, a) == SCon{Chr{WordProof.read(a, 0n)}, SCon{Chr{_}, Lane.lanes(2n, U32.shrn(v, 16n))}} : String}
  %e2 : {Lane.lanes(4n, a) == SCon{Chr{WordProof.read(a, 0n)}, SCon{Chr{WordProof.read(a, 1n)}, SCon{Chr{_}, Lane.lanes(1n, U32.shrn(v, 24n))}}} : String}
  %e3 : {Lane.lanes(4n, a) == SCon{Chr{WordProof.read(a, 0n)}, SCon{Chr{WordProof.read(a, 1n)}, SCon{Chr{WordProof.read(a, 2n)}, SCon{Chr{_}, SNil{}}}}} : String}
  {==}

def put.word.exact(+old: U32, +v: U32) -> {put.word(old, v) == v : U32}:
  +v1 = U32.shrn(v, 8n)
  +v2 = U32.shrn(v, 16n)
  +v3 = U32.shrn(v, 24n)
  +w0 = WordProof.write(old, v, 0n)
  +w1 = WordProof.write(w0, v1, 1n)
  +w2 = WordProof.write(w1, v2, 2n)
  +w3 = WordProof.write(w2, v3, 3n)
  Lane.ext(4n, w3, v, Lane.full(w3), Lane.full(v), lanes.equal(w3, v,
    (%Equal.sym(U32, WordProof.read(w3, 0n), WordProof.read(w2, 0n), WordProof.other_3_0(w2, v3)) : {_ == WordProof.read(v, 0n) : U32}
     %Equal.sym(U32, WordProof.read(w2, 0n), WordProof.read(w1, 0n), WordProof.other_2_0(w1, v2)) : {_ == WordProof.read(v, 0n) : U32}
     %Equal.sym(U32, WordProof.read(w1, 0n), WordProof.read(w0, 0n), WordProof.other_1_0(w0, v1)) : {_ == WordProof.read(v, 0n) : U32}
     WordProof.same_0(old, v)),
    (%Equal.sym(U32, WordProof.read(w3, 1n), WordProof.read(w2, 1n), WordProof.other_3_1(w2, v3)) : {_ == WordProof.read(v, 1n) : U32}
     %Equal.sym(U32, WordProof.read(w2, 1n), WordProof.read(w1, 1n), WordProof.other_2_1(w1, v2)) : {_ == WordProof.read(v, 1n) : U32}
     WordProof.same_1(w0, v1)),
    (%Equal.sym(U32, WordProof.read(w3, 2n), WordProof.read(w2, 2n), WordProof.other_3_2(w2, v3)) : {_ == WordProof.read(v, 2n) : U32}
     WordProof.same_2(w1, v2)),
    WordProof.same_3(w2, v3)))

def or.swap(+a: U32, +b: U32) -> {U32.or(a, b) == U32.or(b, a) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, x, y), Word.or(32n, y, x), Field.word_or_comm(32n, x, y))

def read.peel(+v: U32) -> {U32.or(U32.shln(U32.shrn(v, 8n), 8n), Bytes.b8(v)) == v : U32}:
  %Equal.sym(U32, U32.or(U32.shln(U32.shrn(v, 8n), 8n), Bytes.b8(v)), U32.or(Bytes.b8(v), U32.shln(U32.shrn(v, 8n), 8n)),
    or.swap(U32.shln(U32.shrn(v, 8n), 8n), Bytes.b8(v))) : {_ == v : U32}
  Lane.peel(v)

def get.word(+a: U32) -> U32:
  U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(0, WordProof.read(a, 3n)), 8n), WordProof.read(a, 2n)), 8n), WordProof.read(a, 1n)), 8n), WordProof.read(a, 0n))

def get.word.exact(+v: U32) -> {get.word(v) == v : U32}:
  +v1 = U32.shrn(v, 8n)
  +v2 = U32.shrn(v, 16n)
  +v3 = U32.shrn(v, 24n)
  +b3 = Bytes.b8(v3)
  +h : {U32.or(0, b3) == v3 : U32} = (
    %Field.shrn_shrn_zero(24n, 8n, v, {==}) : {U32.or(U32.shln(_, 8n), Bytes.b8(v3)) == v3 : U32}
    read.peel(v3))
  %Equal.sym(U32, U32.or(0, b3), v3, h) :
    {U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(_, 8n), Bytes.b8(v2)), 8n), Bytes.b8(v1)), 8n), Bytes.b8(v)) == v : U32}
  %Equal.sym(U32, U32.or(U32.shln(v3, 8n), Bytes.b8(v2)), v2, read.peel(v2)) :
    {U32.or(U32.shln(U32.or(U32.shln(_, 8n), Bytes.b8(v1)), 8n), Bytes.b8(v)) == v : U32}
  %Equal.sym(U32, U32.or(U32.shln(v2, 8n), Bytes.b8(v1)), v1, read.peel(v1)) :
    {U32.or(U32.shln(_, 8n), Bytes.b8(v)) == v : U32}
  read.peel(v)

def read.word(+v: U32) -> {R.get.u32(Bytes.get.u32le(Bytes.set.u32le(Bytes.new(4), 0, v), 0)) == (Bytes.set.u32le(Bytes.new(4), 0, v), v) : Bytes.Bytes & U32}:
  Equal.cong(U32, Bytes.Bytes & U32, x => (Bytes.set.u32le(Bytes.new(4), 0, v), x), get.word(put.word(0, v)), v,
    (%Equal.sym(U32, put.word(0, v), v, put.word.exact(0, v)) : {get.word(_) == v : U32}; get.word.exact(v)))

def head.words(+tag: U32, +a0: U32, +a1: U32, +c0: U32, +c1: U32) -> Bytes.Bytes:
  Bytes.set.u32le(Bytes.set.u32le(Bytes.set.u32le(Bytes.set.u32le(Bytes.set.u32le(Bytes.new(20), 0, tag), 4, a0), 8, a1), 12, c0), 16, c1)

def head.pack(+tag: U32, +a0: U32, +a1: U32, +c0: U32, +c1: U32) -> Bytes.Bytes:
  b = [0 : U32^3n]
  b[0] <- tag
  b[1] <- a0
  b[2] <- a1
  b[3] <- c0
  b[4] <- c1
  Bytes.Bytes{20, b}

def head.pack.exact(+tag: U32, +a0: U32, +a1: U32, +c0: U32, +c1: U32) -> {head.words(tag, a0, a1, c0, c1) == head.pack(tag, a0, a1, c0, c1) : Bytes.Bytes}:
  %put.word.exact(0, tag) : {head.words(tag, a0, a1, c0, c1) == head.pack(_, a0, a1, c0, c1) : Bytes.Bytes}
  %put.word.exact(0, a0) : {head.words(tag, a0, a1, c0, c1) == head.pack(put.word(0, tag), _, a1, c0, c1) : Bytes.Bytes}
  %put.word.exact(0, a1) : {head.words(tag, a0, a1, c0, c1) == head.pack(put.word(0, tag), put.word(0, a0), _, c0, c1) : Bytes.Bytes}
  %put.word.exact(0, c0) : {head.words(tag, a0, a1, c0, c1) == head.pack(put.word(0, tag), put.word(0, a0), put.word(0, a1), _, c1) : Bytes.Bytes}
  %put.word.exact(0, c1) : {head.words(tag, a0, a1, c0, c1) == head.pack(put.word(0, tag), put.word(0, a0), put.word(0, a1), put.word(0, c0), _) : Bytes.Bytes}
  {==}

def head.read.tag(+tag: U32, +a0: U32, +a1: U32, +c0: U32, +c1: U32) ->
    {R.get.u32(Bytes.get.u32le(head.pack(tag, a0, a1, c0, c1), 0)) == (head.pack(tag, a0, a1, c0, c1), tag) : Bytes.Bytes & U32}:
  Equal.cong(U32, Bytes.Bytes & U32, x => (head.pack(tag, a0, a1, c0, c1), x), get.word(tag), tag, get.word.exact(tag))

def nat.join(+w: Nat, +lo: U32, +hi: U32) -> Nat:
  Nat.add(U32.to_nat(lo), Nat.mul(U32.to_nat(hi), w))

def nat.representable(+w: Nat, +n: Nat) -> Type:
  MNat.lt(Nat.mod(n, w), L.pow2(32n)) & MNat.lt(Nat.div(n, w), L.pow2(32n))

def nat.join.words(+w: Nat, +n: Nat, h: nat.representable(w, n)) ->
    {nat.join(w, U32.from_nat(Nat.mod(n, w)), U32.from_nat(Nat.div(n, w))) == n : Nat}:
  (lo, hi) = h
  +r = Nat.mod(n, w)
  +q = Nat.div(n, w)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(r)), r, L.u32_to_from_nat(r, lo)) : {Nat.add(_, Nat.mul(U32.to_nat(U32.from_nat(q)), w)) == n : Nat}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(q)), q, L.u32_to_from_nat(q, hi)) : {Nat.add(r, Nat.mul(_, w)) == n : Nat}
  %MNat.mul_comm(w, q) : {Nat.add(r, _) == n : Nat}
  MNat.mod_add_div(n, w)
