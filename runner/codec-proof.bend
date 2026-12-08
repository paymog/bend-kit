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

def join.pair(r: U32 & U32) -> Nat:
  (+lo, +hi) = r
  nat.join(R.W(), lo, hi)

def read.pair(+x: U32, +y: U32) -> {(get.word(x), get.word(y)) == (x, y) : U32 & U32}:
  %get.word.exact(x) : {(get.word(x), get.word(y)) == (_, y) : U32 & U32}
  %get.word.exact(y) : {(get.word(x), get.word(y)) == (get.word(x), _) : U32 & U32}
  {==}

def head.read.a(+tag: U32, +a0: U32, +a1: U32, +c0: U32, +c1: U32) ->
    {R.get.u64(head.pack(tag, a0, a1, c0, c1), 4) == (head.pack(tag, a0, a1, c0, c1), nat.join(R.W(), a0, a1)) : Bytes.Bytes & Nat}:
  Equal.cong(U32 & U32, Bytes.Bytes & Nat, r => (head.pack(tag, a0, a1, c0, c1), join.pair(r)),
    (get.word(a0), get.word(a1)), (a0, a1), read.pair(a0, a1))

def head.read.c(+tag: U32, +a0: U32, +a1: U32, +c0: U32, +c1: U32) ->
    {R.get.u64(head.pack(tag, a0, a1, c0, c1), 12) == (head.pack(tag, a0, a1, c0, c1), nat.join(R.W(), c0, c1)) : Bytes.Bytes & Nat}:
  Equal.cong(U32 & U32, Bytes.Bytes & Nat, r => (head.pack(tag, a0, a1, c0, c1), join.pair(r)),
    (get.word(c0), get.word(c1)), (c0, c1), read.pair(c0, c1))

def head.dec.words(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    +tag: U32, +a0: U32, +a1: U32, +c0: U32, +c1: U32,
    e13: {U32.is_eq(tag, 13) == False{} : Bool}, e1: {U32.is_eq(tag, 1) == False{} : Bool},
    e8: {U32.is_eq(tag, 8) == False{} : Bool}) ->
    {R.decode(~A, ~pdec, head.pack(tag, a0, a1, c0, c1)) ==
      R.decode.small(A, True{}, tag, nat.join(R.W(), a0, a1), nat.join(R.W(), c0, c1)) : Maybe<&2, R.Op<A>>}:
  -raw = head.pack(tag, a0, a1, c0, c1)
  %Equal.sym(Bytes.Bytes & U32, R.get.u32(Bytes.get.u32le(raw, 0)), (raw, tag), head.read.tag(tag, a0, a1, c0, c1)) :
    {R.decode.tag(~A, ~pdec, 20, _) == R.decode.small(A, True{}, tag, nat.join(R.W(), a0, a1), nat.join(R.W(), c0, c1)) : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bool, U32.is_eq(tag, 13), False{}, e13) :
    {R.decode.tag.if(~A, ~pdec, _, tag, 20, raw) ==
      R.decode.small(A, True{}, tag, nat.join(R.W(), a0, a1), nat.join(R.W(), c0, c1)) : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bytes.Bytes & Nat, R.get.u64(raw, 4), (raw, nat.join(R.W(), a0, a1)), head.read.a(tag, a0, a1, c0, c1)) :
    {R.decode.a(~A, ~pdec, tag, 20, _) == R.decode.small(A, True{}, tag, nat.join(R.W(), a0, a1), nat.join(R.W(), c0, c1)) : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bool, U32.is_eq(tag, 1), False{}, e1) :
    {R.decode.kind(~A, ~pdec, _, tag, 20, nat.join(R.W(), a0, a1), raw) ==
      R.decode.small(A, True{}, tag, nat.join(R.W(), a0, a1), nat.join(R.W(), c0, c1)) : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bytes.Bytes & Nat, R.get.u64(raw, 12), (raw, nat.join(R.W(), c0, c1)), head.read.c(tag, a0, a1, c0, c1)) :
    {R.decode.c(~A, ~pdec, tag, 20, nat.join(R.W(), a0, a1), _) ==
      R.decode.small(A, True{}, tag, nat.join(R.W(), a0, a1), nat.join(R.W(), c0, c1)) : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bool, U32.is_eq(tag, 8), False{}, e8) :
    {R.decode.c.if(A, _, tag, 20, nat.join(R.W(), a0, a1), nat.join(R.W(), c0, c1), raw) ==
      R.decode.small(A, True{}, tag, nat.join(R.W(), a0, a1), nat.join(R.W(), c0, c1)) : Maybe<&2, R.Op<A>>}
  {==}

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

def head.round(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>,
    +tag: U32, +a: Nat, +c: Nat, ha: nat.representable(R.W(), a), hc: nat.representable(R.W(), c),
    e13: {U32.is_eq(tag, 13) == False{} : Bool}, e1: {U32.is_eq(tag, 1) == False{} : Bool},
    e8: {U32.is_eq(tag, 8) == False{} : Bool}) ->
    {R.decode(~A, ~pdec, R.head(tag, a, c)) == R.decode.small(A, True{}, tag, a, c) : Maybe<&2, R.Op<A>>}:
  +a0 = U32.from_nat(Nat.mod(a, R.W()))
  +a1 = U32.from_nat(Nat.div(a, R.W()))
  +c0 = U32.from_nat(Nat.mod(c, R.W()))
  +c1 = U32.from_nat(Nat.div(c, R.W()))
  %Equal.sym(Bytes.Bytes, head.words(tag, a0, a1, c0, c1), head.pack(tag, a0, a1, c0, c1), head.pack.exact(tag, a0, a1, c0, c1)) :
    {R.decode(~A, ~pdec, _) == R.decode.small(A, True{}, tag, a, c) : Maybe<&2, R.Op<A>>}
  %nat.join.words(R.W(), a, ha) :
    {R.decode(~A, ~pdec, head.pack(tag, a0, a1, c0, c1)) == R.decode.small(A, True{}, tag, _, c) : Maybe<&2, R.Op<A>>}
  %nat.join.words(R.W(), c, hc) :
    {R.decode(~A, ~pdec, head.pack(tag, a0, a1, c0, c1)) == R.decode.small(A, True{}, tag, nat.join(R.W(), a0, a1), _) : Maybe<&2, R.Op<A>>}
  head.dec.words(~A, ~pdec, tag, a0, a1, c0, c1, e13, e1, e8)

def nat.zero() -> nat.representable(R.W(), 0n):
  (Field.pow2_pos(32n), Field.pow2_pos(32n))

def tail.pack(+d0: U32, +d1: U32) -> Bytes.Bytes:
  b = [0 : U32^1n]
  b[0] <- d0
  b[1] <- d1
  Bytes.Bytes{8, b}

def tail.words(+d0: U32, +d1: U32) -> Bytes.Bytes:
  Bytes.set.u32le(Bytes.set.u32le(Bytes.new(8), 0, d0), 4, d1)

def tail.pack.exact(+d0: U32, +d1: U32) -> {tail.words(d0, d1) == tail.pack(d0, d1) : Bytes.Bytes}:
  %put.word.exact(0, d0) : {tail.words(d0, d1) == tail.pack(_, d1) : Bytes.Bytes}
  %put.word.exact(0, d1) : {tail.words(d0, d1) == tail.pack(put.word(0, d0), _) : Bytes.Bytes}
  {==}

def long.pack(+a0: U32, +a1: U32, +c0: U32, +c1: U32, +d0: U32, +d1: U32) -> Bytes.Bytes:
  Bytes.append(head.pack(8, a0, a1, c0, c1), tail.pack(d0, d1))

def long.read.a(+a0: U32, +a1: U32, +c0: U32, +c1: U32, +d0: U32, +d1: U32) ->
    {R.get.u64(long.pack(a0, a1, c0, c1, d0, d1), 4) == (long.pack(a0, a1, c0, c1, d0, d1), nat.join(R.W(), a0, a1)) : Bytes.Bytes & Nat}:
  Equal.cong(U32 & U32, Bytes.Bytes & Nat, r => (long.pack(a0, a1, c0, c1, d0, d1), join.pair(r)),
    (get.word(a0), get.word(a1)), (a0, a1), read.pair(a0, a1))

def long.read.c(+a0: U32, +a1: U32, +c0: U32, +c1: U32, +d0: U32, +d1: U32) ->
    {R.get.u64(long.pack(a0, a1, c0, c1, d0, d1), 12) == (long.pack(a0, a1, c0, c1, d0, d1), nat.join(R.W(), c0, c1)) : Bytes.Bytes & Nat}:
  Equal.cong(U32 & U32, Bytes.Bytes & Nat, r => (long.pack(a0, a1, c0, c1, d0, d1), join.pair(r)),
    (get.word(c0), get.word(c1)), (c0, c1), read.pair(c0, c1))

def long.read.d(+a0: U32, +a1: U32, +c0: U32, +c1: U32, +d0: U32, +d1: U32) ->
    {R.get.u64(long.pack(a0, a1, c0, c1, d0, d1), 20) == (long.pack(a0, a1, c0, c1, d0, d1), nat.join(R.W(), d0, d1)) : Bytes.Bytes & Nat}:
  Equal.cong(U32 & U32, Bytes.Bytes & Nat, r => (long.pack(a0, a1, c0, c1, d0, d1), join.pair(r)),
    (get.word(d0), get.word(d1)), (d0, d1), read.pair(d0, d1))

def long.read.tag(+a0: U32, +a1: U32, +c0: U32, +c1: U32, +d0: U32, +d1: U32) ->
    {R.get.u32(Bytes.get.u32le(long.pack(a0, a1, c0, c1, d0, d1), 0)) == (long.pack(a0, a1, c0, c1, d0, d1), 8) : Bytes.Bytes & U32}:
  {==}

def long.dec.words(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +a0: U32, +a1: U32, +c0: U32, +c1: U32, +d0: U32, +d1: U32) ->
    {R.decode(~A, ~pdec, long.pack(a0, a1, c0, c1, d0, d1)) == R.decode.abandon(A, nat.join(R.W(), a0, a1), nat.join(R.W(), c0, c1), nat.join(R.W(), d0, d1)) : Maybe<&2, R.Op<A>>}:
  -raw = long.pack(a0, a1, c0, c1, d0, d1)
  +a = nat.join(R.W(), a0, a1)
  +c = nat.join(R.W(), c0, c1)
  +d = nat.join(R.W(), d0, d1)
  %Equal.sym(Bytes.Bytes & U32, R.get.u32(Bytes.get.u32le(raw, 0)), (raw, 8), long.read.tag(a0, a1, c0, c1, d0, d1)) :
    {R.decode.tag(~A, ~pdec, 28, _) == R.decode.abandon(A, a, c, d) : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bytes.Bytes & Nat, R.get.u64(raw, 4), (raw, a), long.read.a(a0, a1, c0, c1, d0, d1)) :
    {R.decode.a(~A, ~pdec, 8, 28, _) == R.decode.abandon(A, a, c, d) : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bytes.Bytes & Nat, R.get.u64(raw, 12), (raw, c), long.read.c(a0, a1, c0, c1, d0, d1)) :
    {R.decode.c(~A, ~pdec, 8, 28, a, _) == R.decode.abandon(A, a, c, d) : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bytes.Bytes & Nat, R.get.u64(raw, 20), (raw, d), long.read.d(a0, a1, c0, c1, d0, d1)) :
    {R.decode.long(A, True{}, a, c, _) == R.decode.abandon(A, a, c, d) : Maybe<&2, R.Op<A>>}
  {==}

def long.round(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +a: Nat, +c: Nat, +d: Nat,
    ha: nat.representable(R.W(), a), hc: nat.representable(R.W(), c), hd: nat.representable(R.W(), d)) ->
    {R.decode(~A, ~pdec, Bytes.append(R.head(8, a, c), R.put.u64(Bytes.new(8), 0, d))) == R.decode.abandon(A, a, c, d) : Maybe<&2, R.Op<A>>}:
  +a0 = U32.from_nat(Nat.mod(a, R.W()))
  +a1 = U32.from_nat(Nat.div(a, R.W()))
  +c0 = U32.from_nat(Nat.mod(c, R.W()))
  +c1 = U32.from_nat(Nat.div(c, R.W()))
  +d0 = U32.from_nat(Nat.mod(d, R.W()))
  +d1 = U32.from_nat(Nat.div(d, R.W()))
  %Equal.sym(Bytes.Bytes, head.words(8, a0, a1, c0, c1), head.pack(8, a0, a1, c0, c1), head.pack.exact(8, a0, a1, c0, c1)) :
    {R.decode(~A, ~pdec, Bytes.append(_, tail.words(d0, d1))) == R.decode.abandon(A, a, c, d) : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bytes.Bytes, tail.words(d0, d1), tail.pack(d0, d1), tail.pack.exact(d0, d1)) :
    {R.decode(~A, ~pdec, Bytes.append(head.pack(8, a0, a1, c0, c1), _)) == R.decode.abandon(A, a, c, d) : Maybe<&2, R.Op<A>>}
  %nat.join.words(R.W(), a, ha) :
    {R.decode(~A, ~pdec, long.pack(a0, a1, c0, c1, d0, d1)) == R.decode.abandon(A, _, c, d) : Maybe<&2, R.Op<A>>}
  %nat.join.words(R.W(), c, hc) :
    {R.decode(~A, ~pdec, long.pack(a0, a1, c0, c1, d0, d1)) == R.decode.abandon(A, nat.join(R.W(), a0, a1), _, d) : Maybe<&2, R.Op<A>>}
  %nat.join.words(R.W(), d, hd) :
    {R.decode(~A, ~pdec, long.pack(a0, a1, c0, c1, d0, d1)) == R.decode.abandon(A, nat.join(R.W(), a0, a1), nat.join(R.W(), c0, c1), _) : Maybe<&2, R.Op<A>>}
  long.dec.words(~A, ~pdec, a0, a1, c0, c1, d0, d1)

def nat.one() -> nat.representable(R.W(), 1n):
  (L.u32_to_nat_lt(1), Field.pow2_pos(32n))

def nat.two() -> nat.representable(R.W(), 2n):
  (L.u32_to_nat_lt(2), Field.pow2_pos(32n))

def nat.three() -> nat.representable(R.W(), 3n):
  (L.u32_to_nat_lt(3), Field.pow2_pos(32n))

def abandon.round(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +i: Nat, +w: R.Why, +at: Nat,
    hi: nat.representable(R.W(), i), ht: nat.representable(R.W(), at)) ->
    {R.decode(~A, ~pdec, R.encode(~A, ~penc, R.Abandon{i, w, at})) == Some{R.Abandon{i, w, at}} : Maybe<&2, R.Op<A>>}:
  match w:
    case R.WhySpent{}:
      long.round(~A, ~pdec, i, 0n, at, hi, nat.zero(), ht)
    case R.WhyLate{}:
      long.round(~A, ~pdec, i, 1n, at, hi, nat.one(), ht)
    case R.WhyUnsafe{}:
      long.round(~A, ~pdec, i, 2n, at, hi, nat.two(), ht)
    case R.WhyFailed{}:
      long.round(~A, ~pdec, i, 3n, at, hi, nat.three(), ht)

# The fixed-size records have only scalar fields.
def fixed.rep(-A: Data, op: R.Op<A>) -> Type:
  match op:
    case R.Select{n}:
      nat.representable(R.W(), n) & Unit
    case R.Complete{i}:
      nat.representable(R.W(), i) & Unit
    case R.Cancel{i}:
      nat.representable(R.W(), i) & Unit
    case R.Requeue{i, d}:
      nat.representable(R.W(), i) & nat.representable(R.W(), d)
    case R.Defer{i, d}:
      nat.representable(R.W(), i) & nat.representable(R.W(), d)
    case R.Revive{i, d}:
      nat.representable(R.W(), i) & nat.representable(R.W(), d)
    case R.Purge{d}:
      nat.representable(R.W(), d) & Unit
    case R.PurgeAll{}:
      Unit
    case R.Abandon{i, w, at}:
      nat.representable(R.W(), i) & nat.representable(R.W(), at)
    case _:
      Empty

def fixed.round(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +op: R.Op<A>, h: fixed.rep(A, op)) ->
    {R.decode(~A, ~pdec, R.encode(~A, ~penc, op)) == Some{op} : Maybe<&2, R.Op<A>>}:
  match op:
    case R.Select{n}:
      (hn, _) = h
      head.round(~A, ~pdec, 2, n, 0n, hn, nat.zero(), {==}, {==}, {==})
    case R.Complete{i}:
      (hi, _) = h
      head.round(~A, ~pdec, 3, i, 0n, hi, nat.zero(), {==}, {==}, {==})
    case R.Cancel{i}:
      (hi, _) = h
      head.round(~A, ~pdec, 4, i, 0n, hi, nat.zero(), {==}, {==}, {==})
    case R.Requeue{i, d}:
      (hi, hd) = h
      head.round(~A, ~pdec, 5, i, d, hi, hd, {==}, {==}, {==})
    case R.Defer{i, d}:
      (hi, hd) = h
      head.round(~A, ~pdec, 6, i, d, hi, hd, {==}, {==}, {==})
    case R.Revive{i, d}:
      (hi, hd) = h
      head.round(~A, ~pdec, 9, i, d, hi, hd, {==}, {==}, {==})
    case R.Purge{d}:
      (hd, _) = h
      head.round(~A, ~pdec, 11, d, 0n, hd, nat.zero(), {==}, {==}, {==})
    case R.PurgeAll{}:
      head.round(~A, ~pdec, 12, 0n, 0n, nat.zero(), nat.zero(), {==}, {==}, {==})
    case R.Enqueue{d, x}:
      match h:
    case R.Abandon{i, w, at}:
      (hi, ht) = h
      abandon.round(~A, ~penc, ~pdec, i, w, at, hi, ht)
    case R.Break{k, b}:
      match h:
