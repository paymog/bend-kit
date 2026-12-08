import Base
import ./cbor.bend as Cbor
import ./head-model.bend as H
import ./bits-proof.bend as Bits
import ./cursor-proof.bend as C
import ./writer-proof.bend as Writer
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Masks of small values
# ---------------------

def lt.nat(+v: U32, +k: U32, h: {U32.is_lt(v, k) == True{} : Bool}) -> MNat.lt(U32.to_nat(v), U32.to_nat(k)):
  %Lemmas.u32_is_lt_nat(v, k) : {_ == True{} : Bool}
  h

def le.nat(+v: U32, +k: U32, h: {U32.is_le(v, k) == True{} : Bool}) -> MNat.le(U32.to_nat(v), U32.to_nat(k)):
  %Lemmas.u32_is_le_nat(v, k) : {_ == True{} : Bool}
  h

def mask5(+v: U32, h: {U32.is_lt(v, 24) == True{} : Bool}) -> {U32.and(v, 31) == v : U32}:
  Field.and_mask_small(v, 5, {==}, MNat.lt_of_lt_of_le(U32.to_nat(v), 24n, 32n, lt.nat(v, 24, h), {==}))

def mask8(+v: U32, h: {U32.is_le(v, 255) == True{} : Bool}) -> {U32.and(v, 255) == v : U32}:
  Field.and_mask_small(v, 8, {==}, MNat.lt_succ_of_le(U32.to_nat(v), 255n, le.nat(v, 255, h)))

# Bit-level, since pow2(16n) would unfold to a unary 65536.
def mask16(+v: U32, h: {U32.is_eq(U32.shrn(v, 16n), 0) == True{} : Bool}) -> {U32.and(v, 65535) == v : U32}:
  +z : {U32.shrn(v, 16n) == 0 : U32} = Packed.u32_eq_true(U32.shrn(v, 16n), 0, h)
  +s : {U32.or(U32.and(v, 65535), U32.shln(0, 16n)) == v : U32} = (%z : {U32.or(U32.and(v, 65535), U32.shln(_, 16n)) == v : U32}; Bits.split16(v))
  Equal.trans(U32, U32.and(v, 65535), U32.or(U32.and(v, 65535), 0), v, Equal.sym(U32, U32.or(U32.and(v, 65535), 0), U32.and(v, 65535), Bits.or0.low16(v)), s)

# The lead octet
# --------------

def lead.ai(+M: U32, +a: U32, +hm: {U32.and(M, 7) == M : U32}, +ha: {U32.and(a, 31) == a : U32}) -> {U32.and(Bytes.b8(H.lead(M, a)), 31) == a : U32}:
  %ha : {U32.and(Bytes.b8(H.lead(M, _)), 31) == a : U32}
  %hm : {U32.and(Bytes.b8(H.lead(_, U32.and(a, 31))), 31) == a : U32}
  Equal.trans(U32, U32.and(Bytes.b8(H.lead(U32.and(M, 7), U32.and(a, 31))), 31), U32.and(a, 31), a, Bits.lead.ai(M, a), ha)

def lead.major(+M: U32, +a: U32, +hm: {U32.and(M, 7) == M : U32}, +ha: {U32.and(a, 31) == a : U32}) -> {U32.shrn(Bytes.b8(H.lead(M, a)), 5n) == M : U32}:
  %ha : {U32.shrn(Bytes.b8(H.lead(M, _)), 5n) == M : U32}
  %hm : {U32.shrn(Bytes.b8(H.lead(_, U32.and(a, 31))), 5n) == M : U32}
  Equal.trans(U32, U32.shrn(Bytes.b8(H.lead(U32.and(M, 7), U32.and(a, 31))), 5n), U32.and(M, 7), M, Bits.lead.major(M, a), hm)

def lead.step(+c: U32, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: C.Cur(c <> xs, t, n, i)) ->
  {Cbor.hd.read(U32.is_lt(i, n), Tree.reify(U32, t), n, i) == Cbor.hd.arg(U32.is_lt(U32.and(c, 31), 24), U32.and(c, 31), Tree.reify(U32, t), n, i, U32.shrn(c, 5n)) : Array<U32> & Maybe<&2, Cbor.Hd>}:
  match cur:
    case Tuple{at, Tuple{+e, cn}}:
      %C.in.range(i, n, C.len(xs), e) : {Cbor.hd.read(_, Tree.reify(U32, t), n, i) == Cbor.hd.arg(U32.is_lt(U32.and(c, 31), 24), U32.and(c, 31), Tree.reify(U32, t), n, i, U32.shrn(c, 5n)) : Array<U32> & Maybe<&2, Cbor.Hd>}
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), c), C.peek.cur(c, xs, t, n, i, (at, (e, cn)))) : {Cbor.hd.of(n, i, _) == Cbor.hd.arg(U32.is_lt(U32.and(c, 31), 24), U32.and(c, 31), Tree.reify(U32, t), n, i, U32.shrn(c, 5n)) : Array<U32> & Maybe<&2, Cbor.Hd>}
      {==}

# A lead octet with major type M and additional info a, as hd.arg sees it.
def lead.arg(+M: U32, +a: U32, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +hm: {U32.and(M, 7) == M : U32}, +ha: {U32.and(a, 31) == a : U32}, +cur: C.Cur(Bytes.b8(H.lead(M, a)) <> xs, t, n, i)) ->
  {Cbor.hd.read(U32.is_lt(i, n), Tree.reify(U32, t), n, i) == Cbor.hd.arg(U32.is_lt(a, 24), a, Tree.reify(U32, t), n, i, M) : Array<U32> & Maybe<&2, Cbor.Hd>}:
  +c = Bytes.b8(H.lead(M, a))
  %lead.ai(M, a, hm, ha) : {Cbor.hd.read(U32.is_lt(i, n), Tree.reify(U32, t), n, i) == Cbor.hd.arg(U32.is_lt(_, 24), _, Tree.reify(U32, t), n, i, M) : Array<U32> & Maybe<&2, Cbor.Hd>}
  %lead.major(M, a, hm, ha) : {Cbor.hd.read(U32.is_lt(i, n), Tree.reify(U32, t), n, i) == Cbor.hd.arg(U32.is_lt(U32.and(c, 31), 24), U32.and(c, 31), Tree.reify(U32, t), n, i, _) : Array<U32> & Maybe<&2, Cbor.Hd>}
  lead.step(c, xs, t, n, i, cur)

# Argument octets
# ---------------

def adv(k: Nat, +j: U32) -> U32:
  match k:
    case 0n:
      j
    case 1n+p:
      adv(p, U32.add(j, 1))

def hdw(bs: List<&2, U32>, +hi: U32, +lo: U32) -> Cbor.W64:
  match bs:
    case Nil{}:
      Cbor.W64{hi, lo}
    case +b <> t:
      hdw(t, U32.or(U32.shln(hi, 8n), U32.shrn(lo, 24n)), U32.or(U32.shln(lo, 8n), b))

def words(+bs: List<&2, U32>, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +j: U32, +hi: U32, +lo: U32, +M: U32, +ai: U32, +cur: C.Cur(List.append(&2, U32, bs, rest), t, n, j)) ->
  {Cbor.hd.words(C.len(bs), Bytes.peek(Tree.reify(U32, t), j), j, hi, lo, M, ai) == (Tree.reify(U32, t), Some{Cbor.Hd{M, ai, hdw(bs, hi, lo), adv(C.len(bs), j)}}) : Array<U32> & Maybe<&2, Cbor.Hd>}:
  match bs:
    case Nil{}:
      %Writer.peek.pair(t, j) : {Cbor.hd.words(0n, _, j, hi, lo, M, ai) == (Tree.reify(U32, t), Some{Cbor.Hd{M, ai, Cbor.W64{hi, lo}, j}}) : Array<U32> & Maybe<&2, Cbor.Hd>}
      {==}
    case +b <> +bt:
      +whole = List.append(&2, U32, bt, rest)
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), b), C.peek.cur(b, whole, t, n, j, cur)) : {Cbor.hd.words(1n+C.len(bt), _, j, hi, lo, M, ai) == (Tree.reify(U32, t), Some{Cbor.Hd{M, ai, hdw(bs, hi, lo), adv(C.len(bs), j)}}) : Array<U32> & Maybe<&2, Cbor.Hd>}
      words(bt, rest, t, n, U32.add(j, 1), U32.or(U32.shln(hi, 8n), U32.shrn(lo, 24n)), U32.or(U32.shln(lo, 8n), b), M, ai, C.cur.next(b, whole, t, n, j, cur))

def words.cur(+bs: List<&2, U32>, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +j: U32, +cur: C.Cur(List.append(&2, U32, bs, rest), t, n, j)) -> C.Cur(rest, t, n, adv(C.len(bs), j)):
  match bs:
    case Nil{}:
      cur
    case +b <> +bt:
      words.cur(bt, rest, t, n, U32.add(j, 1), C.cur.next(b, List.append(&2, U32, bt, rest), t, n, j, cur))

def w64.ext(+a: U32, +b: U32, +c: U32, +d: U32, e1: {a == c : U32}, e2: {b == d : U32}) -> {Cbor.W64{a, b} == Cbor.W64{c, d} : Cbor.W64}:
  %e1 : {Cbor.W64{a, b} == Cbor.W64{_, d} : Cbor.W64}
  %e2 : {Cbor.W64{a, b} == Cbor.W64{a, _} : Cbor.W64}
  {==}

def hdw1(+v: U32) -> {hdw([U32.and(v, 255)], 0, 0) == Cbor.W64{0, U32.and(v, 255)} : Cbor.W64}:
  w64.ext(U32.or(U32.shln(0, 8n), U32.shrn(0, 24n)), U32.or(U32.shln(0, 8n), U32.and(v, 255)), 0, U32.and(v, 255), {==}, Bits.arg1.lo(v))

def hdw2(+v: U32) -> {hdw([U32.and(U32.shrn(v, 8n), 255), U32.and(v, 255)], 0, 0) == Cbor.W64{0, U32.and(v, 65535)} : Cbor.W64}:
  w64.ext(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.shrn(0, 24n)), 8n), U32.shrn(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(v, 8n), 255)), 24n)), U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(v, 8n), 255)), 8n), U32.and(v, 255)), 0, U32.and(v, 65535), Bits.arg2.hi(v), Bits.arg2.lo(v))

def hdw4(+v: U32) -> {hdw([U32.and(U32.shrn(v, 24n), 255), U32.and(U32.shrn(v, 16n), 255), U32.and(U32.shrn(v, 8n), 255), U32.and(v, 255)], 0, 0) == Cbor.W64{0, v} : Cbor.W64}:
  w64.ext(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.shrn(0, 24n)), 8n), U32.shrn(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(v, 24n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(v, 24n), 255)), 8n), U32.and(U32.shrn(v, 16n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(v, 24n), 255)), 8n), U32.and(U32.shrn(v, 16n), 255)), 8n), U32.and(U32.shrn(v, 8n), 255)), 24n)), U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(v, 24n), 255)), 8n), U32.and(U32.shrn(v, 16n), 255)), 8n), U32.and(U32.shrn(v, 8n), 255)), 8n), U32.and(v, 255)), 0, v, Bits.arg4.hi(v), Bits.arg4.lo(v))

def hdw8(+h: U32, +l: U32) -> {hdw([U32.and(U32.shrn(h, 24n), 255), U32.and(U32.shrn(h, 16n), 255), U32.and(U32.shrn(h, 8n), 255), U32.and(h, 255), U32.and(U32.shrn(l, 24n), 255), U32.and(U32.shrn(l, 16n), 255), U32.and(U32.shrn(l, 8n), 255), U32.and(l, 255)], 0, 0) == Cbor.W64{h, l} : Cbor.W64}:
  w64.ext(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.shrn(0, 24n)), 8n), U32.shrn(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 8n), U32.and(U32.shrn(h, 8n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 8n), U32.and(U32.shrn(h, 8n), 255)), 8n), U32.and(h, 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 8n), U32.and(U32.shrn(h, 8n), 255)), 8n), U32.and(h, 255)), 8n), U32.and(U32.shrn(l, 24n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 8n), U32.and(U32.shrn(h, 8n), 255)), 8n), U32.and(h, 255)), 8n), U32.and(U32.shrn(l, 24n), 255)), 8n), U32.and(U32.shrn(l, 16n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 8n), U32.and(U32.shrn(h, 8n), 255)), 8n), U32.and(h, 255)), 8n), U32.and(U32.shrn(l, 24n), 255)), 8n), U32.and(U32.shrn(l, 16n), 255)), 8n), U32.and(U32.shrn(l, 8n), 255)), 24n)), U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 8n), U32.and(U32.shrn(h, 8n), 255)), 8n), U32.and(h, 255)), 8n), U32.and(U32.shrn(l, 24n), 255)), 8n), U32.and(U32.shrn(l, 16n), 255)), 8n), U32.and(U32.shrn(l, 8n), 255)), 8n), U32.and(l, 255)), h, l, Bits.arg8.hi(h, l), Bits.arg8.lo(h, l))

# Bounds
# ------

def fits.true(+n: U32, +j: U32, +k: U32, h: MNat.le(Nat.add(U32.to_nat(j), U32.to_nat(k)), U32.to_nat(n))) -> {True{} == Bytes.fits(n, j, k) : Bool}:
  %Equal.sym(Bool, Bool.and(U32.is_le(k, n), U32.is_le(j, U32.sub(n, k))), Nat.is_le(Nat.add(U32.to_nat(j), U32.to_nat(k)), U32.to_nat(n)), Lemmas.u32_fits_nat(n, j, k)) : {True{} == _ : Bool}
  Equal.sym(Bool, Nat.is_le(Nat.add(U32.to_nat(j), U32.to_nat(k)), U32.to_nat(n)), True{}, h)

def fits.of.cur(+bs: List<&2, U32>, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +j: U32, +cur: C.Cur(List.append(&2, U32, bs, rest), t, n, j)) -> MNat.le(Nat.add(U32.to_nat(j), C.len(bs)), U32.to_nat(n)):
  +J = U32.to_nat(j)
  +Lb = C.len(bs)
  +Lr = C.len(rest)
  +N = U32.to_nat(n)
  +e0 : {Nat.add(Nat.add(Lb, Lr), J) == N : Nat} = (%C.len.append(bs, rest) : {Nat.add(_, J) == N : Nat}; C.cur.len(List.append(&2, U32, bs, rest), t, n, j, cur))
  +e1 : {Nat.add(Nat.add(J, Lb), Lr) == N : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(J, Lb), Lr), Nat.add(Nat.add(Lb, J), Lr), N, Equal.cong(Nat, Nat, x => Nat.add(x, Lr), Nat.add(J, Lb), Nat.add(Lb, J), MNat.add_comm(J, Lb)),
      Equal.trans(Nat, Nat.add(Nat.add(Lb, J), Lr), Nat.add(Nat.add(Lb, Lr), J), N, MNat.add_right_comm(Lb, J, Lr), e0))
  MNat.le_of_add_eq(Nat.add(J, Lb), Lr, N, e1)

# Heads
# -----

# The head read at i: major type M, additional info ai, argument arg, then the cursor at j.
def HD(+M: U32, +ai: U32, +arg: Cbor.W64, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32) -> Type:
  &j: U32 -> Sigma<&1, &1, {Cbor.hd.read(U32.is_lt(i, n), Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), Some{Cbor.Hd{M, ai, arg, j}}) : Array<U32> & Maybe<&2, Cbor.Hd>}, e => C.Cur(rest, t, n, j)>

def wide.eq(+M: U32, +a: U32, +k: U32, +bs: List<&2, U32>, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +hm: {U32.and(M, 7) == M : U32}, +ha: {U32.and(a, 31) == a : U32}, hs: {U32.is_lt(a, 24) == False{} : Bool},
  hl: {Cbor.hd.long(a, Tree.reify(U32, t), n, i, M) == Cbor.hd.wide(Bytes.fits(n, U32.add(i, 1), k), C.len(bs), Tree.reify(U32, t), i, M, a) : Array<U32> & Maybe<&2, Cbor.Hd>},
  ek: {C.len(bs) == U32.to_nat(k) : Nat}, +cur: C.Cur(Bytes.b8(H.lead(M, a)) <> List.append(&2, U32, bs, rest), t, n, i)) ->
  {Cbor.hd.read(U32.is_lt(i, n), Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), Some{Cbor.Hd{M, a, hdw(bs, 0, 0), adv(C.len(bs), U32.add(i, 1))}}) : Array<U32> & Maybe<&2, Cbor.Hd>}:
  +i1 = U32.add(i, 1)
  +cur1 = C.cur.next(Bytes.b8(H.lead(M, a)), List.append(&2, U32, bs, rest), t, n, i, cur)
  -R = {(Tree.reify(U32, t), Some{Cbor.Hd{M, a, hdw(bs, 0, 0), adv(C.len(bs), i1)}}) : Array<U32> & Maybe<&2, Cbor.Hd>}
  +fit : MNat.le(Nat.add(U32.to_nat(i1), U32.to_nat(k)), U32.to_nat(n)) = (%ek : MNat.le(Nat.add(U32.to_nat(i1), _), U32.to_nat(n)); fits.of.cur(bs, rest, t, n, i1, cur1))
  %Equal.sym(Array<U32> & Maybe<&2, Cbor.Hd>, Cbor.hd.read(U32.is_lt(i, n), Tree.reify(U32, t), n, i), Cbor.hd.arg(U32.is_lt(a, 24), a, Tree.reify(U32, t), n, i, M), lead.arg(M, a, List.append(&2, U32, bs, rest), t, n, i, hm, ha, cur)) : {_ == R : Array<U32> & Maybe<&2, Cbor.Hd>}
  %Equal.sym(Bool, U32.is_lt(a, 24), False{}, hs) : {Cbor.hd.arg(_, a, Tree.reify(U32, t), n, i, M) == R : Array<U32> & Maybe<&2, Cbor.Hd>}
  %Equal.sym(Array<U32> & Maybe<&2, Cbor.Hd>, Cbor.hd.long(a, Tree.reify(U32, t), n, i, M), Cbor.hd.wide(Bytes.fits(n, i1, k), C.len(bs), Tree.reify(U32, t), i, M, a), hl) : {_ == R : Array<U32> & Maybe<&2, Cbor.Hd>}
  %fits.true(n, i1, k, fit) : {Cbor.hd.wide(_, C.len(bs), Tree.reify(U32, t), i, M, a) == R : Array<U32> & Maybe<&2, Cbor.Hd>}
  words(bs, rest, t, n, i1, 0, 0, M, a, cur1)

def wide(+M: U32, +a: U32, +k: U32, +bs: List<&2, U32>, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +hm: {U32.and(M, 7) == M : U32}, +ha: {U32.and(a, 31) == a : U32}, hs: {U32.is_lt(a, 24) == False{} : Bool},
  hl: {Cbor.hd.long(a, Tree.reify(U32, t), n, i, M) == Cbor.hd.wide(Bytes.fits(n, U32.add(i, 1), k), C.len(bs), Tree.reify(U32, t), i, M, a) : Array<U32> & Maybe<&2, Cbor.Hd>},
  ek: {C.len(bs) == U32.to_nat(k) : Nat}, +cur: C.Cur(Bytes.b8(H.lead(M, a)) <> List.append(&2, U32, bs, rest), t, n, i)) -> HD(M, a, hdw(bs, 0, 0), rest, t, n, i):
  +i1 = U32.add(i, 1)
  +cur1 = C.cur.next(Bytes.b8(H.lead(M, a)), List.append(&2, U32, bs, rest), t, n, i, cur)
  (adv(C.len(bs), i1), (wide.eq(M, a, k, bs, rest, t, n, i, hm, ha, hs, hl, ek, cur), words.cur(bs, rest, t, n, i1, cur1)))

def hd.cong(+M: U32, +ai: U32, +x: Cbor.W64, +y: Cbor.W64, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, e: {x == y : Cbor.W64}, h: HD(M, ai, x, rest, t, n, i)) -> HD(M, ai, y, rest, t, n, i):
  %e : HD(M, ai, _, rest, t, n, i)
  h

def lo.cong(+x: U32, +y: U32, e: {x == y : U32}) -> {Cbor.W64{0, x} == Cbor.W64{0, y} : Cbor.W64}:
  Equal.cong(U32, Cbor.W64, z => Cbor.W64{0, z}, x, y, e)

def head32.sixteen(fits: Bool, +M: U32, +v: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +hm: {U32.and(M, 7) == M : U32}, ef: {U32.is_eq(U32.shrn(v, 16n), 0) == fits : Bool},
  +cur: C.Cur(List.append(&2, U32, H.bm(H.hraw.sixteen(fits, M, v)), rest), t, n, i)) -> HD(M, H.hai.sixteen(fits), Cbor.W64{0, v}, rest, t, n, i):
  match fits:
    case True{}:
      +bs = {[U32.and(U32.shrn(v, 8n), 255), U32.and(v, 255)] : List<&2, U32>}
      hd.cong(M, 25, hdw(bs, 0, 0), Cbor.W64{0, v}, rest, t, n, i, Equal.trans(Cbor.W64, hdw(bs, 0, 0), Cbor.W64{0, U32.and(v, 65535)}, Cbor.W64{0, v}, hdw2(v), lo.cong(U32.and(v, 65535), v, mask16(v, ef))),
        wide(M, 25, 2, bs, rest, t, n, i, hm, {==}, {==}, {==}, {==}, cur))
    case False{}:
      +bs = {[U32.and(U32.shrn(v, 24n), 255), U32.and(U32.shrn(v, 16n), 255), U32.and(U32.shrn(v, 8n), 255), U32.and(v, 255)] : List<&2, U32>}
      hd.cong(M, 26, hdw(bs, 0, 0), Cbor.W64{0, v}, rest, t, n, i, hdw4(v), wide(M, 26, 4, bs, rest, t, n, i, hm, {==}, {==}, {==}, {==}, cur))

def head32.eight(fits: Bool, +M: U32, +v: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +hm: {U32.and(M, 7) == M : U32}, ef: {U32.is_le(v, 255) == fits : Bool},
  +cur: C.Cur(List.append(&2, U32, H.bm(H.hraw.eight(fits, M, v)), rest), t, n, i)) -> HD(M, H.hai.eight(fits, v), Cbor.W64{0, v}, rest, t, n, i):
  match fits:
    case True{}:
      +bs = {[U32.and(v, 255)] : List<&2, U32>}
      hd.cong(M, 24, hdw(bs, 0, 0), Cbor.W64{0, v}, rest, t, n, i, Equal.trans(Cbor.W64, hdw(bs, 0, 0), Cbor.W64{0, U32.and(v, 255)}, Cbor.W64{0, v}, hdw1(v), lo.cong(U32.and(v, 255), v, mask8(v, ef))),
        wide(M, 24, 1, bs, rest, t, n, i, hm, {==}, {==}, {==}, {==}, cur))
    case False{}:
      head32.sixteen(U32.is_eq(U32.shrn(v, 16n), 0), M, v, rest, t, n, i, hm, {==}, cur)

def small.eq(+M: U32, +v: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +hm: {U32.and(M, 7) == M : U32}, +es: {U32.is_lt(v, 24) == True{} : Bool},
  +cur: C.Cur(Bytes.b8(H.lead(M, v)) <> rest, t, n, i)) ->
  {Cbor.hd.read(U32.is_lt(i, n), Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), Some{Cbor.Hd{M, v, Cbor.W64{0, v}, U32.add(i, 1)}}) : Array<U32> & Maybe<&2, Cbor.Hd>}:
  -R = {(Tree.reify(U32, t), Some{Cbor.Hd{M, v, Cbor.W64{0, v}, U32.add(i, 1)}}) : Array<U32> & Maybe<&2, Cbor.Hd>}
  %Equal.sym(Array<U32> & Maybe<&2, Cbor.Hd>, Cbor.hd.read(U32.is_lt(i, n), Tree.reify(U32, t), n, i), Cbor.hd.arg(U32.is_lt(v, 24), v, Tree.reify(U32, t), n, i, M), lead.arg(M, v, rest, t, n, i, hm, mask5(v, es), cur)) : {_ == R : Array<U32> & Maybe<&2, Cbor.Hd>}
  %Equal.sym(Bool, U32.is_lt(v, 24), True{}, es) : {Cbor.hd.arg(_, v, Tree.reify(U32, t), n, i, M) == R : Array<U32> & Maybe<&2, Cbor.Hd>}
  {==}

def head32.small(small: Bool, +M: U32, +v: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +hm: {U32.and(M, 7) == M : U32}, +es: {U32.is_lt(v, 24) == small : Bool},
  +cur: C.Cur(List.append(&2, U32, H.bm(H.hraw.small(small, M, v)), rest), t, n, i)) -> HD(M, H.hai.small(small, v), Cbor.W64{0, v}, rest, t, n, i):
  match small:
    case True{}:
      (U32.add(i, 1), (small.eq(M, v, rest, t, n, i, hm, es, cur), C.cur.next(Bytes.b8(H.lead(M, v)), rest, t, n, i, cur)))
    case False{}:
      head32.eight(U32.is_le(v, 255), M, v, rest, t, n, i, hm, {==}, cur)

# Every 32-bit head reads back its argument.
def head32(+M: U32, +v: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +hm: {U32.and(M, 7) == M : U32},
  +cur: C.Cur(List.append(&2, U32, H.bm(H.hraw(M, v)), rest), t, n, i)) -> HD(M, H.hai(v), Cbor.W64{0, v}, rest, t, n, i):
  head32.small(U32.is_lt(v, 24), M, v, rest, t, n, i, hm, {==}, cur)

def head64.small(small: Bool, +M: U32, +hi: U32, +lo: U32, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +hm: {U32.and(M, 7) == M : U32}, +es: {U32.is_eq(hi, 0) == small : Bool},
  +cur: C.Cur(List.append(&2, U32, H.bm(H.uraw.small(small, M, hi, lo)), rest), t, n, i)) -> HD(M, H.uai.small(small, lo), Cbor.W64{hi, lo}, rest, t, n, i):
  match small:
    case True{}:
      %Equal.sym(U32, hi, 0, Packed.u32_eq_true(hi, 0, es)) : HD(M, H.hai(lo), Cbor.W64{_, lo}, rest, t, n, i)
      head32(M, lo, rest, t, n, i, hm, cur)
    case False{}:
      +bs = {[U32.and(U32.shrn(hi, 24n), 255), U32.and(U32.shrn(hi, 16n), 255), U32.and(U32.shrn(hi, 8n), 255), U32.and(hi, 255), U32.and(U32.shrn(lo, 24n), 255), U32.and(U32.shrn(lo, 16n), 255), U32.and(U32.shrn(lo, 8n), 255), U32.and(lo, 255)] : List<&2, U32>}
      hd.cong(M, 27, hdw(bs, 0, 0), Cbor.W64{hi, lo}, rest, t, n, i, hdw8(hi, lo), wide(M, 27, 8, bs, rest, t, n, i, hm, {==}, {==}, {==}, {==}, cur))

# Every 64-bit head reads back its argument.
def head64(+M: U32, +v: Cbor.W64, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +hm: {U32.and(M, 7) == M : U32},
  +cur: C.Cur(List.append(&2, U32, H.bm(H.uraw(M, v)), rest), t, n, i)) -> HD(M, H.uai(v), v, rest, t, n, i):
  match v:
    case Cbor.W64{+hi, +lo}:
      head64.small(U32.is_eq(hi, 0), M, hi, lo, rest, t, n, i, hm, {==}, cur)
