import Base
import ./frame-bytes-proof.bend as Wire
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/put-proof.bend as Put
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import ../bits/bits.bend as Bits
import ../bytes/word-proof.bend as WordProof
import ../runner/codec-proof.bend as Codec
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat


def Under(+cap: Nat) -> Data:
  MNat.le(9n, cap)

def Idx(+d: Nat, +i: U32) -> Data:
  MNat.lt(U32.to_nat(i), Nat.mul(Lemmas.pow2(d), 4n))

def apart_go(+i: U32, +j: U32, +n: U32, +t: Tree.Tree<U32>, +d: Nat, sh: Bound.shape(d, Packed.as_bits(t)),
    deep: MNat.le(d, 30n), +hi: Idx(d, i), +hj: Idx(d, j), ne: {i != j : U32}) -> Packed.ByteApart<t, i, j>:
  +cap = Nat.mul(Lemmas.pow2(d), 4n)
  Packed.byte_apart_bounded(d, t, i, j, sh,
    MNat.lt_trans(d, 31n, 32n, MNat.lt_succ_of_le(d, 30n, deep), {==}), hi, hj, ne)

def use_cap(+i: U32, +j: U32, +n: U32, +t: Tree.Tree<U32>, c: Wire.Canon(n, t),
    +ii: MNat.lt(U32.to_nat(i), 9n), +jj: MNat.lt(U32.to_nat(j), 9n), room: MNat.le(9n, U32.to_nat(n)),
    ne: {i != j : U32},
    r: MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(Local.depth(Local.words(n))), 4n)) & MNat.le(Local.depth(Local.words(n)), 30n)) ->
    Packed.ByteApart<t, i, j>:
  match r:
    case (fit, deep):
      +d = Local.depth(Local.words(n))
      +cap = Nat.mul(Lemmas.pow2(d), 4n)
      +under : Under(cap) = MNat.le_trans(9n, U32.to_nat(n), cap, room, fit)
      apart_go(i, j, n, t, d, Wire.shape(n, t, c), deep,
        MNat.lt_of_lt_of_le(U32.to_nat(i), 9n, cap, ii, under),
        MNat.lt_of_lt_of_le(U32.to_nat(j), 9n, cap, jj, under), ne)

def apart(+i: U32, +j: U32, +n: U32, +t: Tree.Tree<U32>, +lim: Nat, c: Wire.Canon(n, t), b: Wire.Bounded(n, lim),
    h: MNat.le(lim, Lemmas.pow2(32n)), +ii: MNat.lt(U32.to_nat(i), 9n), +jj: MNat.lt(U32.to_nat(j), 9n),
    room: MNat.le(9n, U32.to_nat(n)), ne: {i != j : U32}) -> Packed.ByteApart<t, i, j>:
  use_cap(i, j, n, t, c, ii, jj, room, ne, Packed.alloc_capacity(n, lim, b, h))

def kept(+i: U32, +j: U32, +n: U32, +t: Tree.Tree<U32>, +v: U32, +lim: Nat, c: Wire.Canon(n, t), b: Wire.Bounded(n, lim),
    h: MNat.le(lim, Lemmas.pow2(32n)), +ii: MNat.lt(U32.to_nat(i), 9n), +jj: MNat.lt(U32.to_nat(j), 9n),
    room: MNat.le(9n, U32.to_nat(n)), ne: {i != j : U32}) ->
    {Packed.peek(Packed.poke(t, i, v), j) == Packed.peek(t, j) : U32}:
  Packed.poke_other(t, i, j, v, apart(i, j, n, t, lim, c, b, h, ii, jj, room, ne))

def kept43(+n: U32, +t: Tree.Tree<U32>, +v: U32, +lim: Nat, c: Wire.Canon(n, t), b: Wire.Bounded(n, lim),
    h: MNat.le(lim, Lemmas.pow2(32n)), room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(Packed.poke(t, 4, v), 3) == Packed.peek(t, 3) : U32}:
  kept(4, 3, n, t, v, lim, c, b, h, {==}, {==}, room, e => Bound.u32_ne(4, 3, {==}, e))

def fresh_kept(+n: U32, +v: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)),
    room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(Packed.poke(Packed.alloc(n), 4, v), 3) == Packed.peek(Packed.alloc(n), 3) : U32}:
  kept(4, 3, n, Packed.alloc(n), v, lim, Put.alloc_canon(n, lim, b, h), b, h, {==}, {==}, room, e => Bound.u32_ne(4, 3, {==}, e))

def in_header(+i: U32, +n: U32, ii: MNat.lt(U32.to_nat(i), 9n), room: MNat.le(9n, U32.to_nat(n))) ->
    {U32.is_lt(i, n) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(i, n), Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), Lemmas.u32_is_lt_nat(i, n)) : {_ == True{} : Bool}
  MNat.lt_of_lt_of_le(U32.to_nat(i), 9n, U32.to_nat(n), ii, room)

def hit(+t: Tree.Tree<U32>, +i: U32, +v: U32) -> {Packed.peek(Packed.poke(t, i, v), i) == Local.b8(v) : U32}:
  Packed.poke_same(t, i, v)

def skip(+i: U32, +j: U32, +n: U32, +t: Tree.Tree<U32>, +v: U32, +want: U32, +lim: Nat, c: Wire.Canon(n, t),
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +ii: MNat.lt(U32.to_nat(i), 9n),
    +jj: MNat.lt(U32.to_nat(j), 9n), room: MNat.le(9n, U32.to_nat(n)), ne: {i != j : U32},
    old: {Packed.peek(t, j) == want : U32}) -> {Packed.peek(Packed.poke(t, i, v), j) == want : U32}:
  Equal.trans(U32, Packed.peek(Packed.poke(t, i, v), j), Packed.peek(t, j), want,
    kept(i, j, n, t, v, lim, c, b, h, ii, jj, room, ne), old)

def stepped(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +lim: Nat, c: Put.Canon(n, t), +b: Wire.Bounded(n, lim),
    +h: MNat.le(lim, Lemmas.pow2(32n)), ii: MNat.lt(U32.to_nat(i), 9n), room: MNat.le(9n, U32.to_nat(n))) ->
    Put.Canon(n, Packed.poke(t, i, v)):
  Put.poke_canon(n, t, i, v, c, in_header(i, n, ii, room), lim, b, h)

def kind_then_flags(+n: U32, +t: Tree.Tree<U32>, +kind: U32, +flags: U32, +lim: Nat, +c: Put.Canon(n, t),
    +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(Packed.poke(Packed.poke(t, 3, kind), 4, flags), 3) == Local.b8(kind) : U32}:
  +c3 = Put.poke_canon(n, t, 3, kind, c, in_header(3, n, {==}, room), lim, b, h)
  skip(4, 3, n, Packed.poke(t, 3, kind), flags, Local.b8(kind), lim, c3, b, h, {==}, {==}, room,
    e => Bound.u32_ne(4, 3, {==}, e), hit(t, 3, kind))

def t0(+n: U32) -> Tree.Tree<U32>:
  Packed.alloc(n)

def t1(+n: U32, +len: U32) -> Tree.Tree<U32>:
  Packed.poke(t0(n), 2, len)

def t2(+n: U32, +len: U32) -> Tree.Tree<U32>:
  Packed.poke(t1(n, len), 1, U32.shrn(len, 8n))

def t3(+n: U32, +len: U32) -> Tree.Tree<U32>:
  Packed.poke(t2(n, len), 0, U32.shrn(len, 16n))

def t4(+n: U32, +len: U32, +kind: U32) -> Tree.Tree<U32>:
  Packed.poke(t3(n, len), 3, kind)

def t5(+n: U32, +len: U32, +kind: U32, +flags: U32) -> Tree.Tree<U32>:
  Packed.poke(t4(n, len, kind), 4, flags)

def byte3(+n: U32, +len: U32, +kind: U32, +flags: U32, +lim: Nat, +b: Wire.Bounded(n, lim),
    +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(t5(n, len, kind, flags), 3) == Local.b8(kind) : U32}:
  +c0 = Put.alloc_canon(n, lim, b, h)
  +c1 = Put.poke_canon(n, t0(n), 2, len, c0, in_header(2, n, {==}, room), lim, b, h)
  +c2 = Put.poke_canon(n, t1(n, len), 1, U32.shrn(len, 8n), c1, in_header(1, n, {==}, room), lim, b, h)
  +c3 = Put.poke_canon(n, t2(n, len), 0, U32.shrn(len, 16n), c2, in_header(0, n, {==}, room), lim, b, h)
  +c4 = Put.poke_canon(n, t3(n, len), 3, kind, c3, in_header(3, n, {==}, room), lim, b, h)
  skip(4, 3, n, t4(n, len, kind), flags, Local.b8(kind), lim, c4, b, h, {==}, {==}, room,
    e => Bound.u32_ne(4, 3, {==}, e), hit(t3(n, len), 3, kind))

def t6(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) -> Tree.Tree<U32>:
  Packed.poke(t5(n, len, kind, flags), 8, id)

def t7(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) -> Tree.Tree<U32>:
  Packed.poke(t6(n, len, kind, flags, id), 7, U32.shrn(id, 8n))

def t8(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) -> Tree.Tree<U32>:
  Packed.poke(t7(n, len, kind, flags, id), 6, U32.shrn(id, 16n))

def t9(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) -> Tree.Tree<U32>:
  Packed.poke(t8(n, len, kind, flags, id), 5, U32.shrn(id, 24n))

def header_is(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) ->
    {Put.put.go(4n, Packed.poke(Packed.poke(Put.put.go(3n, Packed.alloc(n), 2, False{}, len), 3, kind), 4, flags), 8, False{}, id) ==
      t9(n, len, kind, flags, id) : Tree.Tree<U32>}:
  {==}

def c0(+n: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n))) -> Put.Canon(n, t0(n)):
  Put.alloc_canon(n, lim, b, h)

def c1(+n: U32, +len: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> Put.Canon(n, t1(n, len)):
  Put.poke_canon(n, t0(n), 2, len, c0(n, lim, b, h), in_header(2, n, {==}, room), lim, b, h)

def c2(+n: U32, +len: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> Put.Canon(n, t2(n, len)):
  Put.poke_canon(n, t1(n, len), 1, U32.shrn(len, 8n), c1(n, len, lim, b, h, room), in_header(1, n, {==}, room), lim, b, h)

def c3(+n: U32, +len: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> Put.Canon(n, t3(n, len)):
  Put.poke_canon(n, t2(n, len), 0, U32.shrn(len, 16n), c2(n, len, lim, b, h, room), in_header(0, n, {==}, room), lim, b, h)

def c4(+n: U32, +len: U32, +kind: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> Put.Canon(n, t4(n, len, kind)):
  Put.poke_canon(n, t3(n, len), 3, kind, c3(n, len, lim, b, h, room), in_header(3, n, {==}, room), lim, b, h)

def c5(+n: U32, +len: U32, +kind: U32, +flags: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> Put.Canon(n, t5(n, len, kind, flags)):
  Put.poke_canon(n, t4(n, len, kind), 4, flags, c4(n, len, kind, lim, b, h, room), in_header(4, n, {==}, room), lim, b, h)

def c6(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> Put.Canon(n, t6(n, len, kind, flags, id)):
  Put.poke_canon(n, t5(n, len, kind, flags), 8, id, c5(n, len, kind, flags, lim, b, h, room), in_header(8, n, {==}, room), lim, b, h)

def c7(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> Put.Canon(n, t7(n, len, kind, flags, id)):
  Put.poke_canon(n, t6(n, len, kind, flags, id), 7, U32.shrn(id, 8n), c6(n, len, kind, flags, id, lim, b, h, room), in_header(7, n, {==}, room), lim, b, h)

def c8(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> Put.Canon(n, t8(n, len, kind, flags, id)):
  Put.poke_canon(n, t7(n, len, kind, flags, id), 6, U32.shrn(id, 16n), c7(n, len, kind, flags, id, lim, b, h, room), in_header(6, n, {==}, room), lim, b, h)


def peek3(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat, +b: Wire.Bounded(n, lim),
    +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) ->
    {Packed.peek(t9(n, len, kind, flags, id), 3) == Local.b8(kind) : U32}:
  +e5 = skip(4, 3, n, t4(n, len, kind), flags, Local.b8(kind), lim, c4(n, len, kind, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(4, 3, {==}, e), hit(t3(n, len), 3, kind))
  +e6 = skip(8, 3, n, t5(n, len, kind, flags), id, Local.b8(kind), lim, c5(n, len, kind, flags, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(8, 3, {==}, e), e5)
  +e7 = skip(7, 3, n, t6(n, len, kind, flags, id), U32.shrn(id, 8n), Local.b8(kind), lim, c6(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(7, 3, {==}, e), e6)
  +e8 = skip(6, 3, n, t7(n, len, kind, flags, id), U32.shrn(id, 16n), Local.b8(kind), lim, c7(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(6, 3, {==}, e), e7)
  skip(5, 3, n, t8(n, len, kind, flags, id), U32.shrn(id, 24n), Local.b8(kind), lim, c8(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(5, 3, {==}, e), e8)

def peek2(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> {Packed.peek(t9(n, len, kind, flags, id), 2) == Local.b8(len) : U32}:
  +e1 = skip(1, 2, n, t1(n, len), U32.shrn(len, 8n), Local.b8(len), lim, c1(n, len, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(1, 2, {==}, e), hit(t0(n), 2, len))
  +e2 = skip(0, 2, n, t2(n, len), U32.shrn(len, 16n), Local.b8(len), lim, c2(n, len, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(0, 2, {==}, e), e1)
  +e3 = skip(3, 2, n, t3(n, len), kind, Local.b8(len), lim, c3(n, len, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(3, 2, {==}, e), e2)
  +e4 = skip(4, 2, n, t4(n, len, kind), flags, Local.b8(len), lim, c4(n, len, kind, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(4, 2, {==}, e), e3)
  +e5 = skip(8, 2, n, t5(n, len, kind, flags), id, Local.b8(len), lim, c5(n, len, kind, flags, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(8, 2, {==}, e), e4)
  +e6 = skip(7, 2, n, t6(n, len, kind, flags, id), U32.shrn(id, 8n), Local.b8(len), lim, c6(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(7, 2, {==}, e), e5)
  +e7 = skip(6, 2, n, t7(n, len, kind, flags, id), U32.shrn(id, 16n), Local.b8(len), lim, c7(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(6, 2, {==}, e), e6)
  skip(5, 2, n, t8(n, len, kind, flags, id), U32.shrn(id, 24n), Local.b8(len), lim, c8(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(5, 2, {==}, e), e7)

def peek1(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> {Packed.peek(t9(n, len, kind, flags, id), 1) == Local.b8(U32.shrn(len, 8n)) : U32}:
  +e2 = skip(0, 1, n, t2(n, len), U32.shrn(len, 16n), Local.b8(U32.shrn(len, 8n)), lim, c2(n, len, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(0, 1, {==}, e), hit(t1(n, len), 1, U32.shrn(len, 8n)))
  +e3 = skip(3, 1, n, t3(n, len), kind, Local.b8(U32.shrn(len, 8n)), lim, c3(n, len, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(3, 1, {==}, e), e2)
  +e4 = skip(4, 1, n, t4(n, len, kind), flags, Local.b8(U32.shrn(len, 8n)), lim, c4(n, len, kind, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(4, 1, {==}, e), e3)
  +e5 = skip(8, 1, n, t5(n, len, kind, flags), id, Local.b8(U32.shrn(len, 8n)), lim, c5(n, len, kind, flags, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(8, 1, {==}, e), e4)
  +e6 = skip(7, 1, n, t6(n, len, kind, flags, id), U32.shrn(id, 8n), Local.b8(U32.shrn(len, 8n)), lim, c6(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(7, 1, {==}, e), e5)
  +e7 = skip(6, 1, n, t7(n, len, kind, flags, id), U32.shrn(id, 16n), Local.b8(U32.shrn(len, 8n)), lim, c7(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(6, 1, {==}, e), e6)
  skip(5, 1, n, t8(n, len, kind, flags, id), U32.shrn(id, 24n), Local.b8(U32.shrn(len, 8n)), lim, c8(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(5, 1, {==}, e), e7)

def peek0(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> {Packed.peek(t9(n, len, kind, flags, id), 0) == Local.b8(U32.shrn(len, 16n)) : U32}:
  +e3 = skip(3, 0, n, t3(n, len), kind, Local.b8(U32.shrn(len, 16n)), lim, c3(n, len, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(3, 0, {==}, e), hit(t2(n, len), 0, U32.shrn(len, 16n)))
  +e4 = skip(4, 0, n, t4(n, len, kind), flags, Local.b8(U32.shrn(len, 16n)), lim, c4(n, len, kind, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(4, 0, {==}, e), e3)
  +e5 = skip(8, 0, n, t5(n, len, kind, flags), id, Local.b8(U32.shrn(len, 16n)), lim, c5(n, len, kind, flags, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(8, 0, {==}, e), e4)
  +e6 = skip(7, 0, n, t6(n, len, kind, flags, id), U32.shrn(id, 8n), Local.b8(U32.shrn(len, 16n)), lim, c6(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(7, 0, {==}, e), e5)
  +e7 = skip(6, 0, n, t7(n, len, kind, flags, id), U32.shrn(id, 16n), Local.b8(U32.shrn(len, 16n)), lim, c7(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(6, 0, {==}, e), e6)
  skip(5, 0, n, t8(n, len, kind, flags, id), U32.shrn(id, 24n), Local.b8(U32.shrn(len, 16n)), lim, c8(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(5, 0, {==}, e), e7)

def peek4(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> {Packed.peek(t9(n, len, kind, flags, id), 4) == Local.b8(flags) : U32}:
  +e5 = skip(8, 4, n, t5(n, len, kind, flags), id, Local.b8(flags), lim, c5(n, len, kind, flags, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(8, 4, {==}, e), hit(t4(n, len, kind), 4, flags))
  +e6 = skip(7, 4, n, t6(n, len, kind, flags, id), U32.shrn(id, 8n), Local.b8(flags), lim, c6(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(7, 4, {==}, e), e5)
  +e7 = skip(6, 4, n, t7(n, len, kind, flags, id), U32.shrn(id, 16n), Local.b8(flags), lim, c7(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(6, 4, {==}, e), e6)
  skip(5, 4, n, t8(n, len, kind, flags, id), U32.shrn(id, 24n), Local.b8(flags), lim, c8(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(5, 4, {==}, e), e7)

def peek8(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> {Packed.peek(t9(n, len, kind, flags, id), 8) == Local.b8(id) : U32}:
  +e6 = skip(7, 8, n, t6(n, len, kind, flags, id), U32.shrn(id, 8n), Local.b8(id), lim, c6(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(7, 8, {==}, e), hit(t5(n, len, kind, flags), 8, id))
  +e7 = skip(6, 8, n, t7(n, len, kind, flags, id), U32.shrn(id, 16n), Local.b8(id), lim, c7(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(6, 8, {==}, e), e6)
  skip(5, 8, n, t8(n, len, kind, flags, id), U32.shrn(id, 24n), Local.b8(id), lim, c8(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(5, 8, {==}, e), e7)

def peek7(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> {Packed.peek(t9(n, len, kind, flags, id), 7) == Local.b8(U32.shrn(id, 8n)) : U32}:
  +e7 = skip(6, 7, n, t7(n, len, kind, flags, id), U32.shrn(id, 16n), Local.b8(U32.shrn(id, 8n)), lim, c7(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(6, 7, {==}, e), hit(t6(n, len, kind, flags, id), 7, U32.shrn(id, 8n)))
  skip(5, 7, n, t8(n, len, kind, flags, id), U32.shrn(id, 24n), Local.b8(U32.shrn(id, 8n)), lim, c8(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(5, 7, {==}, e), e7)

def peek6(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32, +lim: Nat, +b: Wire.Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(9n, U32.to_nat(n))) -> {Packed.peek(t9(n, len, kind, flags, id), 6) == Local.b8(U32.shrn(id, 16n)) : U32}:
  skip(5, 6, n, t8(n, len, kind, flags, id), U32.shrn(id, 24n), Local.b8(U32.shrn(id, 16n)), lim, c8(n, len, kind, flags, id, lim, b, h, room), b, h, {==}, {==}, room, e => Bound.u32_ne(5, 6, {==}, e), hit(t7(n, len, kind, flags, id), 6, U32.shrn(id, 16n)))

def peek5(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) -> {Packed.peek(t9(n, len, kind, flags, id), 5) == Local.b8(U32.shrn(id, 24n)) : U32}:
  hit(t8(n, len, kind, flags, id), 5, U32.shrn(id, 24n))

