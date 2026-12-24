import Base
import ./archive-grow-proof.bend as G
import ./frame-write-proof.bend as Frame
import ./header-emitted-proof.bend as E
import ./header-native-proof.bend as Native
import ./header-name-layout-proof.bend as Layout
import ./header-name-write-proof.bend as Name
import ./header-proof.bend as H
import ./header-write-proof.bend as W
import ./pax-record-layout-proof.bend as C
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def checksum(+k: U32, +a: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32) -> U32:
  H.sum(Frame.header_words(size), W.fields(Frame.named(k, a), mode, size, kind), 0, 0)

def For(+h: Tree.Tree<U32>, +ck: U32, +size: U32, +kind: U32) -> Type:
  {G.Canon(512, h) == True{} : Bool} & E.Evidence(128n, h, ck, size, kind)

def complete(+f: Nat, +h: Tree.Tree<U32>, +ck: U32, +size: U32, +kind: U32, ef: {f == 128n : Nat},
    c: {G.Canon(512, h) == True{} : Bool}, e: E.Evidence(f, h, ck, size, kind)) -> For(h, ck, size, kind):
  (c, (%ef : E.Evidence(_, h, ck, size, kind); e))

def Ready(+k: U32, +a: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32) -> Type:
  For(Frame.header_model(k, a, mode, size, kind), checksum(k, a, mode, size, kind), size, kind)

def at(+k: U32, +a: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32, +h: Tree.Tree<U32>,
    eq: {Frame.header_model(k, a, mode, size, kind) == h : Tree.Tree<U32>},
    hdr: Ready(k, a, mode, size, kind)) -> For(h, checksum(k, a, mode, size, kind), size, kind):
  %eq : For(_, checksum(k, a, mode, size, kind), size, kind)
  hdr

def from_copy(+nl: U32, +k: U32, +a: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32,
    +c: C.Canon(nl, a), +le: N.le(U32.to_nat(k), U32.to_nat(nl)), +max: Nat, +room: N.lt(Nat.add(U32.to_nat(nl), 3n), max), +hu: N.le(max, L.pow2(32n)),
    +small: N.le(U32.to_nat(k), 100n), +need: N.lt(Nat.add(U32.to_nat(512), 3n), max), byte: {Bytes.b8(kind) == kind : U32},
    +eq: Layout.Copied(k, a, Packed.alloc(512))) -> Ready(k, a, mode, size, kind):
  +t = Frame.named(k, a)
  +len = Layout.copied_size(nl, k, a, max, c, room, hu, le)
  nul = Layout.zero_at(k, a, 135, eq, len, N.le_trans(U32.to_nat(k), 100n, 135n, small, {==}), {==})
  +hb = N.le_trans(512n, Nat.add(U32.to_nat(512), 3n), L.pow2(32n), {==},
    N.le_trans(Nat.add(U32.to_nat(512), 3n), max, L.pow2(32n), N.le_of_lt(Nat.add(U32.to_nat(512), 3n), max, need), hu))
  +f = Frame.header_words(size)
  +ef = Frame.deferred(Nat, U32.is_eq(size, 0), 128n)
  complete(f, Frame.header_model(k, a, mode, size, kind), checksum(k, a, mode, size, kind), size, kind, ef,
    Native.canon(512, t, 7n, f, max, mode, size, kind, need, hu, {==}, {==}, Name.shape(k, a)),
    Native.words(k, a, mode, size, kind, 512n, f, L.pow2(18n), 128n, ef, {==}, {==},
      hb, {==}, {==}, {==}, {==}, {==}, nul, byte))
