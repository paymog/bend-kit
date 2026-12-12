import Base
import ./archive-copy-proof.bend as A
import ./archive-entries-proof.bend as Entry
import ./archive-frame-prefix-proof.bend as Prefix
import ./archive-grow-proof.bend as G
import ./archive-replay-proof.bend as Replay
import ./archive-replay-steps-proof.bend as Steps
import ./archive-zero-words-proof.bend as Z
import ./tar.bend as Tar
import ./terminator-native-proof.bend as End
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-model.bend as Buffer
import ../bytes/bytes.bend as Bytes
import ../bytes/canonical-model.bend as M
import ../bytes/lane-proof.bend as Lane
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def layout(+old: U32, +len: U32, +a: Tree.Tree<U32>, +t: Tree.Tree<U32>,
    fact: {G.Canon(len, t) == True{} : Bool} & {A.content(len, t) == A.content(old, a) ++ G.suffix(old, len, t) : String} & Lane.Zero(G.suffix(old, len, t))) ->
    {G.Canon(len, t) == True{} : Bool} & Prefix.Prefix(A.content(old, a), A.content(len, t)):
  (c, e, _) = fact
  (c, (G.suffix(old, len, t), e, Unit{}))

def raw_zero(+o: U32, +n: U32, +a: Tree.Tree<U32>, +t: Tree.Tree<U32>, facts: Buffer.GrowFacts(o, n, a, t)) ->
    Lane.Zero(Lane.drop_s(U32.to_nat(o), M.bytes_of(t))):
  (_, (_, z)) = facts
  z

def ending_pair(+o: U32, +n: U32, +a: Tree.Tree<U32>, +t: Tree.Tree<U32>,
    result: {G.Canon(n, t) == True{} : Bool} & Prefix.Prefix(A.content(o, a), A.content(n, t)),
    z: Lane.Zero(Lane.drop_s(U32.to_nat(o), M.bytes_of(t)))) ->
    {G.Canon(n, t) == True{} : Bool} & Prefix.Prefix(A.content(o, a), A.content(n, t)) & Lane.Zero(Lane.drop_s(U32.to_nat(o), M.bytes_of(t))):
  (c, p) = result
  (c, p, z)

def ending(+o: U32, +a: Tree.Tree<U32>, +lim: Nat, +c: {G.Canon(o, a) == True{} : Bool},
    +room: N.lt(Nat.add(U32.to_nat(U32.add(o, 1024)), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +ge: N.le(U32.to_nat(o), U32.to_nat(U32.add(o, 1024)))) ->
    {G.Canon(U32.add(o, 1024), Packed.grow(o, a, U32.add(o, 1024))) == True{} : Bool} &
    Prefix.Prefix(A.content(o, a), A.content(U32.add(o, 1024), Packed.grow(o, a, U32.add(o, 1024)))) &
    Lane.Zero(Lane.drop_s(U32.to_nat(o), M.bytes_of(Packed.grow(o, a, U32.add(o, 1024))))):
  +n = U32.add(o, 1024)
  +t = Packed.grow(o, a, n)
  ending_pair(o, n, a, t, layout(o, n, a, t, G.grow(o, n, a, lim, c, room, hu, ge)),
    raw_zero(o, n, a, t, Buffer.grow_facts(Bytes.room(o, n), o, a, n, c, lim, room, hu, ge, {==})))

def suffix(+o: U32, +n: U32, +t: Tree.Tree<U32>, +w: U32, at: {Nat.mul(U32.to_nat(w), 4n) == U32.to_nat(o) : Nat},
    z: Lane.Zero(Lane.drop_s(U32.to_nat(o), M.bytes_of(t)))) -> Z.Zeros(t, w):
  %Equal.sym(Nat, Nat.mul(U32.to_nat(w), 4n), U32.to_nat(o), at) : Lane.Zero(Lane.drop_s(_, M.bytes_of(t)))
  z

def replay(+o: U32, +n: U32, +t: Tree.Tree<U32>, +words: U32, +d: Nat, +f: Nat, +acc: List<&2, Entry.Entry>,
    +ef: {f == 128n : Nat}, +hd: N.lt(d, 31n), +cap: N.le(U32.to_nat(words), L.pow2(d)),
    sh: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)),
    fit1: N.le(Nat.add(U32.to_nat(o), 512n), U32.to_nat(n)), fit2: N.le(Nat.add(U32.to_nat(U32.add(o, 512)), 512n), U32.to_nat(n)),
    words1: N.le(Nat.add(U32.to_nat(U32.shrn(o, 2n)), f), U32.to_nat(words)),
    words2: N.le(Nat.add(U32.to_nat(U32.shrn(U32.add(o, 512), 2n)), f), U32.to_nat(words)),
    z1: Z.Zeros(t, U32.shrn(o, 2n)), z2: Z.Zeros(t, U32.shrn(U32.add(o, 512), 2n))) ->
    Replay.Replay(0n, n, t, o, Steps.blank(), Entry.entries(acc), List.reverse.go(&1, Tar.Entry, Entry.entries(acc), Nil{})):
  (a, b, c, e) = sh
  +q = U32.add(o, 512)
  Steps.reversed(n, t, o, Entry.entries(acc), End.step(f, n, t, o, Entry.entries(acc), ef, fit1, fit2,
    Z.zero_words(f, d, t, U32.shrn(o, 2n), words, (a, b), hd, cap, words1, z1),
    Z.zero_words(f, d, t, U32.shrn(q, 2n), words, (c, e), hd, cap, words2, z2)))
