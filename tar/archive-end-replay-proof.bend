import Base
import ./archive-end-layout-proof.bend as End
import ./archive-entries-proof.bend as Entry
import ./archive-replay-proof.bend as Replay
import ./archive-replay-steps-proof.bend as Steps
import ./archive-frame-prefix-proof.bend as Prefix
import ./archive-grow-proof.bend as G
import ./header-window-bounds-proof.bend as Bound
import ./archive-run-replay-proof.bend as Run
import ./archive-writer-proof.bend as Writer
import ./pax-record-layout-proof.bend as Canon
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/buffer-model.bend as Buffer
import ../bytes/canonical-model.bend as M
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/lane-proof.bend as Lane
import ../bytes/reverse-proof.bend as R
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def suffix_after(+o: U32, +n: U32, +t: Tree.Tree<U32>, +w: U32, +next: U32,
    +off: {U32.to_nat(next) == Nat.add(U32.to_nat(o), 512n) : Nat},
    +word: {U32.to_nat(next) == Nat.mul(U32.to_nat(w), 4n) : Nat},
    z: Lane.Zero(Lane.drop_s(U32.to_nat(o), M.bytes_of(t)))) -> Lane.Zero(Lane.drop_s(Nat.mul(U32.to_nat(w), 4n), M.bytes_of(t))):
  +a = U32.to_nat(o)
  +s = M.bytes_of(t)
  %word : Lane.Zero(Lane.drop_s(_, s))
  %Equal.sym(Nat, U32.to_nat(next), Nat.add(a, 512n), off) : Lane.Zero(Lane.drop_s(_, s))
  Pad.zero_more(a, 512n, s, z)

def four(+d: Nat, +t: Tree.Tree<U32>, a: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)),
    b: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t))) ->
    Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)):
  (x, y) = a
  (x, y, b)

def shapes(+d: Nat, +t: Tree.Tree<U32>, sh: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t))) ->
    Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)):
  (a, b) = sh
  four(d, t, Shape.shape_copy(d, Packed.as_bits(t), a), Shape.shape_copy(d, Packed.as_bits(t), b))

def attach(+start: Writer.Buffer, +fin: Writer.Buffer, +acc: List<&2, Entry.Entry>,
    +cn: {G.Canon(Run.len(fin), Run.tree(fin)) == True{} : Bool},
    room: Run.Room(fin, L.pow2(32n)), pre: Prefix.Prefix(Run.content(start), Run.content(fin)),
    count: N.le(Nat.add(Run.blocks(start), 0n), Run.blocks(fin)),
    trace: Replay.Replay(0n, Run.len(fin), Run.tree(fin), Run.len(start), Steps.blank(), Entry.entries(acc), Run.result(Nil{}, acc))) ->
    Run.View(Nil{}, acc, start, fin):
  (cn, room, pre, (0n, count, trace))

def room_at(+fin: Writer.Buffer, +n: U32, +lim: Nat, full: {lim == L.pow2(32n) : Nat},
    at: {Run.len(fin) == n : U32}, room: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) -> Run.Room(fin, L.pow2(32n)):
  %full : Run.Room(fin, _)
  %Equal.sym(U32, Run.len(fin), n, at) : N.lt(Nat.add(U32.to_nat(_), 3n), lim)
  room

def build(+o: U32, +a: Tree.Tree<U32>, +lim: Nat, +f: Nat, +acc: List<&2, Entry.Entry>,
    +old: {G.Canon(o, a) == True{} : Bool}, +room: N.lt(Nat.add(U32.to_nat(U32.add(o, 1024)), 3n), lim), +full: {lim == L.pow2(32n) : Nat},
    +ge: N.le(U32.to_nat(o), U32.to_nat(U32.add(o, 1024))),
    +head: {U32.to_nat(U32.add(o, 512)) == Nat.add(U32.to_nat(o), 512n) : Nat},
    +end: {U32.to_nat(U32.add(o, 1024)) == Nat.add(U32.to_nat(U32.add(o, 512)), 512n) : Nat},
    +first: {U32.to_nat(o) == Nat.mul(U32.to_nat(U32.shrn(o, 2n)), 4n) : Nat},
    +second: {U32.to_nat(U32.add(o, 512)) == Nat.mul(U32.to_nat(U32.shrn(U32.add(o, 512), 2n)), 4n) : Nat},
    +final: {U32.to_nat(U32.add(o, 1024)) == Nat.mul(U32.to_nat(U32.shrn(U32.add(o, 1024), 2n)), 4n) : Nat},
    +hf: {f == 128n : Nat}, +fb: {512n == Nat.mul(f, 4n) : Nat},
    +count: N.le(Nat.add(Run.blocks(Writer.Buf{o, a}), 0n), Run.blocks(Writer.end(o, a))),
    last: {G.Canon(U32.add(o, 1024), Packed.grow(o, a, U32.add(o, 1024))) == True{} : Bool} &
      Prefix.Prefix(Run.content(Writer.Buf{o, a}), Run.content(Writer.end(o, a))) &
      Lane.Zero(Lane.drop_s(U32.to_nat(o), M.bytes_of(Packed.grow(o, a, U32.add(o, 1024)))))) -> Run.View(Nil{}, acc, Writer.Buf{o, a}, Writer.end(o, a)):
  (+cn, pre, z1) = last
  +n = U32.add(o, 1024)
  +q = U32.add(o, 512)
  +t = Packed.grow(o, a, n)
  +en = U32.to_nat(n)
  +qn = U32.to_nat(q)
  +on = U32.to_nat(o)
  +nw = U32.shrn(n, 2n)
  +d = Local.depth(Local.words(n))
  +cap = L.pow2(d)
  +hu : N.le(lim, L.pow2(32n)) = (%full : N.le(lim, _); N.le_refl(lim))
  +f1 : N.le(Nat.add(on, 512n), en) =
    (%head : N.le(_, en); %Equal.sym(Nat, en, Nat.add(qn, 512n), end) : N.le(qn, _); N.le_add_right(qn, 512n))
  +f2 : N.le(Nat.add(qn, 512n), en) =
    (%Equal.sym(Nat, en, Nat.add(qn, 512n), end) : N.le(Nat.add(qn, 512n), _); N.le_refl(Nat.add(qn, 512n)))
  +cw = Bound.unscale(U32.to_nat(nw), cap, (%final : N.le(_, Nat.mul(cap, 4n)); R.cap_of(n, lim, room, hu)))
  +fw1 : N.le(Nat.add(f, U32.to_nat(U32.shrn(o, 2n))), U32.to_nat(nw)) =
    Bound.words_room(o, f, 512n, U32.to_nat(nw), fb, first,
      (%final : N.le(Nat.add(512n, on), _); %N.add_comm(on, 512n) : N.le(_, en); f1))
  +fw2 : N.le(Nat.add(f, U32.to_nat(U32.shrn(q, 2n))), U32.to_nat(nw)) =
    Bound.words_room(q, f, 512n, U32.to_nat(nw), fb, second,
      (%final : N.le(Nat.add(512n, qn), _); %N.add_comm(qn, 512n) : N.le(_, en); f2))
  final_room = room_at(Writer.end(o, a), n, lim, full, {==}, room)
  attach(Writer.Buf{o, a}, Writer.end(o, a), acc, cn, final_room, pre, count, End.replay(o, n, t, nw, d, f, acc, hf, R.depth_of(n, lim, room, hu), cw,
    shapes(d, t, Shape.shape_copy(d, Packed.as_bits(t), Canon.shape(n, t, cn))), f1, f2,
    (%N.add_comm(f, U32.to_nat(U32.shrn(o, 2n))) : N.le(_, U32.to_nat(nw)); fw1),
    (%N.add_comm(f, U32.to_nat(U32.shrn(q, 2n))) : N.le(_, U32.to_nat(nw)); fw2),
    End.suffix(o, n, t, U32.shrn(o, 2n), Equal.sym(Nat, on, Nat.mul(U32.to_nat(U32.shrn(o, 2n)), 4n), first), z1),
    suffix_after(o, n, t, U32.shrn(q, 2n), q, head, second,
      End.raw_zero(o, n, a, t, Buffer.grow_facts(Local.room(o, n), o, a, n, old, lim, room, hu, ge, {==})))))
