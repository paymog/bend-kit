import Base
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ./frame-window-proof.bend as Window
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def left_of(+n: U32, +t: Tree.Tree<U32>, +lim: Nat, can: Wire.Canon(n, t), +bound: Wire.Bounded(n, lim),
    +fits: MNat.le(lim, Lemmas.pow2(32n)), facts: Window.AppendFacts(0, Packed.alloc(0), n, t)) ->
    {Bytes.append(Bytes.new(0), Head.buf(n, t)) == Head.buf(n, t) : Bytes.Bytes}:
  (txt, canon) = facts
  %Equal.sym(Bytes.Bytes, Bytes.append(Bytes.new(0), Head.buf(n, t)), Head.buf(U32.add(0, n), Packed.append(0, Packed.alloc(0), n, t)),
      Hub.append_bridge(0, Packed.alloc(0), n, t)) : {_ == Head.buf(n, t) : Bytes.Bytes}
  Window.same_bytes(U32.add(0, n), Packed.append(0, Packed.alloc(0), n, t), n, t, lim,
    canon, can, Window.append_bound(0, n, lim, bound, fits), bound, fits, txt)

def left(+n: U32, +t: Tree.Tree<U32>, +lim: Nat, +can: Wire.Canon(n, t), +bound: Wire.Bounded(n, lim),
    +fits: MNat.le(lim, Lemmas.pow2(32n))) -> {Bytes.append(Bytes.new(0), Head.buf(n, t)) == Head.buf(n, t) : Bytes.Bytes}:
  left_of(n, t, lim, can, bound, fits, Window.append_facts(0, Packed.alloc(0), n, t, lim, {==}, can, bound, fits))

def snapshot(+n: U32, -a: Array<U32>, +lim: Nat, can: {Wire.canonical(Bytes.Bytes{n, a}) == True{} : Bool},
    bound: Wire.Bounded(n, lim), fits: MNat.le(lim, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) ->
    {Bytes.append(Bytes.new(0), Bytes.Bytes{n, a}) == Bytes.Bytes{n, a} : Bytes.Bytes}:
  match snap:
    case Tuple{+t, Tuple{+e, _}}:
      c : Wire.Canon(n, t) = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, e) : {Wire.canonical(Bytes.Bytes{n, _}) == True{} : Bool}; can)
      %e : {Bytes.append(Bytes.new(0), Bytes.Bytes{n, _}) == Bytes.Bytes{n, _} : Bytes.Bytes}
      left(n, t, lim, c, bound, fits)

def identity(b: Bytes.Bytes, +lim: Nat, can: {Wire.canonical(b) == True{} : Bool},
    bound: Wire.Bounded(Wire.size(b), lim), fits: MNat.le(lim, Lemmas.pow2(32n))) -> {Bytes.append(Bytes.new(0), b) == b : Bytes.Bytes}:
  match b:
    case Bytes.Bytes{+n, a}:
      snapshot(n, a, lim, can, bound, fits, Tree.snapshot(U32, a))
