import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-window-growth-proof.bend as G
import ./huff-window-write-proof.bend as Write
import ./huff-written-words-proof.bend as Words
import ./invariant-proof.bend as I
import ./prefix-proof.bend as P
import ./readback-proof.bend as Read
import ./writer-proof.bend as W

def Framed(+msb: Bool, +old: W.State, +next: W.State) -> Type:
  @+p: Nat -> @+n: U32 -> @+prior: N.le(Nat.add(p, U32.to_nat(n)), W.position(old)) -> @+nz: N.lt(0n, U32.to_nat(n)) -> @+width: N.le(U32.to_nat(n), 32n) ->
    {G.field(msb, P.image(next), p, n) == G.field(msb, P.image(old), p, n) : U32}

def room_frame(full: Bool, +msb: Bool, +t: A.Tree, +dep: U32, +q: Nat, valid: W.valid(msb, W.State{t, dep, q})) ->
    Framed(msb, W.State{t, dep, q}, W.room(full, W.State{t, dep, q})):
  match full:
    case False{}: p => n => prior => nz => width => {==}
    case True{}:
      (shape, (hd, (old, clean))) = valid
      p => n => prior => nz => width =>
        G.grow(msb, U32.to_nat(dep), t, p, n, shape, hd, width, N.le_trans(Nat.add(p, U32.to_nat(n)), q, W.capacity(U32.to_nat(dep)), prior, old), nz)

def at_frame(+msb: Bool, s: W.State, +m: U32, +v: U32, valid: W.valid(msb, s),
    +ends: N.le(Nat.add(W.position(s), U32.to_nat(m)), W.capacity(U32.to_nat(Read.depth(s)))), +nz: N.lt(0n, U32.to_nat(m)), +width: N.le(U32.to_nat(m), 32n)) ->
    Framed(msb, s, W.write_at(msb, s, m, v)):
  match s:
    case W.State{+t, +dep, +q}:
      (shape, (+hd, (+hq, clean))) = valid
      +d = U32.to_nat(dep)
      +inside = Read.positive_inside(q, U32.to_nat(m), W.capacity(d), nz, ends)
      p => n => prior => _ => wide => Write.placed(msb, t, d, p, q, n, m, v, hd, prior, hq, wide, Words.ready(msb, t, d, q, m, v, shape, hd, inside, ends, width))

def compose(+msb: Bool, +a: W.State, +b: W.State, +c: W.State, pos: N.le(W.position(a), W.position(b)),
    first: Framed(msb, a, b), second: Framed(msb, b, c)) -> Framed(msb, a, c):
  p => n => prior => nz => width =>
    Equal.trans(U32, G.field(msb, P.image(c), p, n), G.field(msb, P.image(b), p, n), G.field(msb, P.image(a), p, n),
      second(p, n, N.le_trans(Nat.add(p, U32.to_nat(n)), W.position(a), W.position(b), prior, pos), nz, width), first(p, n, prior, nz, width))

def framed_of(+msb: Bool, +t: A.Tree, +dep: U32, +q: Nat, +m: U32, +v: U32,
    valid: W.valid(msb, W.State{t, dep, q}) & (W.valid(msb, W.State{t, dep, q}) & W.valid(msb, W.State{t, dep, q})),
    +room: N.lt(Nat.add(Nat.add(q, U32.to_nat(m)), 31n), L.pow2(35n)), +nz: N.lt(0n, U32.to_nat(m)), +width: N.le(U32.to_nat(m), 32n)) ->
    Framed(msb, W.State{t, dep, q}, W.write(msb, W.State{t, dep, q}, m, v)):
  (old, (first, bound)) = valid
  +s : W.State = W.State{t, dep, q}
  +full = U32.is_lt(U32.shln(1, U32.to_nat(dep)), B.pos.words(Nat.add(q, U32.to_nat(m))))
  +mid = W.room(full, s)
  +out = W.write_at(msb, mid, m, v)
  +pos = W.room_position(full, s)
  %Equal.sym(W.State, W.write(msb, s, m, v), out, Read.write_unclamped(msb, t, dep, q, m, v, width)) : Framed(msb, s, _)
  compose(msb, s, mid, out, (%Equal.sym(Nat, W.position(mid), q, pos) : N.le(q, _); N.le_refl(q)), room_frame(full, msb, t, dep, q, old),
    at_frame(msb, mid, m, v, I.room_preserves(msb, t, dep, q, m, width, room, first),
      (%Equal.sym(Nat, W.position(mid), q, pos) : N.le(Nat.add(_, U32.to_nat(m)), W.capacity(U32.to_nat(Read.depth(mid))));
       %Equal.sym(U32, Read.depth(mid), Bool.pick(U32, full, U32.add(dep, 1), dep), Read.room_depth(full, t, dep, q)) : N.le(Nat.add(q, U32.to_nat(m)), W.capacity(U32.to_nat(_)));
       I.room_covers(msb, t, dep, q, m, width, room, bound)), nz, width))

def framed_pair(+msb: Bool, +t: A.Tree, +dep: U32, +q: Nat, +m: U32, +v: U32,
    copies: W.valid(msb, W.State{t, dep, q}) & W.valid(msb, W.State{t, dep, q}),
    room: N.lt(Nat.add(Nat.add(q, U32.to_nat(m)), 31n), L.pow2(35n)), nz: N.lt(0n, U32.to_nat(m)), width: N.le(U32.to_nat(m), 32n)) ->
    Framed(msb, W.State{t, dep, q}, W.write(msb, W.State{t, dep, q}, m, v)):
  (a, b) = copies
  framed_of(msb, t, dep, q, m, v, (a, I.valid_copy(msb, W.State{t, dep, q}, b)), room, nz, width)

# Keep the room proof's position unchanged during conversion: bendlang/bend#1071.
def framed_eta(+msb: Bool, +s: W.State, +m: U32, +v: U32,
    proof: Framed(msb, W.State{P.image(s), P.depth(s), W.position(s)}, W.write(msb, W.State{P.image(s), P.depth(s), W.position(s)}, m, v))) ->
    Framed(msb, s, W.write(msb, s, m, v)):
  %Equal.sym(W.State, s, W.State{P.image(s), P.depth(s), W.position(s)}, P.state_eta(s)) : Framed(msb, _, W.write(msb, _, m, v))
  proof

def framed(+msb: Bool, +s: W.State, +m: U32, +v: U32, valid: W.valid(msb, s),
    room: N.lt(Nat.add(Nat.add(W.position(s), U32.to_nat(m)), 31n), L.pow2(35n)), nz: N.lt(0n, U32.to_nat(m)), width: N.le(U32.to_nat(m), 32n)) ->
    Framed(msb, s, W.write(msb, s, m, v)):
  +t = P.image(s)
  +d = P.depth(s)
  +q = W.position(s)
  framed_eta(msb, s, m, v, framed_pair(msb, t, d, q, m, v, I.valid_copy(msb, W.State{t, d, q}, P.valid_eta(msb, s, valid)), room, nz, width))
