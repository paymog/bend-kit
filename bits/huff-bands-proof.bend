import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./huff-kraft.bend as K

def start(~S: Data, ~count: S -> Nat -> Nat, l: Nat, +s: S) -> Nat:
  match l:
    case 0n:
      0n
    case 1n+ +p:
      Nat.double(Nat.add(start(~S, ~count, p, s), count(s, p)))

def finish(~S: Data, ~count: S -> Nat -> Nat, +l: Nat, +s: S) -> Nat:
  Nat.add(start(~S, ~count, l, s), count(s, l))

# Express both endpoints at the same width. The later length's start is at
# or after the exclusive end of all the codes of the earlier length.
def bands(~S: Data, ~count: S -> Nat -> Nat, gap: Nat, +l: Nat, +p: Nat, +s: S) ->
    N.le(K.scale(1n+Nat.add(gap, p), finish(~S, ~count, l, s)), K.scale(p, start(~S, ~count, 1n+Nat.add(gap, l), s))):
  match gap:
    case 0n:
      N.le_refl(K.scale(p, Nat.double(finish(~S, ~count, l, s))))
    case 1n+ +q:
      +r : Nat = 1n+Nat.add(q, l)
      +edge = finish(~S, ~count, l, s)
      +old = start(~S, ~count, r, s)
      +new = Nat.add(old, count(s, r))
      %N.add_succ(q, p) : N.le(K.scale(1n+_, edge), K.scale(1n+p, new))
      N.le_trans(K.scale(1n+Nat.add(q, 1n+p), edge), K.scale(1n+p, old), K.scale(1n+p, new),
        bands(~S, ~count, q, l, 1n+p, s), K.scale_le(1n+p, old, new, N.le_add_right(old, count(s, r))))

def within(~S: Data, ~count: S -> Nat -> Nat, +l: Nat, +p: Nat, +s: S, +rank: Nat, valid: N.lt(rank, count(s, l))) ->
    N.le(K.scale(p, 1n+Nat.add(start(~S, ~count, l, s), rank)), K.scale(p, finish(~S, ~count, l, s))):
  +first = start(~S, ~count, l, s)
  %N.add_succ(first, rank) : N.le(K.scale(p, _), K.scale(p, finish(~S, ~count, l, s)))
  K.scale_le(p, Nat.add(first, 1n+rank), Nat.add(first, count(s, l)),
    N.add_le_add_left(1n+rank, count(s, l), first, N.succ_le_of_lt(rank, count(s, l), valid)))
