import Base
import ./archive-alignment-proof.bend as Align
import ./archive-bounds-proof.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def factor(+q: Nat, +block: Nat, +nt: Nat, +on: Nat, +end: Nat,
    +align: {on == Nat.mul(q, block) : Nat}, +dbl: {end == Nat.add(block, block) : Nat},
    eq: {nt == Nat.add(on, end) : Nat}) -> {nt == Nat.mul(2n+q, block) : Nat}:
  +a = Nat.mul(q, block)
  +b = Nat.mul(1n+q, block)
  +c = Nat.mul(2n+q, block)
  %Equal.sym(Nat, c, Nat.add(b, block), Align.next_mul(1n+q, block)) : {nt == _ : Nat}
  %Equal.sym(Nat, b, Nat.add(a, block), Align.next_mul(q, block)) : {nt == Nat.add(_, block) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, block), block), Nat.add(a, Nat.add(block, block)), N.add_assoc(a, block, block)) : {nt == _ : Nat}
  %align : {nt == Nat.add(_, Nat.add(block, block)) : Nat}
  %dbl : {nt == Nat.add(on, _) : Nat}
  eq

def room(+n: U32, +q: Nat, +block: Nat, +limit: Nat, +max_blocks: Nat,
    +eq: {limit == L.pow2(32n) : Nat}, +pow: {limit == Nat.mul(max_blocks, block) : Nat},
    +align: {U32.to_nat(n) == Nat.mul(q, block) : Nat}, +slack: N.lt(3n, block)) -> N.lt(Nat.add(U32.to_nat(n), 3n), limit):
  Align.aligned_room(q, max_blocks, block, 3n, U32.to_nat(n), limit, align, pow, slack,
    (%Equal.sym(Nat, limit, L.pow2(32n), eq) : N.lt(U32.to_nat(n), _); L.u32_to_nat_lt(n)))

def word_factor(+q: Nat, +b: Nat, +w: Nat, +x: Nat, +e: {x == Nat.mul(q, b) : Nat}, scale: {b == Nat.mul(w, 4n) : Nat}) ->
    {x == Nat.mul(Nat.mul(q, w), 4n) : Nat}:
  %Equal.sym(Nat, Nat.mul(Nat.mul(q, w), 4n), Nat.mul(q, Nat.mul(w, 4n)), N.mul_assoc(q, w, 4n)) : {x == _ : Nat}
  %scale : {x == Nat.mul(q, _) : Nat}
  e

def join_bounds(+o: U32, +h: U32, +end: U32, +lim: U32,
    +same: {U32.to_nat(end) == Nat.add(U32.to_nat(h), U32.to_nat(h)) : Nat},
    +fit: N.le(Nat.add(U32.to_nat(o), U32.to_nat(end)), U32.to_nat(lim))) ->
    {U32.to_nat(U32.add(o, h)) == Nat.add(U32.to_nat(o), U32.to_nat(h)) : Nat} &
    {U32.to_nat(U32.add(o, end)) == Nat.add(U32.to_nat(U32.add(o, h)), U32.to_nat(h)) : Nat}:
  +a = U32.to_nat(o)
  +b = U32.to_nat(h)
  +x = U32.to_nat(end)
  +p = U32.add(o, h)
  +en = U32.add(o, end)
  +eligible : N.le(Nat.add(a, b), U32.to_nat(lim)) =
    N.le_trans(Nat.add(a, b), Nat.add(a, x), U32.to_nat(lim),
      N.add_le_add_left(b, x, a, (%Equal.sym(Nat, x, Nat.add(b, b), same) : N.le(b, _); N.le_add_right(b, b))), fit)
  +eh = B.exact(o, h, lim, eligible)
  (eh, (%Equal.sym(Nat, U32.to_nat(p), Nat.add(a, b), eh) : {U32.to_nat(en) == Nat.add(_, b) : Nat};
    %Equal.sym(Nat, Nat.add(Nat.add(a, b), b), Nat.add(a, Nat.add(b, b)), N.add_assoc(a, b, b)) : {U32.to_nat(en) == _ : Nat};
    %same : {U32.to_nat(en) == Nat.add(a, _) : Nat};
    B.exact(o, end, lim, fit)))
