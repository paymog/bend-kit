import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./huff-block-proof.bend as Block
import ./huff-count-nat-proof.bend as W
import ./huff-reserve-proof.bend as R
import ./huff-reserve-fresh-proof.bend as Fresh
import ./huff-reserve-owner-proof.bend as O
import ./huff-secondary-index-proof.bend as Index

def offset_nat(+e: U32, +used: U32, +suffix: U32, +base: U32, +cap: Nat, +limit: Nat, +rank: Nat, +count: Nat, +w: Nat,
    mod_eq: {L.pow2(32n) == limit : Nat}, cap_eq: {L.pow2(U32.to_nat(27)) == cap : Nat},
    word: N.lt(U32.to_nat(used), limit), pointer: N.le(U32.to_nat(used), cap),
    total: {U32.to_nat(used) == Nat.mul(count, w) : Nat}, entry: {e == R.pointer(base) : U32},
    +base_at: {U32.to_nat(base) == Nat.mul(rank, w) : Nat}, allocated: N.lt(rank, count), inside: N.lt(U32.to_nat(suffix), w)) ->
    {U32.to_nat(U32.add(U32.shrn(e, 5n), suffix)) == Nat.add(Nat.mul(rank, w), U32.to_nat(suffix)) : Nat}:
  +a = U32.to_nat(base)
  +b = U32.to_nat(suffix)
  +u = U32.to_nat(used)
  +sum = Nat.add(a, b)
  +small = Index.offset(used, suffix, rank, base, count, w, total, base_at, allocated, inside)
  +ok = N.lt_of_lt_of_le(a, u, cap, Index.base_bound(a, b, u, small), pointer)
  +ptr = Index.decode_base(e, base, cap, cap_eq, entry, ok)
  %Equal.sym(U32, U32.shrn(e, 5n), base, ptr) : {U32.to_nat(U32.add(_, suffix)) == Nat.add(Nat.mul(rank, w), b) : Nat}
  %base_at : {U32.to_nat(U32.add(base, suffix)) == Nat.add(_, b) : Nat}
  W.add(base, suffix, limit, mod_eq, N.lt_trans(sum, u, limit, small, word))

def same_rank(+ex: U32, +ey: U32, +base_x: U32, +base_y: U32, +r: Nat, +s: Nat, +w: Nat,
    eq: {r == s : Nat}, px: {ex == R.pointer(base_x) : U32}, py: {ey == R.pointer(base_y) : U32},
    ax: {U32.to_nat(base_x) == Nat.mul(r, w) : Nat}, ay: {U32.to_nat(base_y) == Nat.mul(s, w) : Nat}) -> {ex == ey : U32}:
  +bx = U32.to_nat(base_x)
  +by = U32.to_nat(base_y)
  +m = Nat.mul(s, w)
  +x = R.pointer(base_x)
  +y = R.pointer(base_y)
  base_eq : {base_x == base_y : U32} = L.u32_to_nat_inj(base_x, base_y,
    Equal.trans(Nat, bx, m, by, (%eq : {bx == Nat.mul(_, w) : Nat}; ax), Equal.sym(Nat, by, m, ay)))
  Equal.trans(U32, ex, y, ey, Equal.trans(U32, ex, x, y, px, Equal.cong(U32, U32, R.pointer, base_x, base_y, base_eq)), Equal.sym(U32, ey, y, py))

def impossible(+x: Nat, +y: Nat, eq: {x == y : Nat}, lt: N.lt(x, y)) -> Empty:
  contradiction : N.lt(y, y) = (%eq : N.lt(_, y); lt)
  N.lt_irrefl(y)(contradiction)

def no_overlap(x_lt_y: Bool, y_lt_x: Bool, +x: Nat, +y: Nat, +w: Nat, +a: Nat, +b: Nat,
    xy: {Nat.is_lt(x, y) == x_lt_y : Bool}, yx: {Nat.is_lt(y, x) == y_lt_x : Bool}, aa: N.lt(a, w), bb: N.lt(b, w),
    ranks: {x == y : Nat} -> Empty, eq: {Nat.add(Nat.mul(x, w), a) == Nat.add(Nat.mul(y, w), b) : Nat}) -> Empty:
  match x_lt_y y_lt_x:
    case True{} _:
      impossible(Nat.add(Nat.mul(x, w), a), Nat.add(Nat.mul(y, w), b), eq, Block.before(x, y, w, a, b, xy, aa))
    case False{} True{}:
      impossible(Nat.add(Nat.mul(y, w), b), Nat.add(Nat.mul(x, w), a), Equal.sym(Nat, Nat.add(Nat.mul(x, w), a), Nat.add(Nat.mul(y, w), b), eq), Block.before(y, x, w, b, a, yx, bb))
    case False{} False{}:
      ranks(N.le_antisymm(x, y, N.le_of_not_lt(y, x, yx), N.le_of_not_lt(x, y, xy)))

def disjoint(+x: U32, +y: U32, +sx: U32, +sy: U32, +used: U32, +w: Nat, +cx: Nat, +cy: Nat, +limit: Nat, +cap: Nat,
    +mod_eq: {L.pow2(32n) == limit : Nat}, +cap_eq: {L.pow2(U32.to_nat(27)) == cap : Nat}, +word: N.lt(U32.to_nat(used), limit), +pointer: N.le(U32.to_nat(used), cap),
    ledger_x: {U32.to_nat(used) == Nat.mul(cx, w) : Nat}, ledger_y: {U32.to_nat(used) == Nat.mul(cy, w) : Nat},
    +hx: N.lt(U32.to_nat(sx), w), +hy: N.lt(U32.to_nat(sy), w), apart: Fresh.Apart(x, y), nz: {U32.is_eq(x, 0) == False{} : Bool},
    ax: O.Allocation<x, cx, w>, ay: O.Allocation<y, cy, w>, eq: {U32.add(U32.shrn(x, 5n), sx) == U32.add(U32.shrn(y, 5n), sy) : U32}) -> Empty:
  O.Allocated{+r, +base_x, +px, +rx, lx} = ax
  O.Allocated{+s, +base_y, +py, +ry, ly} = ay
  +ix = U32.add(U32.shrn(x, 5n), sx)
  +iy = U32.add(U32.shrn(y, 5n), sy)
  +a = U32.to_nat(sx)
  +b = U32.to_nat(sy)
  +p = Nat.add(Nat.mul(r, w), a)
  +q = Nat.add(Nat.mul(s, w), b)
  at_x : {U32.to_nat(ix) == p : Nat} = offset_nat(x, used, sx, base_x, cap, limit, r, cx, w, mod_eq, cap_eq, word, pointer, ledger_x, px, rx, lx, hx)
  at_y : {U32.to_nat(iy) == q : Nat} = offset_nat(y, used, sy, base_y, cap, limit, s, cy, w, mod_eq, cap_eq, word, pointer, ledger_y, py, ry, ly, hy)
  hits : {p == q : Nat} = Equal.trans(Nat, p, U32.to_nat(iy), q,
    Equal.trans(Nat, p, U32.to_nat(ix), U32.to_nat(iy), Equal.sym(Nat, U32.to_nat(ix), p, at_x), Equal.cong(U32, Nat, U32.to_nat, ix, iy, eq)), at_y)
  no_overlap(Nat.is_lt(r, s), Nat.is_lt(s, r), r, s, w, a, b, {==}, {==}, hx, hy,
    same => apart(same_rank(x, y, base_x, base_y, r, s, w, same, px, py, rx, ry), nz), hits)
