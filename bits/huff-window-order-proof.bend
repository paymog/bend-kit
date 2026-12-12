import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./capacity-proof.bend as C
import ./field-proof.bend as F
import ./position-proof.bend as P
import ./writer-proof.bend as W

type Relation<-k: U32, -j: U32, -s: U32, -c: U32, -n: U32> is Data:
  Same{index: {k == j : U32}, fit: N.le(Nat.add(U32.to_nat(s), U32.to_nat(n)), U32.to_nat(c))}
  Adjacent{first: N.lt(U32.to_nat(k), U32.to_nat(j)), index: {U32.add(k, 1) == j : U32},
    fit: N.le(U32.to_nat(n), Nat.add(U32.to_nat(U32.sub(32, s)), U32.to_nat(c)))}
  Older{first: N.lt(U32.to_nat(k), U32.to_nat(j)), second: N.lt(U32.to_nat(U32.add(k, 1)), U32.to_nat(j))}

def cancel(+base: Nat, +a: Nat, +b: Nat, e: N.le(Nat.add(base, a), Nat.add(base, b))) -> N.le(a, b):
  match base:
    case 0n: e
    case 1n+ +p: cancel(p, a, b, e)

def room_pair(+p: Nat, +q: Nat, +k: Nat, +j: Nat, +s: Nat, +c: Nat, +n: Nat,
    a: {Nat.add(Nat.mul(k, 32n), s) == p : Nat}, b: {Nat.add(Nat.mul(j, 32n), c) == q : Nat}, hp: N.le(Nat.add(p, n), q)) ->
    N.le(Nat.add(Nat.mul(k, 32n), Nat.add(s, n)), Nat.add(Nat.mul(j, 32n), c)):
  %Equal.sym(Nat, Nat.add(Nat.mul(j, 32n), c), q, b) : N.le(Nat.add(Nat.mul(k, 32n), Nat.add(s, n)), _)
  %Equal.sym(Nat, Nat.add(Nat.mul(k, 32n), Nat.add(s, n)), Nat.add(Nat.add(Nat.mul(k, 32n), s), n), N.add_assoc_sym(Nat.mul(k, 32n), s, n)) : N.le(_, q)
  %Equal.sym(Nat, Nat.add(Nat.mul(k, 32n), s), p, a) : N.le(Nat.add(_, n), q)
  hp

def gap_fit(+s: U32, +c: U32, +n: U32, off: N.le(U32.to_nat(s), 32n), fit: N.le(Nat.add(U32.to_nat(s), U32.to_nat(n)), Nat.add(32n, U32.to_nat(c)))) ->
    N.le(U32.to_nat(n), Nat.add(U32.to_nat(U32.sub(32, s)), U32.to_nat(c))):
  +a = U32.to_nat(s)
  +b = U32.to_nat(c)
  +g = U32.to_nat(U32.sub(32, s))
  +l = U32.to_nat(n)
  cancel(a, l, Nat.add(g, b), (%N.add_assoc(a, g, b) : N.le(Nat.add(a, l), _); %Equal.sym(Nat, Nat.add(a, g), 32n, F.complement_sum(s, off)) : N.le(Nat.add(a, l), Nat.add(_, b)); fit))

def adjacent_fit(+k: Nat, +s: Nat, +c: Nat, +n: Nat,
    room: N.le(Nat.add(Nat.mul(k, 32n), Nat.add(s, n)), Nat.add(Nat.mul(1n+k, 32n), c))) -> N.le(Nat.add(s, n), Nat.add(32n, c)):
  +base = Nat.mul(k, 32n)
  cancel(base, Nat.add(s, n), Nat.add(32n, c),
    (%N.add_assoc(base, 32n, c) : N.le(Nat.add(base, Nat.add(s, n)), _);
     %N.succ_mul(k, 32n) : N.le(Nat.add(base, Nat.add(s, n)), Nat.add(_, c)); room))

def lt_ne(a: Nat, b: Nat, le: N.le(a, b), different: {Nat.is_eq(a, b) == False{} : Bool}) -> N.lt(a, b):
  match a b:
    case 0n 0n: Equal.sym(Bool, True{}, False{}, different)
    case 0n 1n+ +q: {==}
    case 1n+ +p 0n: le
    case 1n+ +p 1n+ +q: lt_ne(p, q, le, different)

def nearer(same: Bool, +k: U32, +j: U32, +s: U32, +c: U32, +n: U32, +closer: N.lt(U32.to_nat(k), U32.to_nat(j)),
    test: {Nat.is_eq(1n+U32.to_nat(k), U32.to_nat(j)) == same : Bool}, next: {U32.to_nat(U32.add(k, 1)) == 1n+U32.to_nat(k) : Nat},
    off: N.le(U32.to_nat(s), 32n),
    room: N.le(Nat.add(Nat.mul(U32.to_nat(k), 32n), Nat.add(U32.to_nat(s), U32.to_nat(n))), Nat.add(Nat.mul(U32.to_nat(j), 32n), U32.to_nat(c)))) -> Relation<k, j, s, c, n>:
  match same:
    case True{}:
      +a = U32.to_nat(k)
      +b = U32.to_nat(j)
      +eq = N.eq_of_is_eq(1n+a, b, test)
      Adjacent{closer, L.u32_to_nat_inj(U32.add(k, 1), j, Equal.trans(Nat, U32.to_nat(U32.add(k, 1)), 1n+a, b, next, eq)),
        gap_fit(s, c, n, off, adjacent_fit(a, U32.to_nat(s), U32.to_nat(c), U32.to_nat(n),
          (%Equal.sym(Nat, 1n+a, b, eq) : N.le(Nat.add(Nat.mul(a, 32n), Nat.add(U32.to_nat(s), U32.to_nat(n))), Nat.add(Nat.mul(_, 32n), U32.to_nat(c))); room)))}
    case False{}:
      +a = U32.to_nat(k)
      +b = U32.to_nat(j)
      +le = N.succ_le_of_lt(a, b, closer)
      +strict : N.lt(1n+a, b) = lt_ne(1n+a, b, le, test)
      Older{closer, (%Equal.sym(Nat, U32.to_nat(U32.add(k, 1)), 1n+a, next) : N.lt(_, b); strict)}

def locate(same: Bool, +k: U32, +j: U32, +s: U32, +c: U32, +n: U32,
    test: {Nat.is_eq(U32.to_nat(k), U32.to_nat(j)) == same : Bool}, le: N.le(U32.to_nat(k), U32.to_nat(j)),
    next: {U32.to_nat(U32.add(k, 1)) == 1n+U32.to_nat(k) : Nat}, off: N.le(U32.to_nat(s), 32n),
    room: N.le(Nat.add(Nat.mul(U32.to_nat(k), 32n), Nat.add(U32.to_nat(s), U32.to_nat(n))), Nat.add(Nat.mul(U32.to_nat(j), 32n), U32.to_nat(c)))) -> Relation<k, j, s, c, n>:
  match same:
    case True{}:
      +a = U32.to_nat(k)
      +b = U32.to_nat(j)
      +x = Nat.add(U32.to_nat(s), U32.to_nat(n))
      +y = U32.to_nat(c)
      +eq = N.eq_of_is_eq(a, b, test)
      Same{L.u32_to_nat_inj(k, j, eq), cancel(Nat.mul(a, 32n), x, y, (%Equal.sym(Nat, a, b, eq) : N.le(Nat.add(Nat.mul(a, 32n), x), Nat.add(Nat.mul(_, 32n), y)); room))}
    case False{}:
      nearer(Nat.is_eq(1n+U32.to_nat(k), U32.to_nat(j)), k, j, s, c, n, lt_ne(U32.to_nat(k), U32.to_nat(j), le, test), {==}, next, off, room)

def order(+d: Nat, +p: Nat, +q: Nat, +n: U32, +hd: N.lt(d, 31n), +hp: N.le(Nat.add(p, U32.to_nat(n)), q), +hq: N.le(q, W.capacity(d))) ->
    Relation<B.pos.index(p), B.pos.index(q), B.pos.offset(p), B.pos.offset(q), n>:
  +pn = N.le_trans(p, Nat.add(p, U32.to_nat(n)), q, N.le_add_right(p, U32.to_nat(n)), hp)
  +pc = N.le_trans(p, q, W.capacity(d), pn, hq)
  +k = B.pos.index(p)
  +j = B.pos.index(q)
  +a = U32.to_nat(k)
  +b = U32.to_nat(j)
  +s = B.pos.offset(p)
  +c = B.pos.offset(q)
  +pr = C.position_bound(d, p, hd, pc)
  +qr = C.position_bound(d, q, hd, hq)
  +le : N.le(a, b) = (%Equal.sym(Nat, a, Nat.div(p, 32n), P.index_nat(p, pr)) : N.le(_, b);
    %Equal.sym(Nat, b, Nat.div(q, 32n), P.index_nat(q, qr)) : N.le(Nat.div(p, 32n), _); N.div_le_div(p, q, 31n, pn))
  locate(Nat.is_eq(a, b), k, j, s, c, n, {==}, le, C.next_index_nat(d, p, hd, pc),
    N.le_trans(U32.to_nat(s), 31n, 32n, P.offset_bound(p), {==}), room_pair(p, q, a, b, U32.to_nat(s), U32.to_nat(c), U32.to_nat(n), P.position_split(p, pr), P.position_split(q, qr), hp))
