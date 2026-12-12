import Base
import ./archive-bounds-proof.bend as B
import ./pax-cursor-geometry-proof.bend as C
import ./frame-budget-order-proof.bend as Order
import ./tar.bend as Tar
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
def two_steps(+q: Nat, at_least: N.le(1n, q)) -> {Nat.add(q, 2n) == 3n+Nat.sub(q, 1n) : Nat}:
  +r = Nat.sub(q, 1n)
  %N.add_sub_of_le(1n, q, at_least) : {Nat.add(_, 2n) == 3n+r : Nat}
  Equal.cong(Nat, Nat, x => 1n+x, Nat.add(r, 2n), 2n+r, N.add_comm(r, 2n))

def fuel(+v: U32, +large: N.le(4n, U32.to_nat(v))) -> &f: Nat -> {U32.to_nat(U32.add(U32.shrn(v, 1n), 2)) == 3n+f : Nat}:
  +x = U32.to_nat(v)
  +half = U32.shrn(v, 1n)
  +qn = U32.to_nat(half)
  +q = Nat.div(x, 2n)
  +eq : {qn == q : Nat} = (%Equal.sym(Nat, L.pow2(1n), 2n, {==}) : {qn == Nat.div(x, _) : Nat}; Field.shrn_nat(v, 1n))
  +base : N.le(2n, q) =
    (%Equal.sym(Bool, Nat.is_le(2n, q), Nat.is_le(Nat.mul(2n, 2n), x), N.le_div_iff_mul_le(2n, x, 1n)) : {_ == True{} : Bool}; large)
  +safe : N.le(Nat.add(q, 2n), x) =
    N.le_trans(Nat.add(q, 2n), Nat.mul(q, 2n), x,
      (%Equal.sym(Nat, Nat.mul(q, 2n), Nat.add(q, q), N.mul_two(q)) : N.le(Nat.add(q, 2n), _); N.add_le_add_left(2n, q, q, base)),
      N.div_mul_le_self(x, 2n))
  +bound : N.le(Nat.add(qn, U32.to_nat(2)), x) =
    (%Equal.sym(Nat, qn, q, eq) : N.le(Nat.add(_, 2n), x); safe)
  +f = Nat.sub(q, 1n)
  (f, Equal.trans(Nat, U32.to_nat(U32.add(half, 2)), Nat.add(qn, 2n), 3n+f, B.exact(half, 2, v, bound),
    (%Equal.sym(Nat, qn, q, eq) : {Nat.add(_, 2n) == 3n+f : Nat}; two_steps(q, N.le_trans(1n, 2n, q, {==}, base)))))

def subtract(+x: U32, +y: U32, +n: Nat, +eq: {U32.to_nat(x) == Nat.add(U32.to_nat(y), n) : Nat}) -> {U32.to_nat(U32.sub(x, y)) == n : Nat}:
  +b = U32.to_nat(y)
  +a = U32.to_nat(x)
  +h : N.le(b, a) = (%Equal.sym(Nat, a, Nat.add(b, n), eq) : N.le(b, _); N.le_add_right(b, n))
  %Equal.sym(Nat, U32.to_nat(U32.sub(x, y)), Nat.sub(a, b), L.u32_sub_nat(x, y, h)) : {_ == n : Nat}
  %Equal.sym(Nat, a, Nat.add(b, n), eq) : {Nat.sub(_, b) == n : Nat}
  %Equal.sym(Nat, Nat.add(b, n), Nat.add(n, b), N.add_comm(b, n)) : {Nat.sub(_, b) == n : Nat}
  N.add_sub_cancel(n, b)

def path_body(+v: U32, +n: Nat, length: {U32.to_nat(v) == Nat.add(Nat.add(n, 7n), U32.to_nat(Tar.digits(v))) : Nat}) ->
    {U32.to_nat(U32.sub(U32.sub(v, Tar.digits(v)), 2)) == Nat.add(5n, n) : Nat}:
  +d = Tar.digits(v)
  +dn = U32.to_nat(d)
  +base = U32.sub(v, d)
  +all = Nat.add(n, 7n)
  +size = Nat.add(5n, n)
  +data : {U32.to_nat(base) == all : Nat} = subtract(v, d, all,
    Equal.trans(Nat, U32.to_nat(v), Nat.add(all, dn), Nat.add(dn, all), length, N.add_comm(all, dn)))
  subtract(base, 2, size,
    Equal.trans(Nat, U32.to_nat(base), all, Nat.add(2n, size), data, N.add_comm(n, 7n)))

type BodyRoom<-len: U32, -p: U32, -key: U32, -hi: U32, -w: U32, -nl: U32> is Data:
  BodyReady{
    region: {Bytes.Cursor.fits(len, key, p, hi, w) == True{} : Bool},
    key_fit: {Bytes.Cursor.fits(len, key, key, U32.add(key, w), 5) == True{} : Bool},
    path_count: {U32.sub(U32.add(key, w), U32.add(key, 5)) == nl : U32},
    line_fit: {Bytes.Cursor.fits(len, U32.add(key, w), p, hi, 1) == True{} : Bool},
    line_bound: {U32.is_lt(U32.add(key, w), len) == True{} : Bool},
    end_at: {U32.add(U32.add(key, w), 1) == hi : U32}}

def body_room(+len: U32, +p: U32, +key: U32, +hi: U32, +w: U32, +nl: U32,
    +before: N.le(U32.to_nat(p), U32.to_nat(key)), +after: N.le(U32.to_nat(hi), U32.to_nat(len)),
    +end: {U32.to_nat(hi) == 1n+Nat.add(U32.to_nat(key), U32.to_nat(w)) : Nat},
    +count: {U32.to_nat(w) == Nat.add(5n, U32.to_nat(nl)) : Nat}) -> BodyRoom<len, p, key, hi, w, nl>:
  +k = U32.to_nat(key)
  +wn = U32.to_nat(w)
  +hn = U32.to_nat(hi)
  +z = U32.add(key, w)
  +i = U32.add(key, 5)
  +a = Nat.add(k, wn)
  +b = Nat.add(k, 5n)
  +n = U32.to_nat(nl)
  +room : N.le(a, hn) = (%Equal.sym(Nat, hn, 1n+a, end) : N.le(a, _); N.le_of_lt(a, 1n+a, N.lt_succ_self(a)))
  +ze = B.exact(key, w, hi, room)
  +key_room : N.le(b, U32.to_nat(z)) =
    (%Equal.sym(Nat, U32.to_nat(z), a, ze) : N.le(b, _);
     %Equal.sym(Nat, wn, Nat.add(5n, n), count) : N.le(b, Nat.add(k, _));
     N.add_le_add_left(5n, Nat.add(5n, n), k, N.le_add_right(5n, n)))
  +ie = B.exact(key, 5, z, key_room)
  +eq : {U32.to_nat(z) == Nat.add(U32.to_nat(i), n) : Nat} =
    (%Equal.sym(Nat, U32.to_nat(i), b, ie) : {U32.to_nat(z) == Nat.add(_, n) : Nat};
     %Equal.sym(Nat, U32.to_nat(z), a, ze) : {_ == Nat.add(b, n) : Nat};
     %Equal.sym(Nat, wn, Nat.add(5n, n), count) : {Nat.add(k, _) == Nat.add(b, n) : Nat};
     Equal.sym(Nat, Nat.add(b, n), Nat.add(k, Nat.add(5n, n)), N.add_assoc(k, 5n, n)))
  +finish : {Nat.add(U32.to_nat(z), 1n) == hn : Nat} =
    (%Equal.sym(Nat, U32.to_nat(z), a, ze) : {Nat.add(_, 1n) == hn : Nat};
     Equal.trans(Nat, Nat.add(a, 1n), 1n+a, hn, N.add_comm(a, 1n), Equal.sym(Nat, hn, 1n+a, end)))
  +line_room : N.le(Nat.add(U32.to_nat(z), 1n), hn) = (%Equal.sym(Nat, Nat.add(U32.to_nat(z), 1n), hn, finish) : N.le(_, hn); N.le_refl(hn))
  +key_le = N.le_trans(k, a, U32.to_nat(z), N.le_add_right(k, wn), (%Equal.sym(Nat, U32.to_nat(z), a, ze) : N.le(a, _); N.le_refl(a)))
  +line_lt : N.lt(U32.to_nat(z), U32.to_nat(len)) =
    N.lt_of_lt_of_le(U32.to_nat(z), hn, U32.to_nat(len),
      (%finish : N.lt(U32.to_nat(z), _);
       %Equal.sym(Nat, Nat.add(U32.to_nat(z), 1n), 1n+U32.to_nat(z), N.add_comm(U32.to_nat(z), 1n)) : N.lt(U32.to_nat(z), _);
       N.lt_succ_self(U32.to_nat(z))), after)
  BodyReady{B.cursor(len, key, p, hi, w, before, after, room),
    B.cursor(len, key, key, z, 5, N.le_refl(k), N.le_trans(U32.to_nat(z), hn, U32.to_nat(len), B.after(key, w, hi, room), after), key_room),
    C.minus(z, i, nl, eq),
    B.cursor(len, z, p, hi, 1, N.le_trans(U32.to_nat(p), k, U32.to_nat(z), before, key_le), after, line_room),
    (%Equal.sym(Bool, U32.is_lt(z, len), Nat.is_lt(U32.to_nat(z), U32.to_nat(len)), L.u32_is_lt_nat(z, len)) : {_ == True{} : Bool}; line_lt),
    L.u32_to_nat_inj(U32.add(z, 1), hi, Equal.trans(Nat, U32.to_nat(U32.add(z, 1)), Nat.add(U32.to_nat(z), 1n), hn, B.exact(z, 1, hi, line_room), finish))}

def advance_inside(+i: Nat, +p: U32, +hi: U32, room: N.le(Nat.add(i, U32.to_nat(p)), U32.to_nat(hi))) ->
    {U32.to_nat(Packed.advance(i, p)) == Nat.add(i, U32.to_nat(p)) : Nat}:
  Packed.advance_nat(i, p, L.pow2(32n), N.le_refl(L.pow2(32n)),
    N.lt_of_le_of_lt(Nat.add(i, U32.to_nat(p)), U32.to_nat(hi), L.pow2(32n), room, L.u32_to_nat_lt(hi)))

def key_position(+p: U32, +hi: U32, +d: Nat, +span: N.le(Nat.add(1n+d, U32.to_nat(p)), U32.to_nat(hi))) ->
    {U32.to_nat(U32.add(Packed.advance(d, p), 1)) == Nat.add(1n+d, U32.to_nat(p)) : Nat}:
  +start = U32.to_nat(p)
  +stop = U32.to_nat(hi)
  +after = Packed.advance(d, p)
  +x = Nat.add(d, start)
  +at = advance_inside(d, p, hi, N.le_trans(x, 1n+x, stop, N.le_of_lt(x, 1n+x, N.lt_succ_self(x)), span))
  +plus : N.le(Nat.add(U32.to_nat(after), 1n), stop) =
    (%Equal.sym(Nat, U32.to_nat(after), x, at) : N.le(Nat.add(_, 1n), stop);
     %Equal.sym(Nat, Nat.add(x, 1n), 1n+x, N.add_comm(x, 1n)) : N.le(_, stop); span)
  %Equal.sym(Nat, U32.to_nat(U32.add(after, 1)), Nat.add(U32.to_nat(after), 1n), B.exact(after, 1, hi, plus)) :
    {_ == Nat.add(1n+d, start) : Nat}
  %Equal.sym(Nat, U32.to_nat(after), x, at) : {Nat.add(_, 1n) == Nat.add(1n+d, start) : Nat}
  N.add_comm(x, 1n)

def packed_length(+n: Nat, +d: Nat, +v: Nat, fit: {v == Nat.add(Nat.add(n, 7n), d) : Nat}) ->
    {v == Nat.add(d, 7n+n) : Nat}:
  Equal.trans(Nat, v, Nat.add(Nat.add(n, 7n), d), Nat.add(d, 7n+n), fit,
    Equal.trans(Nat, Nat.add(Nat.add(n, 7n), d), Nat.add(d, Nat.add(n, 7n)), Nat.add(d, 7n+n),
      N.add_comm(Nat.add(n, 7n), d), Equal.cong(Nat, Nat, x => Nat.add(d, x), Nat.add(n, 7n), 7n+n, N.add_comm(n, 7n))))

def delimited_length(+n: Nat, +d: Nat, +v: Nat, fit: {v == Nat.add(d, 7n+n) : Nat}) ->
    {v == 1n+Nat.add(1n+d, 5n+n) : Nat}:
  Equal.trans(Nat, v, Nat.add(d, 7n+n), 1n+Nat.add(1n+d, 5n+n), fit,
    (%Equal.sym(Nat, Nat.add(d, 7n+n), Nat.add(Nat.add(7n, d), n), Order.rotate(d, 7n, n)) : {_ == 1n+Nat.add(1n+d, 5n+n) : Nat};
     %Equal.sym(Nat, Nat.add(d, 5n+n), Nat.add(Nat.add(5n, d), n), Order.rotate(d, 5n, n)) : {Nat.add(Nat.add(7n, d), n) == 2n+_ : Nat};
     {==}))

def body_end(+p: Nat, +k: Nat, +d: Nat, +hi: Nat, +v: Nat, +w: Nat,
    start: {k == Nat.add(1n+d, p) : Nat}, end: {hi == Nat.add(p, v) : Nat}, size: {v == 1n+Nat.add(1n+d, w) : Nat}) ->
    {hi == 1n+Nat.add(k, w) : Nat}:
  %Equal.sym(Nat, hi, Nat.add(p, v), end) : {_ == 1n+Nat.add(k, w) : Nat}
  %Equal.sym(Nat, v, 1n+Nat.add(1n+d, w), size) : {Nat.add(p, _) == 1n+Nat.add(k, w) : Nat}
  %Equal.sym(Nat, k, Nat.add(1n+d, p), start) : {Nat.add(p, 1n+Nat.add(1n+d, w)) == 1n+Nat.add(_, w) : Nat}
  %Equal.sym(Nat, Nat.add(p, 1n+Nat.add(1n+d, w)), 1n+Nat.add(p, Nat.add(1n+d, w)), N.add_succ(p, Nat.add(1n+d, w))) :
    {_ == 1n+Nat.add(Nat.add(1n+d, p), w) : Nat}
  Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, Nat.add(1n+d, w)), Nat.add(Nat.add(1n+d, p), w),
    Equal.trans(Nat, Nat.add(p, Nat.add(1n+d, w)), Nat.add(Nat.add(p, 1n+d), w), Nat.add(Nat.add(1n+d, p), w),
      Equal.sym(Nat, Nat.add(Nat.add(p, 1n+d), w), Nat.add(p, Nat.add(1n+d, w)), N.add_assoc(p, 1n+d, w)),
      Equal.cong(Nat, Nat, x => Nat.add(x, w), Nat.add(p, 1n+d), Nat.add(1n+d, p), N.add_comm(p, 1n+d))))

def add_after(+offset: Nat, +p: U32, +w: U32, +hi: U32,
    +room: N.le(Nat.add(Nat.add(offset, U32.to_nat(w)), U32.to_nat(p)), U32.to_nat(hi))) ->
    {U32.add(Packed.advance(offset, p), w) == Packed.advance(Nat.add(offset, U32.to_nat(w)), p) : U32}:
  +x = U32.to_nat(p)
  +y = U32.to_nat(w)
  +n = U32.to_nat(hi)
  +before = Packed.advance(offset, p)
  +at = advance_inside(offset, p, hi,
    N.le_trans(Nat.add(offset, x), Nat.add(Nat.add(offset, y), x), n, N.add_le_add_right(offset, Nat.add(offset, y), x, N.le_add_right(offset, y)), room))
  +fit : N.le(Nat.add(y, U32.to_nat(before)), n) =
    (%Equal.sym(Nat, U32.to_nat(before), Nat.add(offset, x), at) : N.le(Nat.add(y, _), n);
     %Equal.sym(Nat, Nat.add(y, Nat.add(offset, x)), Nat.add(Nat.add(offset, y), x), Order.rotate(y, offset, x)) : N.le(_, n); room)
  %Equal.sym(U32, Packed.advance(Nat.add(offset, y), p), Packed.advance(y, before), Packed.advance_add(offset, y, p)) : {U32.add(before, w) == _ : U32}
  Equal.sym(U32, Packed.advance(y, before), U32.add(before, w), Packed.advance_index(before, w, L.pow2(32n),
    N.lt_of_le_of_lt(Nat.add(y, U32.to_nat(before)), n, L.pow2(32n), fit, L.u32_to_nat_lt(hi)), N.le_refl(L.pow2(32n))))

def path_end(+d: Nat, +n: Nat) -> {Nat.add(Nat.add(d, 6n), n) == Nat.add(1n+d, 5n+n) : Nat}:
  %Equal.sym(Nat, Nat.add(d, 6n), 6n+d, N.add_comm(d, 6n)) : {Nat.add(_, n) == Nat.add(1n+d, 5n+n) : Nat}
  %Equal.sym(Nat, Nat.add(d, 5n+n), Nat.add(Nat.add(5n, d), n), Order.rotate(d, 5n, n)) :
    {Nat.add(6n+d, n) == 1n+_ : Nat}
  {==}

type WrittenRoom<-v: U32, -d: U32, -n: U32> is Data:
  WrittenReady{
    digit_fit: N.le(U32.to_nat(d), U32.to_nat(v)),
    key_fit: N.le(Nat.add(U32.to_nat(d), 6n), U32.to_nat(v)),
    path_at: {U32.to_nat(U32.add(d, 6)) == Nat.add(U32.to_nat(d), 6n) : Nat},
    line_at: {U32.to_nat(U32.sub(v, 1)) == Nat.add(U32.to_nat(U32.add(d, 6)), U32.to_nat(n)) : Nat},
    line_in: N.lt(U32.to_nat(U32.sub(v, 1)), U32.to_nat(v)) }

def writer_room(+v: U32, +d: U32, +n: U32, +size: {U32.to_nat(v) == 1n+Nat.add(1n+U32.to_nat(d), 5n+U32.to_nat(n)) : Nat}) -> WrittenRoom<v, d, n>:
  +x = U32.to_nat(d)
  +y = U32.to_nat(n)
  +z = U32.to_nat(v)
  +tail = U32.sub(v, 1)
  +end : {U32.to_nat(tail) == Nat.add(Nat.add(x, 6n), y) : Nat} =
    Equal.trans(Nat, U32.to_nat(tail), Nat.add(1n+x, 5n+y), Nat.add(Nat.add(x, 6n), y),
      subtract(v, 1, Nat.add(1n+x, 5n+y), size),
      Equal.sym(Nat, Nat.add(Nat.add(x, 6n), y), Nat.add(1n+x, 5n+y), path_end(x, y)))
  +line : N.lt(U32.to_nat(tail), z) =
    (%Equal.sym(Nat, U32.to_nat(tail), Nat.add(1n+x, 5n+y), subtract(v, 1, Nat.add(1n+x, 5n+y), size)) : N.lt(_, z);
     %Equal.sym(Nat, z, 1n+Nat.add(1n+x, 5n+y), size) : N.lt(Nat.add(1n+x, 5n+y), _);
     N.lt_succ_self(Nat.add(1n+x, 5n+y)))
  +key : N.le(Nat.add(x, 6n), z) = N.le_of_lt(Nat.add(x, 6n), z,
    N.lt_of_le_of_lt(Nat.add(x, 6n), U32.to_nat(tail), z,
      (%Equal.sym(Nat, U32.to_nat(tail), Nat.add(Nat.add(x, 6n), y), end) : N.le(Nat.add(x, 6n), _); N.le_add_right(Nat.add(x, 6n), y)), line))
  +head = B.exact(d, 6, v, key)
  WrittenReady{N.le_trans(x, Nat.add(x, 6n), z, N.le_add_right(x, 6n), key), key, head,
    (%Equal.sym(Nat, U32.to_nat(U32.add(d, 6)), Nat.add(x, 6n), head) : {U32.to_nat(tail) == Nat.add(_, y) : Nat}; end), line}
