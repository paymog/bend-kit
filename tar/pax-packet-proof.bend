import Base
import ./archive-bounds-proof.bend as Bounds
import ./cursor-source-proof.bend as Cur
import ./header-proof.bend as H
import ./pax-body-proof.bend as Body
import ./pax-decimal-proof.bend as Dec
import ./pax-cursor-geometry-proof.bend as Pos
import ./pax-record-bounds-proof.bend as Size
import ./pax-key-proof.bend as Key
import ./pax-native-read-proof.bend as Native
import ./pax-parser-geometry-proof.bend as G
import ./tar.bend as Tar
import ../bytes/decimal-proof.bend as D
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def body(+len: U32, +t: Tree.Tree<U32>, +p: U32, +key: U32, +hi: U32, +w: U32, +nl: U32, +name: Tree.Tree<U32>,
    geometry: G.BodyRoom<len, p, key, hi, w, nl>, nonzero: {U32.is_ne(nl, 0) == True{} : Bool},
    label: H.ReadSpan(Key.chars("path="), t, key), line: {Packed.peek(t, U32.add(key, w)) == 10 : U32},
    cut: {Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.add(key, 5), nl) ==
      (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{nl, Tree.reify(U32, name)}) : Bytes.Bytes & Bytes.Bytes}) ->
    {Tar.pr.len.valid(True{}, Cur.cursor(len, t, key, p, hi), w, Body.blank()) ==
      (Cur.cursor(len, t, hi, p, hi), Body.state(Bytes.Bytes{nl, Tree.reify(U32, name)})) : Bytes.Cursor & Tar.Pst}:
  G.BodyReady{region, key_fit, +path_count, line_fit, line_bound, end_at} = geometry
  +count = U32.sub(U32.add(key, w), U32.add(key, 5))
  -nm : Bytes.Bytes = Bytes.Bytes{nl, Tree.reify(U32, name)}
  -buf : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
  %end_at : {Tar.pr.len.valid(True{}, Cur.cursor(len, t, key, p, hi), w, Body.blank()) ==
    (Cur.cursor(len, t, _, p, hi), Body.state(nm)) : Bytes.Cursor & Tar.Pst}
  Native.payload(len, t, key, p, hi, w, nm, region, key_fit, label,
    (%Equal.sym(U32, count, nl, path_count) : {U32.is_ne(_, 0) == True{} : Bool}; nonzero),
    (%Equal.sym(U32, count, nl, path_count) : {Bytes.slice(buf, U32.add(key, 5), _) == (buf, nm) : Bytes.Bytes & Bytes.Bytes}; cut),
    line_fit, line_bound, line)

def with_fuel(+len: U32, +t: Tree.Tree<U32>, +p: U32, +hi: U32, +v: U32, +tail: Nat, -name: Bytes.Bytes,
    available: {U32.sub(hi, U32.min(p, hi)) == v : U32},
    fuel: (&f: Nat -> {U32.to_nat(U32.add(U32.shrn(v, 1n), 2)) == 3n+f : Nat}),
    size: {U32.to_nat(v) == Nat.add(U32.to_nat(Tar.digits(v)), 1n+tail) : Nat},
    nz: {U32.is_eq(v, 0) == False{} : Bool}, visible: {U32.is_ne(Tar.digits(v), 0) == True{} : Bool},
    enough: {U32.is_lt(U32.add(Tar.digits(v), 1), v) == True{} : Bool},
    dec: Dec.Readable(Dec.digits(U32.to_nat(Tar.digits(v)), v, 32 <> Nil{}), len, t, p, p, hi),
    fields: {Tar.pr.len.valid(True{}, Cur.cursor(len, t, U32.add(Packed.advance(U32.to_nat(Tar.digits(v)), p), 1), p, hi), U32.sub(U32.sub(v, Tar.digits(v)), 2), Body.blank()) ==
      (Cur.cursor(len, t, hi, p, hi), Body.state(name)) : Bytes.Cursor & Tar.Pst}) ->
    {Tar.pr.parse(Cur.cursor(len, t, p, p, hi), Body.blank()) == (Cur.cursor(len, t, hi, p, hi), Some{Tar.Pax{Some{name}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}:
  (+f, exact) = fuel
  Native.packet(len, t, p, hi, v, f, tail, name, available, exact, size, nz, dec, visible, enough, fields)

def nz_at(equal: Bool, +n: Nat, above: N.le(1n, n), test: {Nat.is_eq(n, 0n) == equal : Bool}) -> {equal == False{} : Bool}:
  match equal:
    case False{}: {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, D.false_true(
        (%N.eq_of_is_eq(n, 0n, test) : N.le(1n, _); above)))

def nonzero(+n: U32, above: N.le(1n, U32.to_nat(n))) -> {U32.is_eq(n, 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(n, 0), Nat.is_eq(U32.to_nat(n), 0n), L.u32_is_eq_nat(n, 0)) : {_ == False{} : Bool}
  nz_at(Nat.is_eq(U32.to_nat(n), 0n), U32.to_nat(n), above, {==})

def record(+len: U32, +t: Tree.Tree<U32>, +p: U32, +v: U32, +nl: U32, +name: Tree.Tree<U32>,
    +room: N.le(Nat.add(U32.to_nat(p), U32.to_nat(v)), U32.to_nat(len)),
    +length: {U32.to_nat(v) == Nat.add(Nat.add(U32.to_nat(nl), 7n), U32.to_nat(Tar.digits(v))) : Nat},
    nz: {U32.is_ne(nl, 0) == True{} : Bool},
    dec: H.ReadSpan(Dec.digits(U32.to_nat(Tar.digits(v)), v, 32 <> Nil{}), t, p),
    key: H.ReadSpan(Key.chars("path="), t, U32.add(Packed.advance(U32.to_nat(Tar.digits(v)), p), 1)),
    line: {Packed.peek(t, U32.add(U32.add(Packed.advance(U32.to_nat(Tar.digits(v)), p), 1), U32.sub(U32.sub(v, Tar.digits(v)), 2))) == 10 : U32},
    cut: {Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.add(U32.add(Packed.advance(U32.to_nat(Tar.digits(v)), p), 1), 5), nl) ==
      (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{nl, Tree.reify(U32, name)}) : Bytes.Bytes & Bytes.Bytes}) ->
    {Tar.pr.parse(Cur.cursor(len, t, p, p, U32.add(p, v)), Body.blank()) ==
      (Cur.cursor(len, t, U32.add(p, v), p, U32.add(p, v)), Some{Tar.Pax{Some{Bytes.Bytes{nl, Tree.reify(U32, name)}}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}:
  +d = Tar.digits(v)
  +dn = U32.to_nat(d)
  +pn = U32.to_nat(p)
  +vn = U32.to_nat(v)
  +n = U32.to_nat(nl)
  +hi = U32.add(p, v)
  +hn = U32.to_nat(hi)
  +q = U32.add(Packed.advance(dn, p), 1)
  +qn = U32.to_nat(q)
  +w = U32.sub(U32.sub(v, d), 2)
  +wn = U32.to_nat(w)
  +str = Dec.digits(dn, v, 32 <> Nil{})
  -nm : Bytes.Bytes = Bytes.Bytes{nl, Tree.reify(U32, name)}
  +ending = Bounds.exact(p, v, len, room)
  +hi_fit = Bounds.after(p, v, len, room)
  +packed = G.packed_length(n, dn, vn, length)
  +sized = G.delimited_length(n, dn, vn, packed)
  +body_width = G.path_body(v, n, length)
  +large : N.le(4n, vn) = (%Equal.sym(Nat, vn, Nat.add(dn, 7n+n), packed) : N.le(4n, _);
    N.le_trans(4n, 7n+n, Nat.add(dn, 7n+n), N.le_trans(4n, 7n, 7n+n, {==}, N.le_add_right(7n, n)), N.le_add_left(7n+n, dn)))
  +lt : N.lt(1n+dn, vn) =
    (%Equal.sym(Nat, vn, 1n+Nat.add(1n+dn, 5n+n), sized) : N.lt(1n+dn, _);
     N.lt_of_le_of_lt(1n+dn, Nat.add(1n+dn, 5n+n), 1n+Nat.add(1n+dn, 5n+n), N.le_add_right(1n+dn, 5n+n), N.lt_succ_self(Nat.add(1n+dn, 5n+n))))
  +step : N.le(Nat.add(dn, 1n), vn) =
    (%Equal.sym(Nat, Nat.add(dn, 1n), 1n+dn, N.add_comm(dn, 1n)) : N.le(_, vn); N.le_of_lt(1n+dn, vn, lt))
  +d1 = Bounds.exact(d, 1, v, step)
  +enough : {U32.is_lt(U32.add(d, 1), v) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_lt(U32.add(d, 1), v), Nat.is_lt(U32.to_nat(U32.add(d, 1)), vn), L.u32_is_lt_nat(U32.add(d, 1), v)) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.add(d, 1)), Nat.add(dn, 1n), d1) : N.lt(_, vn);
     %Equal.sym(Nat, Nat.add(dn, 1n), 1n+dn, N.add_comm(dn, 1n)) : N.lt(_, vn);
     lt)
  +dec_room : N.le(Nat.add(1n+dn, pn), hn) =
    (%Equal.sym(Nat, hn, Nat.add(pn, vn), ending) : N.le(Nat.add(1n+dn, pn), _);
     %Equal.sym(Nat, Nat.add(pn, vn), Nat.add(vn, pn), N.add_comm(pn, vn)) : N.le(Nat.add(1n+dn, pn), _);
     N.add_le_add_right(1n+dn, vn, pn, N.le_of_lt(1n+dn, vn, lt)))
  +read_room : N.le(Nat.add(H.span.len(str), pn), hn) =
    (%Equal.sym(Nat, H.span.len(str), Nat.add(dn, 1n), Dec.digits.length(dn, v, 32 <> Nil{})) : N.le(Nat.add(_, pn), hn);
     %Equal.sym(Nat, Nat.add(dn, 1n), 1n+dn, N.add_comm(dn, 1n)) : N.le(Nat.add(_, pn), hn); dec_room)
  +key_at = G.key_position(p, hi, dn, dec_room)
  +left : N.le(pn, qn) = (%Equal.sym(Nat, qn, Nat.add(1n+dn, pn), key_at) : N.le(pn, _); N.le_add_left(pn, 1n+dn))
  +body_end = G.body_end(pn, qn, dn, hn, vn, wn, key_at, ending,
    (%Equal.sym(Nat, wn, 5n+n, body_width) : {vn == 1n+Nat.add(1n+dn, _) : Nat}; sized))
  +before_end : N.lt(pn, hn) =
    (%Equal.sym(Nat, hn, Nat.add(pn, vn), ending) : N.lt(pn, _);
     %N.add_zero(pn) : N.lt(_, Nat.add(pn, vn));
     N.add_lt_add_left(0n, vn, pn, N.lt_of_lt_of_le(0n, 4n, vn, {==}, large)))
  with_fuel(len, t, p, hi, v, 6n+n, nm, Pos.remaining(p, hi, v, ending, before_end), G.fuel(v, large), packed,
    nonzero(v, N.le_trans(1n, 4n, vn, {==}, large)),
    (%Equal.sym(Bool, U32.is_eq(d, 0), False{}, nonzero(d, Size.digits_positive(v))) : {Bool.not(_) == True{} : Bool}; {==}), enough,
    Dec.readable.span(str, len, t, p, p, hi, N.le_refl(pn), Dec.le.word(hi, len, hi_fit), read_room, dec),
    body(len, t, p, q, hi, w, nl, name, G.body_room(len, p, q, hi, w, nl, left, hi_fit, body_end, body_width), nz, key, line, cut))
