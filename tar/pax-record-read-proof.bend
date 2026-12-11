import Base
import ./tar.bend as Tar
import ./pax-body-proof.bend as Body
import ./cursor-source-proof.bend as Cur
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def min_pick(t: Bool, +v: U32) -> {Bool.pick(U32, t, v, v) == v : U32}:
  match t:
    case True{}: {==}
    case False{}: {==}

def min_same(p: U32) -> {U32.min(p, p) == p : U32}:
  match p:
    case U32{+w}:
      min_pick(U32.is_lt(U32{w}, U32{w}), U32{w})

def empty_tail(+end: U32) -> {U32.sub(end, U32.min(end, end)) == 0 : U32}:
  %Equal.sym(U32, U32.min(end, end), end, min_same(end)) : {U32.sub(end, _) == 0 : U32}
  L.u32_to_nat_inj(U32.sub(end, end), 0,
    Equal.trans(Nat, U32.to_nat(U32.sub(end, end)), Nat.sub(U32.to_nat(end), U32.to_nat(end)), 0n,
      L.u32_sub_nat(end, end, N.le_refl(U32.to_nat(end))), N.sub_self(U32.to_nat(end))))

def length(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +lo: U32, +hi: U32, +v: U32, +digits: U32, +available: U32, +end: U32, -name: Bytes.Bytes,
    nz: {U32.is_ne(digits, 0) == True{} : Bool}, body: {U32.is_lt(U32.add(digits, 1), v) == True{} : Bool}, within: {U32.is_le(v, available) == True{} : Bool},
    value: {Tar.pr.len.valid(True{}, Cur.cursor(len, t, pos, lo, hi), U32.sub(U32.sub(v, digits), 2), Body.blank()) ==
      (Cur.cursor(len, t, end, lo, hi), Body.state(name)) : Bytes.Cursor & Tar.Pst}) ->
    {Tar.pr.len(available, Body.blank(), (Cur.cursor(len, t, pos, lo, hi), Tar.Dec{v, digits, 32, False{}, True{}})) ==
      (Cur.cursor(len, t, end, lo, hi), Body.state(name)) : Bytes.Cursor & Tar.Pst}:
  +w = U32.sub(U32.sub(v, digits), 2)
  -p = Cur.cursor(len, t, pos, lo, hi)
  -r = Cur.cursor(len, t, end, lo, hi)
  %Equal.sym(Bool, U32.is_ne(digits, 0), True{}, nz) :
    {Tar.pr.len.valid(Bool.and(Bool.and(_, U32.is_lt(U32.add(digits, 1), v)), U32.is_le(v, available)), p, w, Body.blank()) == (r, Body.state(name)) : Bytes.Cursor & Tar.Pst}
  %Equal.sym(Bool, U32.is_lt(U32.add(digits, 1), v), True{}, body) :
    {Tar.pr.len.valid(Bool.and(_, U32.is_le(v, available)), p, w, Body.blank()) == (r, Body.state(name)) : Bytes.Cursor & Tar.Pst}
  %Equal.sym(Bool, U32.is_le(v, available), True{}, within) : {Tar.pr.len.valid(_, p, w, Body.blank()) == (r, Body.state(name)) : Bytes.Cursor & Tar.Pst}
  value

def ended(+fuel: Nat, +len: U32, +t: Tree.Tree<U32>, +lo: U32, +hi: U32, -name: Bytes.Bytes) ->
    {Tar.pr.run(2n+fuel, (Cur.cursor(len, t, hi, lo, hi), Body.state(name))) ==
      (Cur.cursor(len, t, hi, lo, hi), Some{Tar.Pax{Some{name}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}:
  %Equal.sym(U32, U32.sub(hi, U32.min(hi, hi)), 0, empty_tail(hi)) :
    {Tar.pr.run(1n+fuel, Tar.pr.more(Tar.Pax{Some{name}, None{}}, (Cur.cursor(len, t, hi, lo, hi), _))) ==
      (Cur.cursor(len, t, hi, lo, hi), Some{Tar.Pax{Some{name}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}
  {==}

def parsed(+fuel: Nat, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +lo: U32, +hi: U32, +available: U32, -name: Bytes.Bytes,
    +remain: {U32.sub(hi, U32.min(pos, hi)) == available : U32}, fuel_is: {U32.to_nat(U32.add(U32.shrn(available, 1n), 2)) == 3n+fuel : Nat},
    nonempty: {U32.is_eq(available, 0) == False{} : Bool},
    first: {Tar.pr.len(available, Body.blank(), Tar.dec(Cur.cursor(len, t, pos, lo, hi))) == (Cur.cursor(len, t, hi, lo, hi), Body.state(name)) : Bytes.Cursor & Tar.Pst}) ->
    {Tar.pr.parse(Cur.cursor(len, t, pos, lo, hi), Body.blank()) ==
      (Cur.cursor(len, t, hi, lo, hi), Some{Tar.Pax{Some{name}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}:
  -c = Cur.cursor(len, t, pos, lo, hi)
  -r = Cur.cursor(len, t, hi, lo, hi)
  %Equal.sym(U32, U32.sub(hi, U32.min(pos, hi)), available, remain) : {Tar.pr.start(Body.blank(), (c, _)) == (r, Some{Tar.Pax{Some{name}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}
  %Equal.sym(Nat, U32.to_nat(U32.add(U32.shrn(available, 1n), 2)), 3n+fuel, fuel_is) :
    {Tar.pr.run(_, (c, Tar.PGo{Body.blank()})) == (r, Some{Tar.Pax{Some{name}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}
  %Equal.sym(U32, U32.sub(hi, U32.min(pos, hi)), available, remain) :
    {Tar.pr.run(2n+fuel, Tar.pr.more(Body.blank(), (c, _))) == (r, Some{Tar.Pax{Some{name}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}
  %Equal.sym(Bool, U32.is_eq(available, 0), False{}, nonempty) :
    {Tar.pr.run(2n+fuel, Tar.pr.more.if(_, c, available, Body.blank())) == (r, Some{Tar.Pax{Some{name}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}
  %Equal.sym(Bytes.Cursor & Tar.Pst, Tar.pr.len(available, Body.blank(), Tar.dec(c)), (r, Body.state(name)), first) :
    {Tar.pr.run(2n+fuel, _) == (r, Some{Tar.Pax{Some{name}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}
  ended(fuel, len, t, lo, hi, name)
