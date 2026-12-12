import Base
import ./cursor-source-proof.bend as C
import ./header-proof.bend as H
import ./pax-body-proof.bend as Body
import ./pax-decimal-proof.bend as Dec
import ./pax-key-proof.bend as Key
import ./pax-record-read-proof.bend as R
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def payload(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +w: U32, -name: Bytes.Bytes,
    region: {Bytes.Cursor.fits(len, p, lo, hi, w) == True{} : Bool},
    key_fit: {Bytes.Cursor.fits(len, p, p, U32.add(p, w), 5) == True{} : Bool},
    key: H.ReadSpan(Key.chars("path="), t, p),
    nonempty: {U32.is_ne(U32.sub(U32.add(p, w), U32.add(p, 5)), 0) == True{} : Bool},
    copy: {Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.add(p, 5), U32.sub(U32.add(p, w), U32.add(p, 5))) == (Bytes.Bytes{len, Tree.reify(U32, t)}, name) : Bytes.Bytes & Bytes.Bytes},
    nl_fit: {Bytes.Cursor.fits(len, U32.add(p, w), lo, hi, 1) == True{} : Bool},
    nl_bound: {U32.is_lt(U32.add(p, w), len) == True{} : Bool}, nl: {Packed.peek(t, U32.add(p, w)) == 10 : U32}) ->
    {Tar.pr.len.valid(True{}, C.cursor(len, t, p, lo, hi), w, Body.blank()) ==
      (C.cursor(len, t, U32.add(U32.add(p, w), 1), lo, hi), Body.state(name)) : Bytes.Cursor & Tar.Pst}:
  Body.body(len, t, p, lo, hi, w, name, region, Body.key(len, t, p, p, U32.add(p, w), key_fit, key), nonempty, copy,
    Body.newline(len, t, U32.add(p, w), lo, hi, nl_fit, nl_bound, nl))

def packet(+len: U32, +t: Tree.Tree<U32>, +p: U32, +hi: U32, +v: U32, +f: Nat, +tail: Nat, -name: Bytes.Bytes,
    +available: {U32.sub(hi, U32.min(p, hi)) == v : U32},
    fuel: {U32.to_nat(U32.add(U32.shrn(v, 1n), 2)) == 3n+f : Nat},
    bytes: {U32.to_nat(v) == Nat.add(U32.to_nat(Tar.digits(v)), 1n+tail) : Nat},
    +nz: {U32.is_eq(v, 0) == False{} : Bool},
    ready: Dec.Readable(Dec.digits(U32.to_nat(Tar.digits(v)), v, 32 <> Nil{}), len, t, p, p, hi),
    visible: {U32.is_ne(Tar.digits(v), 0) == True{} : Bool},
    enough: {U32.is_lt(U32.add(Tar.digits(v), 1), v) == True{} : Bool},
    parsed: {Tar.pr.len.valid(True{}, C.cursor(len, t, U32.add(Packed.advance(U32.to_nat(Tar.digits(v)), p), 1), p, hi), U32.sub(U32.sub(v, Tar.digits(v)), 2), Body.blank()) ==
      (C.cursor(len, t, hi, p, hi), Body.state(name)) : Bytes.Cursor & Tar.Pst}) ->
    {Tar.pr.parse(C.cursor(len, t, p, p, hi), Body.blank()) == (C.cursor(len, t, hi, p, hi), Some{Tar.Pax{Some{name}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}:
  R.parsed(f, len, t, p, p, hi, v, name, available, fuel, nz,
    R.first(tail, len, t, p, p, hi, v, hi, name, (%Equal.sym(U32, U32.sub(hi, U32.min(p, hi)), v, available) : {U32.to_nat(_) == Nat.add(U32.to_nat(Tar.digits(v)), 1n+tail) : Nat}; bytes), ready, visible, enough, parsed))
