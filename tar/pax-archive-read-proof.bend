import Base
import ./archive-bounds-proof.bend as B
import ./archive-copy-proof.bend as A
import ./archive-grow-proof.bend as G
import ./cursor-source-proof.bend as Cur
import ./header-proof.bend as H
import ./pax-body-proof.bend as Body
import ./pax-decimal-proof.bend as Dec
import ./pax-key-proof.bend as Key
import ./pax-packet-proof.bend as Packet
import ./pax-parser-geometry-proof.bend as Fit
import ./pax-record-observed-proof.bend as Obs
import ./pax-record-write-proof.bend as Record
import ./pax-shell-observed-proof.bend as Shell
import ./pax-window-read-proof.bend as View
import ./tar.bend as Tar
import ./window-proof.bend as W
import ./window-relocate-proof.bend as Move
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def one(+t: Tree.Tree<U32>, +p: U32, s: H.ReadSpan(10 <> Nil{}, t, p)) -> {Packed.peek(t, p) == 10 : U32}:
  (byte, _) = s
  byte

def in_record(+p: Nat, +v: Nat, +hi: Nat, +x: Nat, end: {hi == Nat.add(p, v) : Nat}, room: N.le(x, v)) -> N.le(Nat.add(x, p), hi):
  %Equal.sym(Nat, hi, Nat.add(p, v), end) : N.le(Nat.add(x, p), _)
  %Equal.sym(Nat, Nat.add(p, v), Nat.add(v, p), N.add_comm(p, v)) : N.le(Nat.add(x, p), _)
  N.add_le_add_right(x, v, p, room)

def key_offset(+f: Nat) -> {Nat.add(1n+f, 5n) == Nat.add(f, 6n) : Nat}:
  %Equal.sym(Nat, Nat.add(f, 5n), 5n+f, N.add_comm(f, 5n)) : {1n+_ == Nat.add(f, 6n) : Nat}
  Equal.sym(Nat, Nat.add(f, 6n), 6n+f, N.add_comm(f, 6n))

def from_writer(+len: U32, +t: Tree.Tree<U32>, +p: U32, +v: U32, +n: U32, +s: Tree.Tree<U32>, +lim: Nat,
    +ca: {G.Canon(len, t) == True{} : Bool}, +cs: {G.Canon(n, s) == True{} : Bool},
    +ra: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +rn: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    +rv: N.lt(Nat.add(U32.to_nat(v), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +room: N.le(Nat.add(U32.to_nat(p), U32.to_nat(v)), U32.to_nat(len)),
    +length: {U32.to_nat(v) == Nat.add(Nat.add(U32.to_nat(n), 7n), U32.to_nat(Tar.digits(v))) : Nat},
    nz: {U32.is_ne(n, 0) == True{} : Bool},
    +wire: {W.window(U32.to_nat(p), U32.to_nat(v), A.content(len, t)) == A.content(v, Record.tree(n, v, Tar.digits(v), s)) : String},
    bound: Fit.WrittenRoom<v, Tar.digits(v), n>, observed: Obs.Observed(v, Tar.digits(v), n, s)) ->
    {Tar.pr.parse(Cur.cursor(len, t, p, p, U32.add(p, v)), Body.blank()) ==
      (Cur.cursor(len, t, U32.add(p, v), p, U32.add(p, v)), Some{Tar.Pax{Some{Bytes.Bytes{n, Tree.reify(U32, s)}}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}:
  Fit.WrittenReady{digit_fit, +key_fit, +pa, +la, +li} = bound
  (+cr, +cm, +write, ds, ks, line) = observed
  +d = Tar.digits(v)
  +f = U32.to_nat(d)
  +pn = U32.to_nat(p)
  +vn = U32.to_nat(v)
  +nn = U32.to_nat(n)
  +rec = Record.tree(n, v, d, s)
  +base = Record.shell(v, d)
  +i = U32.add(d, 6)
  +j = U32.to_nat(i)
  +e = U32.sub(v, 1)
  +en = U32.to_nat(e)
  +hi = U32.add(p, v)
  +hn = U32.to_nat(hi)
  +key = U32.add(Packed.advance(f, p), 1)
  +w = U32.sub(U32.sub(v, d), 2)
  +wn = U32.to_nat(w)
  +xs = Dec.digits(f, v, 32 <> Nil{})
  +end = B.exact(p, v, len, room)
  +line_fit = N.le_of_lt(en, vn, li)
  +path_fit : N.le(Nat.add(j, nn), vn) = (%la : N.le(_, vn); line_fit)
  +key_end : N.le(Nat.add(1n+f, 5n), vn) = (%Equal.sym(Nat, Nat.add(1n+f, 5n), Nat.add(f, 6n), key_offset(f)) : N.le(_, vn); key_fit)
  +digit_span : N.le(Nat.add(0n, H.span.len(xs)), vn) =
    (%Equal.sym(Nat, H.span.len(xs), Nat.add(f, 1n), Dec.digits.length(f, v, 32 <> Nil{})) : N.le(_, vn);
     N.le_trans(Nat.add(f, 1n), Nat.add(f, 6n), vn, N.add_le_add_left(1n, 6n, f, {==}), key_fit))
  +line_eq : {Nat.add(1n+f, wn) == en : Nat} =
    (%Equal.sym(Nat, wn, 5n+nn, Fit.path_body(v, nn, length)) : {Nat.add(1n+f, _) == en : Nat};
     %Equal.sym(Nat, en, Nat.add(j, nn), la) : {Nat.add(1n+f, 5n+nn) == _ : Nat};
     %Equal.sym(Nat, j, Nat.add(f, 6n), pa) : {Nat.add(1n+f, 5n+nn) == Nat.add(_, nn) : Nat};
     Equal.sym(Nat, Nat.add(Nat.add(f, 6n), nn), Nat.add(1n+f, 5n+nn), Fit.path_end(f, nn)))
  +key_e = Move.advance_next(f, p)
  +key_line = Fit.add_after(1n+f, p, w, hi, in_record(pn, vn, hn, Nat.add(1n+f, wn), end,
    (%Equal.sym(Nat, Nat.add(1n+f, wn), en, line_eq) : N.le(_, vn); line_fit)))
  +path_ptr = Fit.add_after(1n+f, p, 5, hi, in_record(pn, vn, hn, Nat.add(1n+f, 5n), end, key_end))
  +pos : {U32.to_nat(U32.add(key, 5)) == Nat.add(pn, j) : Nat} =
    (%key_e : {U32.to_nat(U32.add(_, 5)) == Nat.add(pn, j) : Nat};
     %Equal.sym(U32, U32.add(Packed.advance(1n+f, p), 5), Packed.advance(Nat.add(1n+f, 5n), p), path_ptr) : {U32.to_nat(_) == Nat.add(pn, j) : Nat};
     %Equal.sym(Nat, j, Nat.add(f, 6n), pa) : {U32.to_nat(Packed.advance(Nat.add(1n+f, 5n), p)) == Nat.add(pn, _) : Nat};
     %key_offset(f) : {U32.to_nat(Packed.advance(Nat.add(1n+f, 5n), p)) == Nat.add(pn, _) : Nat};
     Equal.trans(Nat, U32.to_nat(Packed.advance(Nat.add(1n+f, 5n), p)), Nat.add(Nat.add(1n+f, 5n), pn), Nat.add(pn, Nat.add(1n+f, 5n)),
       Fit.advance_inside(Nat.add(1n+f, 5n), p, hi, in_record(pn, vn, hn, Nat.add(1n+f, 5n), end, key_end)), N.add_comm(Nat.add(1n+f, 5n), pn)))
  Packet.record(len, t, p, v, n, s, room, length, nz,
    View.observed(xs, 0n, v, rec, len, t, p, lim, cr, ca, rv, ra, hu, room, ds, digit_span, wire),
    (%key_e : H.ReadSpan(Key.chars("path="), t, _);
     View.observed(Key.chars("path="), 1n+f, v, rec, len, t, p, lim, cr, ca, rv, ra, hu, room, ks, key_end, wire)),
    (%key_e : {Packed.peek(t, U32.add(_, w)) == 10 : U32};
     %Equal.sym(U32, U32.add(Packed.advance(1n+f, p), w), Packed.advance(Nat.add(1n+f, wn), p), key_line) : {Packed.peek(t, _) == 10 : U32};
     %Equal.sym(Nat, Nat.add(1n+f, wn), en, line_eq) : {Packed.peek(t, Packed.advance(_, p)) == 10 : U32};
     one(t, Packed.advance(en, p), View.observed(10 <> Nil{}, en, v, rec, len, t, p, lim, cr, ca, rv, ra, hu, room,
       (%Equal.sym(U32, Packed.advance(en, 0), e, Shell.index(e, v, line_fit)) : H.ReadSpan(10 <> Nil{}, rec, _); (line, Unit{})),
       (%Equal.sym(Nat, Nat.add(en, 1n), 1n+en, N.add_comm(en, 1n)) : N.le(_, vn); N.succ_le_of_lt(en, vn, li)), wire))),
    View.path_slice(n, s, v, rec, base, len, t, p, i, U32.add(key, 5), lim, pos, cs, cr, ca, cm, rn, rv, ra, hu, path_fit, room, wire, write))
