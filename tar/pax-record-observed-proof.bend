import Base
import ./archive-copy-proof.bend as A
import ./archive-grow-proof.bend as G
import ./header-proof.bend as H
import ./pax-decimal-proof.bend as Dec
import ./pax-key-proof.bend as Key
import ./pax-parser-geometry-proof.bend as Fit
import ./pax-record-layout-proof.bend as Layout
import ./pax-record-write-proof.bend as Record
import ./pax-shell-canonical-proof.bend as Canon
import ./pax-shell-observed-proof.bend as Shell
import ./pax-shell-proof.bend as Local
import ./pax-window-read-proof.bend as View
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as M
import ../bytes/copy-model.bend as Copy
import ../bytes/ops-proof.bend as Ops
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Observed(+v: U32, +d: U32, +n: U32, +s: Tree.Tree<U32>) -> Type:
  +m = Record.shell(v, d)
  +r = Record.tree(n, v, d, s)
  {G.Canon(v, r) == True{} : Bool} & {G.Canon(v, m) == True{} : Bool} &
  {M.bytes_of(r) == Copy.over(M.bytes_of(m), U32.to_nat(U32.add(d, 6)), A.content(n, s)) : String} &
  H.ReadSpan(Dec.digits(U32.to_nat(d), v, 32 <> Nil{}), r, 0) &
  H.ReadSpan(Key.chars("path="), r, Packed.advance(1n+U32.to_nat(d), 0)) &
  {Packed.peek(r, U32.sub(v, 1)) == 10 : U32}

def assembled(+v: U32, +d: U32, +n: U32, +s: Tree.Tree<U32>, +lim: Nat,
    +cs: {G.Canon(n, s) == True{} : Bool}, +cm: {G.Canon(v, Record.shell(v, d)) == True{} : Bool},
    +rn: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +rv: N.lt(Nat.add(U32.to_nat(v), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +pa: {U32.to_nat(U32.add(d, 6)) == Nat.add(U32.to_nat(d), 6n) : Nat},
    +nl: {U32.to_nat(U32.sub(v, 1)) == Nat.add(U32.to_nat(U32.add(d, 6)), U32.to_nat(n)) : Nat},
    +inside: N.lt(U32.to_nat(U32.sub(v, 1)), U32.to_nat(v)),
    shell: H.ReadSpan(Dec.digits(U32.to_nat(d), v, 32 <> Nil{}), Record.shell(v, d), 0) &
      H.ReadSpan(Key.chars("path="), Record.shell(v, d), Packed.advance(1n+U32.to_nat(d), 0)),
    wrote: Layout.Canon(v, Record.tree(n, v, d, s)) &
      {M.bytes_of(Record.tree(n, v, d, s)) == Copy.over(M.bytes_of(Record.shell(v, d)), U32.to_nat(U32.add(d, 6)), M.take_s(U32.to_nat(n), M.bytes_of(s))) : String}) ->
    Observed(v, d, n, s):
  (digits, key) = shell
  (+cr, +raw) = wrote
  +f = U32.to_nat(d)
  +i = U32.add(d, 6)
  +j = U32.to_nat(i)
  +path = A.content(n, s)
  +base = Record.shell(v, d)
  +rec = Record.tree(n, v, d, s)
  +xs = Dec.digits(f, v, 32 <> Nil{})
  +last = U32.sub(v, 1)
  +nn = U32.to_nat(n)
  +write : {M.bytes_of(rec) == Copy.over(M.bytes_of(base), j, path) : String} =
    (%Equal.sym(String, path, M.take_s(nn, M.bytes_of(s)), Ops.str_tree(n, s, G.shape(n, s, cs), lim, rn, hu)) : {M.bytes_of(rec) == Copy.over(M.bytes_of(base), j, _) : String}; raw)
  +room = N.le_of_lt(j, U32.to_nat(v), N.lt_of_le_of_lt(j, U32.to_nat(last), U32.to_nat(v),
    (%Equal.sym(Nat, U32.to_nat(last), Nat.add(j, nn), nl) : N.le(j, _); N.le_add_right(j, nn)), inside))
  +dw : N.le(Nat.add(0n, H.span.len(xs)), j) =
    (%Equal.sym(Nat, j, Nat.add(f, 6n), pa) : N.le(H.span.len(xs), _);
     %Equal.sym(Nat, H.span.len(xs), Nat.add(f, 1n), Dec.digits.length(f, v, 32 <> Nil{})) : N.le(_, Nat.add(f, 6n));
     N.add_le_add_left(1n, 6n, f, {==}))
  +kw : N.le(Nat.add(1n+f, H.span.len(Key.chars("path="))), j) =
    (%Equal.sym(Nat, j, Nat.add(f, 6n), pa) : N.le(Nat.add(1n+f, 5n), _);
     %Equal.sym(Nat, Nat.add(f, 6n), 6n+f, N.add_comm(f, 6n)) : N.le(Nat.add(1n+f, 5n), _);
     %Equal.sym(Nat, Nat.add(f, 5n), 5n+f, N.add_comm(f, 5n)) : N.le(1n+_, 6n+f); N.le_refl(6n+f))
  (cr, cm, write,
    View.prefix(xs, 0n, j, v, base, rec, path, lim, cm, cr, rv, hu, room, dw, digits, write),
    View.prefix(Key.chars("path="), 1n+f, j, v, base, rec, path, lim, cm, cr, rv, hu, room, kw, key, write),
    View.newline(i, last, v, base, rec, path, lim, cm, cr, rv, hu,
      (%Equal.sym(Nat, String.length(path), nn, G.content_len(n, s, cs, lim, rn, hu)) : {U32.to_nat(last) == Nat.add(j, _) : Nat}; nl), inside, write, Local.newline(v, d)))

def build(+v: U32, +d: U32, +n: U32, +s: Tree.Tree<U32>, +lim: Nat,
    +cs: {G.Canon(n, s) == True{} : Bool}, +rn: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +rv: N.lt(Nat.add(U32.to_nat(v), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    bound: Fit.WrittenRoom<v, d, n>) -> Observed(v, d, n, s):
  Fit.WrittenReady{+digit_fit, +key_fit, +pa, +line_at, +line_in} = bound
  +f = U32.to_nat(d)
  +j = U32.to_nat(U32.add(d, 6))
  +last = U32.sub(v, 1)
  +before : N.le(Nat.add(6n, f), U32.to_nat(last)) =
    (%Equal.sym(Nat, U32.to_nat(last), Nat.add(j, U32.to_nat(n)), line_at) : N.le(Nat.add(6n, f), _);
     %Equal.sym(Nat, j, Nat.add(f, 6n), pa) : N.le(Nat.add(6n, f), Nat.add(_, U32.to_nat(n)));
     %Equal.sym(Nat, Nat.add(6n, f), Nat.add(f, 6n), N.add_comm(6n, f)) : N.le(_, Nat.add(Nat.add(f, 6n), U32.to_nat(n)));
     N.le_add_right(Nat.add(f, 6n), U32.to_nat(n)))
  +cm = Canon.shell(v, d, lim, rv, hu, digit_fit, key_fit,
    (%Equal.sym(Bool, U32.is_lt(last, v), Nat.is_lt(U32.to_nat(last), U32.to_nat(v)), L.u32_is_lt_nat(last, v)) : {_ == True{} : Bool}; line_in))
  +fit : N.le(Nat.add(j, U32.to_nat(n)), U32.to_nat(v)) =
    (%line_at : N.le(_, U32.to_nat(v)); N.le_of_lt(U32.to_nat(last), U32.to_nat(v), line_in))
  assembled(v, d, n, s, lim, cs, cm, rn, rv, hu, pa, line_at, line_in,
    Shell.read(v, d, lim, rv, hu, before, line_in, digit_fit), Layout.record(n, s, v, d, lim, rn, rv, hu, fit, cs, cm))
