import Base
import ./roundtrip-model.bend as M
import ./cut-positions-proof.bend as Pos
import ./cut-layout-proof.bend as Lay
import ./cut-window-proof.bend as Win
import ./field-window-proof.bend as F
import ./split-pieces-proof.bend as Pieces
import ../bytes/append-proof.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Join(+wide: Bool, +xs: List<&2, String>) -> String:
  M.join(Pos.marker(wide), xs, SNil{})

def width(wide: Bool) -> {String.length(Pos.marker(wide)) == U32.to_nat(Pos.width(wide)) : Nat}:
  match wide:
    case False{}: {==}
    case True{}: {==}

def before.fits(+q: Nat, +m: Nat, +n: Nat, +limit: Nat, h: N.lt(Nat.add(Nat.add(q, m), n), limit)) -> N.lt(Nat.add(q, m), limit):
  F.left.fit(Nat.add(q, m), n, limit, h)

def Parts(+wide: Bool, +x: String, +xs: List<&2, String>, +txt: String, +prev: U32, +len: U32, +cuts: List<&2, U32>, +acc: List<&2, String>) -> Data:
  Lay.Layout(txt, Pos.width(wide), len,
    Pos.positions(Pos.width(wide), x <> xs, U32.add(prev, Pos.width(wide)), prev <> cuts), List.reverse.go(&2, String, x <> xs, acc))

def transport(+wide: Bool, +x: String, +xs: List<&2, String>, +from: String, +to: String, +prev: U32, +len: U32, +cuts: List<&2, U32>, +acc: List<&2, String>,
  e: {from == to : String}, h: Parts(wide, x, xs, from, prev, len, cuts, acc)) -> Parts(wide, x, xs, to, prev, len, cuts, acc):
  %e : Parts(wide, x, xs, _, prev, len, cuts, acc)
  h

def terminal(+wide: Bool, +x: String, +pre: String, +prev: U32, +len: U32, +cuts: List<&2, U32>, +acc: List<&2, String>, +limit: Nat,
  at: {Nat.add(U32.to_nat(prev), U32.to_nat(Pos.width(wide))) == String.length(pre) : Nat},
  final: {U32.to_nat(len) == Nat.add(String.length(pre), String.length(x)) : Nat},
  bounded: N.lt(U32.to_nat(len), limit), fits: N.le(limit, L.pow2(32n)), h: Lay.Layout(pre ++ (x ++ SNil{}), Pos.width(wide), prev, cuts, acc)) ->
  Parts(wide, x, Nil{}, pre ++ (x ++ SNil{}), prev, len, cuts, acc):
  (Win.raw(pre, x, SNil{}, prev, Pos.width(wide), len, limit, at, final, bounded, fits), h)

def swap(+a: String, +b: String, +c: String, +d: String) -> {a ++ (b ++ (c ++ d)) == (a ++ (b ++ c)) ++ d : String}:
  Equal.trans(String, a ++ (b ++ (c ++ d)), a ++ ((b ++ c) ++ d), (a ++ (b ++ c)) ++ d,
    Equal.cong(String, String, s => a ++ s, b ++ (c ++ d), (b ++ c) ++ d, Equal.sym(String, (b ++ c) ++ d, b ++ (c ++ d), P.append_assoc(b, c, d))),
    Equal.sym(String, (a ++ (b ++ c)) ++ d, a ++ ((b ++ c) ++ d), P.append_assoc(a, b ++ c, d)))

def new.pos(+a: String, +b: String, +wide: Bool, +j: U32, jn: {U32.to_nat(j) == Nat.add(String.length(a), String.length(b)) : Nat}) ->
  {Nat.add(U32.to_nat(j), U32.to_nat(Pos.width(wide))) == String.length(a ++ (b ++ Pos.marker(wide))) : Nat}:
  +p = String.length(a)
  +n = String.length(b)
  +w = String.length(Pos.marker(wide))
  %P.length_append(a, b ++ Pos.marker(wide)) : {Nat.add(U32.to_nat(j), U32.to_nat(Pos.width(wide))) == _ : Nat}
  %P.length_append(b, Pos.marker(wide)) : {Nat.add(U32.to_nat(j), U32.to_nat(Pos.width(wide))) == Nat.add(p, _) : Nat}
  %Equal.sym(Nat, U32.to_nat(j), Nat.add(p, n), jn) : {Nat.add(_, U32.to_nat(Pos.width(wide))) == Nat.add(p, Nat.add(n, w)) : Nat}
  %width(wide) : {Nat.add(Nat.add(p, n), _) == Nat.add(p, Nat.add(n, w)) : Nat}
  N.add_assoc(p, n, w)

def next.layout(+wide: Bool, +x: String, +y: String, +rest: List<&2, String>, +pre: String, +prev: U32, +len: U32, +cuts: List<&2, U32>, +acc: List<&2, String>, +limit: Nat,
  +pos: {Nat.add(U32.to_nat(prev), U32.to_nat(Pos.width(wide))) == String.length(pre) : Nat},
  bound: N.lt(String.length(pre ++ (x ++ (Pos.marker(wide) ++ Join(wide, y <> rest)))), limit), +fit: N.le(limit, L.pow2(32n)),
  h: Lay.Layout(pre ++ (x ++ (Pos.marker(wide) ++ Join(wide, y <> rest))), Pos.width(wide), prev, cuts, acc),
  go: @+j:U32 -> @at:{Nat.add(U32.to_nat(j), U32.to_nat(Pos.width(wide))) == String.length(pre ++ (x ++ Pos.marker(wide))) : Nat} ->
    @lh:Lay.Layout((pre ++ (x ++ Pos.marker(wide))) ++ Join(wide, y <> rest), Pos.width(wide), j, prev <> cuts, x <> acc) ->
    Parts(wide, y, rest, (pre ++ (x ++ Pos.marker(wide))) ++ Join(wide, y <> rest), j, len, prev <> cuts, x <> acc)) ->
  Parts(wide, x, y <> rest, pre ++ (x ++ (Pos.marker(wide) ++ Join(wide, y <> rest))), prev, len, cuts, acc):
  +m = Pos.width(wide)
  +start = U32.add(prev, m)
  +j = P.advance(String.length(x), start)
  +r = Pos.marker(wide) ++ Join(wide, y <> rest)
  +total = pre ++ (x ++ r)
  +prefix = pre ++ (x ++ Pos.marker(wide))
  +resttext = Join(wide, y <> rest)
  +size = String.length(x)
  +p = String.length(pre)
  +end : N.lt(Nat.add(p, size), limit) = F.prefix.fit(pre, x, r, limit, bound)
  +start_fit = before.fits(U32.to_nat(prev), U32.to_nat(m), size, limit, (%pos : N.lt(Nat.add(_, size), limit); end))
  +sn = L.u32_add_nat(prev, m, N.lt_of_lt_of_le(Nat.add(U32.to_nat(prev), U32.to_nat(m)), limit, L.pow2(32n), start_fit, fit))
  +ix = Equal.trans(Nat, U32.to_nat(start), Nat.add(U32.to_nat(prev), U32.to_nat(m)), p, sn, pos)
  +jn : {U32.to_nat(j) == Nat.add(p, size) : Nat} =
    (%ix : {U32.to_nat(j) == Nat.add(_, size) : Nat}; F.advance(size, start, limit, fit, (%ix : N.lt(Nat.add(_, size), limit); end)))
  +eq = swap(pre, x, Pos.marker(wide), resttext)
  +bn : N.lt(U32.to_nat(j), limit) = (%Equal.sym(Nat, U32.to_nat(j), Nat.add(p, size), jn) : N.lt(_, limit); end)
  +raw = Win.raw(pre, x, r, prev, m, j, limit, pos, jn, bn, fit)
  lifted : Lay.Layout(prefix ++ resttext, m, j, prev <> cuts, x <> acc) = (%eq : Lay.Layout(_, m, j, prev <> cuts, x <> acc); (raw, h))
  transport(wide, y, rest, prefix ++ resttext, total, j, len, prev <> cuts, x <> acc,
    Equal.sym(String, total, prefix ++ resttext, eq), go(j, new.pos(pre, x, wide, j, jn), lifted))

def terminal.length(+pre: String, +x: String, +len: U32, h: {U32.to_nat(len) == String.length(pre ++ (x ++ SNil{})) : Nat}) ->
  {U32.to_nat(len) == Nat.add(String.length(pre), String.length(x)) : Nat}:
  %P.append_nil(x) : {U32.to_nat(len) == Nat.add(String.length(pre), String.length(_)) : Nat}
  %P.length_append(pre, x ++ SNil{}) : {U32.to_nat(len) == _ : Nat}
  h

def more(+xs: List<&2, String>, +wide: Bool, +x: String, +pre: String, +prev: U32, +len: U32, +cuts: List<&2, U32>, +acc: List<&2, String>, +limit: Nat,
  +pos: {Nat.add(U32.to_nat(prev), U32.to_nat(Pos.width(wide))) == String.length(pre) : Nat},
  +length: {U32.to_nat(len) == String.length(pre ++ Join(wide, x <> xs)) : Nat},
  +bound: N.lt(U32.to_nat(len), limit), +fit: N.le(limit, L.pow2(32n)), h: Lay.Layout(pre ++ Join(wide, x <> xs), Pos.width(wide), prev, cuts, acc)) ->
  Parts(wide, x, xs, pre ++ Join(wide, x <> xs), prev, len, cuts, acc):
  match xs:
    case Nil{}:
      terminal(wide, x, pre, prev, len, cuts, acc, limit, pos, terminal.length(pre, x, len, length), bound, fit, h)
    case Con{+y, +rest}:
      +suffix = Join(wide, y <> rest)
      +mark = Pos.marker(wide)
      next.layout(wide, x, y, rest, pre, prev, len, cuts, acc, limit, pos, (%length : N.lt(_, limit); bound), fit, h,
        +j => at => layout => more(rest, wide, y, pre ++ (x ++ mark), j, len, prev <> cuts, x <> acc, limit, at,
          Equal.trans(Nat, U32.to_nat(len), String.length(pre ++ (x ++ (mark ++ suffix))), String.length((pre ++ (x ++ mark)) ++ suffix), length,
            Equal.cong(String, Nat, s => String.length(s), pre ++ (x ++ (mark ++ suffix)), (pre ++ (x ++ mark)) ++ suffix, swap(pre, x, mark, suffix))), bound, fit, layout))

def first(+wide: Bool, +x: String, +y: String, +rest: List<&2, String>, +len: U32, +limit: Nat,
  +nlen: {U32.to_nat(len) == String.length(Join(wide, x <> y <> rest)) : Nat}, +bound: N.lt(U32.to_nat(len), limit), +fit: N.le(limit, L.pow2(32n))) ->
  Lay.Layout(Join(wide, x <> y <> rest), Pos.width(wide), len, Pos.positions(Pos.width(wide), x <> y <> rest, 0, Nil{}), List.reverse(&2, String, x <> y <> rest)):
  +mark = Pos.marker(wide)
  +tail = Join(wide, y <> rest)
  +text = x ++ (mark ++ tail)
  +pre = x ++ mark
  +j = P.advance(String.length(x), 0)
  +small = F.prefix.fit(SNil{}, x, mark ++ tail, limit, (%nlen : N.lt(_, limit); bound))
  +jn = F.advance(String.length(x), 0, limit, fit, small)
  +eq = P.append_assoc(x, mark, tail)
  +full = Equal.trans(Nat, U32.to_nat(len), String.length(text), String.length(pre ++ tail), nlen,
    Equal.cong(String, Nat, s => String.length(s), text, pre ++ tail, Equal.sym(String, pre ++ tail, text, eq)))
  start : Lay.Layout(pre ++ tail, Pos.width(wide), j, Nil{}, [x]) =
    (%Equal.sym(String, pre ++ tail, text, eq) : Lay.Layout(_, Pos.width(wide), j, Nil{}, [x]); Win.raw.at(SNil{}, x, mark ++ tail, 0, j, {==}, jn))
  transport(wide, y, rest, pre ++ tail, text, j, len, Nil{}, [x], eq,
    more(rest, wide, y, pre, j, len, Nil{}, [x], limit, new.pos(SNil{}, x, wide, j, jn), full, bound, fit, start))
