import Base
import ./regex.bend as R
import ./byte-literal-proof.bend as Lit
import ./utf8-cursor-proof.bend as Read
import ./byte-literal-route-proof.bend as Route
import ./byte-anchor-retreat-proof.bend as Retreat
import ./byte-anchor-witness-proof.bend as Anc
import ./literal-need-shape-proof.bend as Shape
import ./closure-budget-proof.bend as Closure
import ../encoding/utf8-arithmetic-proof.bend as A
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B
import ./byte-boundary-partition-proof.bend as Partition
import ./utf8-aligned-proof.bend as Align
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../encoding/encoding.bend as E
import ../encoding/utf8-spec.bend as S
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def head.inside(l: Lit.Literal(), +t: T.Tree<U32>, +len: U32, +p: U32,
    nonempty: Shape.Nonempty(l), hit: {Lit.spells(l, t, len, p) == True{} : Bool}) -> N.lt(U32.to_nat(p), U32.to_nat(len)):
  match l:
    case Nil{}:
      Empty.absurd(N.lt(U32.to_nat(p), U32.to_nat(len)), nonempty)
    case Con{+set, +rest}:
      +f = U32.is_lt(p, len)
      +g = R.pts.has(set, Read.read(t, len, p))
      +h = Lit.spells(rest, t, len, (p + 1 : U32))
      A.lt.nat(p, len, B.eq_true_of_and_left(f, g, B.eq_true_of_and_left(f && g, h, hit)))

def Bounded(+len: U32, +k: U32, +big: U32) -> Data:
  +Sigma<U32, off => +Sigma<N.le(U32.to_nat(off), U32.to_nat(k)), _ =>
    +Sigma<N.lt(U32.to_nat((k - off : U32)), U32.to_nat(len)), _ => N.le(U32.to_nat(off), U32.to_nat(big))>>>

def offset(a: R.Anc) -> U32:
  R.Anc{off, _, _, _} = a
  off

def literal(a: R.Anc) -> Lit.Literal():
  R.Anc{_, _, l, _} = a
  l

def anchor(a: R.Anc, +t: T.Tree<U32>, +len: U32, +k: U32, +big: U32,
    nonempty: Shape.Nonempty(literal(a)), large: N.le(U32.to_nat(offset(a)), U32.to_nat(big)),
    +hit: {Lit.at(a, t, len, k) == True{} : Bool}) -> Bounded(len, k, big):
  R.Anc{+off, +set, +body, +end} = a
  +fits = U32.is_le(off, k)
  +spell = Lit.spells(body, t, len, (k - off : U32))
  (off, (A.le.nat(off, k, B.eq_true_of_and_left(fits, spell, hit)),
    (head.inside(body, t, len, (k - off : U32), nonempty, B.eq_true_of_and_right(fits, spell, hit)), large)))

def anchor.source(out: U32 & List<&2, U32>, +l: Lit.Literal(), x: Shape.Nonempty(l)) -> Shape.Nonempty(literal(R.anc.of(out, l))):
  (_, _) = out
  x

def All(xs: List<&2, R.Anc>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{a, t}:
      +Sigma<Shape.Nonempty(literal(a)), _ => All(t)>

def anchors(ls: Route.Lits(), shape: Shape.Literals(ls)) -> All(Route.anchors(ls)):
  match ls:
    case Nil{}:
      Unit{}
    case Con{+l, +tail}:
      (h, rest) = shape
      (anchor.source(R.lit.anchor(l, True{}, 0, 0, 10, Nil{}), l, h), anchors(tail, rest))

# Resolve an observed hit to its literal's first in-range byte and show
# that the router's maximum anchor retreat covers that literal's offset.
def branch(on: Bool, +tail: List<&2, R.Anc>, +a: R.Anc, +t: T.Tree<U32>, +len: U32, +k: U32, +acc: U32,
    nonempty: Shape.Nonempty(literal(a)), test: {Lit.at(a, t, len, k) == on : Bool},
    hit: {Lit.any(tail, t, len, k, on) == True{} : Bool},
    below: Lit.Hit(tail, t, len, k) -> Bounded(len, k, R.ancs.big(tail, U32.max(acc, offset(a))))) ->
    Bounded(len, k, R.ancs.big(tail, U32.max(acc, offset(a)))):
  match on:
    case True{}:
      +m = U32.max(acc, offset(a))
      +big = R.ancs.big(tail, m)
      anchor(a, t, len, k, big, nonempty,
        N.le_trans(U32.to_nat(offset(a)), U32.to_nat(m), U32.to_nat(big), Anc.max.right(acc, offset(a)), Anc.big.acc(tail, m)), test)
    case False{}:
      below(hit)

def bounded(xs: List<&2, R.Anc>, +t: T.Tree<U32>, +len: U32, +k: U32, +acc: U32, shape: All(xs),
    hit: Lit.Hit(xs, t, len, k)) -> Bounded(len, k, R.ancs.big(xs, acc)):
  match xs:
    case Nil{}:
      Empty.absurd(Bounded(len, k, acc), Closure.impossible(Equal.sym(Bool, False{}, True{}, hit)))
    case Con{R.Anc{+off, +set, +body, +end}, +tail}:
      (nonempty, rest) = shape
      +a = {R.Anc{off, set, body, end} : R.Anc}
      branch(Lit.at(a, t, len, k), tail, a, t, len, k, acc, nonempty, {==}, hit,
        yes => bounded(tail, t, len, k, U32.max(acc, off), rest, yes))

def sum.bound(+k: U32, +off: U32, +big: U32, +far: U32,
    +fits: N.le(U32.to_nat(off), U32.to_nat(k)), large: N.le(U32.to_nat(off), U32.to_nat(big))) ->
    N.le(U32.to_nat(k), Nat.add(Nat.add(U32.to_nat(big), U32.to_nat(far)), U32.to_nat((k - off : U32)))):
  +x = U32.to_nat(k)
  +o = U32.to_nat(off)
  +y = U32.to_nat(big)
  +z = U32.to_nat(far)
  +base = Nat.sub(x, o)
  +d = Nat.add(y, z)
  %Equal.sym(Nat, U32.to_nat((k - off : U32)), base, L.u32_sub_nat(k, off, fits)) : N.le(x, Nat.add(d, _))
  %Equal.sym(Nat, x, Nat.add(base, o), Equal.sym(Nat, Nat.add(base, o), x, N.sub_add_cancel(x, o, fits))) : N.le(_, Nat.add(d, base))
  %Equal.sym(Nat, Nat.add(base, o), Nat.add(o, base), N.add_comm(base, o)) : N.le(_, Nat.add(d, base))
  N.add_le_add(o, base, d, base, N.le_trans(o, y, d, large, N.le_add_right(y, z)), N.le_refl(base))

def retreated(+len: U32, +k: U32, +big: U32, far: Maybe<&2, U32>, hit: Bounded(len, k, big)) ->
    N.lt(U32.to_nat(Route.restart(R.mx.add(Some{big}, far), k)), U32.to_nat(len)):
  match far:
    case None{}:
      (+off, (_, (inside, _))) = hit
      +n = U32.to_nat((k - off : U32))
      N.lt_of_le_of_lt(0n, n, U32.to_nat(len), N.zero_le(n), inside)
    case Some{+f}:
      (+off, (fits, (inside, large))) = hit
      +b = U32.to_nat((k - off : U32))
      +r = Route.restart(R.mx.add(Some{big}, Some{f}), k)
      +le = Retreat.tested(Retreat.add.test(big, f), big, f, k, (k - off : U32), {==}, sum.bound(k, off, big, f, fits, large))
      N.lt_of_le_of_lt(U32.to_nat(r), b, U32.to_nat(len), le, inside)

type RouteShape<-whole: String, -out: Route.PackedResult()> is Data:
  NoHit{eq: {out == (E.utf8.encode(whole), None{}) : Route.PackedResult()}}
  From{pre: String, tail: String, split: {whole == pre ++ tail : String},
    eq: {out == (E.utf8.encode(whole), Some{Align.byte.pos(pre)}) : Route.PackedResult()}}

def from.route(+whole: String, +need: R.Need, +witness: U32, got: Route.Routed<whole, need, witness>) ->
    RouteShape<whole, Route.Route(need, E.utf8.encode(whole))>:
  Route.Routed{pre, tail, split, _, eq} = got
  From{pre, tail, split, eq}

def rounded(+whole: String, +need: R.Need, +cut: U32, +limit: Nat, +fit: N.le(limit, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit), valid: S.scalars(whole),
    inside: N.lt(U32.to_nat(cut), String.length(S.encode(whole))),
    bridge: {Route.Route(need, E.utf8.encode(whole)) ==
      R.need.fromb.k(Some{cut}, T.reify(U32, Packed.from_string(S.encode(whole))), Local.count(S.encode(whole), 0)) : Route.PackedResult()}) ->
    RouteShape<whole, Route.Route(need, E.utf8.encode(whole))>:
  from.route(whole, need, cut, Route.use.round(whole, need, cut, cut, bridge, N.le_refl(U32.to_nat(cut)),
    Partition.rounded(whole, cut, limit, fit, bound, inside, valid)))

def no.hit(+t: T.Tree<U32>, +len: U32, +d: Maybe<&2, U32>, -raw: Lit.Find(), eq: {raw == (T.reify(U32, t), None{}) : Lit.Find()}) ->
    {R.need.fromb(raw, d, len) == (Bytes.Bytes{len, T.reify(U32, t)}, None{}) : Route.PackedResult()}:
  Equal.cong(Lit.Find(), Route.PackedResult(), v => R.need.fromb(v, d, len), raw, (T.reify(U32, t), None{}), eq)

def absent(+whole: String, +ls: Route.Lits(), +far: Maybe<&2, U32>,
    +same: {E.utf8.encode(whole) == Bytes.Bytes{Local.count(S.encode(whole), 0), T.reify(U32, Packed.from_string(S.encode(whole)))} : Bytes.Bytes},
    eq: {R.bfind.start(T.reify(U32, Packed.from_string(S.encode(whole))), Local.count(S.encode(whole), 0), Route.anchors(ls)) ==
      (T.reify(U32, Packed.from_string(S.encode(whole))), None{}) : Lit.Find()}) ->
    RouteShape<whole, Route.Route(R.Need{ls, far}, E.utf8.encode(whole))>:
  +t = Packed.from_string(S.encode(whole))
  +len = Local.count(S.encode(whole), 0)
  +need : R.Need = R.Need{ls, far}
  -a = T.reify(U32, t)
  -buf : Bytes.Bytes = Bytes.Bytes{len, a}
  -enc = E.utf8.encode(whole)
  -got = R.bfind.start(a, len, Route.anchors(ls))
  NoHit{Equal.trans(Route.PackedResult(), Route.Route(need, enc), Route.Route(need, buf), (enc, None{}),
    Route.packed.route(need, enc, len, a, same),
    Equal.trans(Route.PackedResult(), Route.Route(need, buf), (buf, None{}), (enc, None{}),
      no.hit(t, len, Route.retreat(ls, far), got, eq),
      Equal.cong(Bytes.Bytes, Route.PackedResult(), b => (b, None{}), buf, enc, Equal.sym(Bytes.Bytes, enc, buf, same))))}

def found(+whole: String, +ls: Route.Lits(), +far: Maybe<&2, U32>, +limit: Nat, +j: U32,
    +fit: N.le(limit, L.pow2(32n)), +bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    valid: S.scalars(whole), shape: Shape.Literals(ls), hit: Lit.Hit(Route.anchors(ls), Packed.from_string(S.encode(whole)), Local.count(S.encode(whole), 0), j),
    eq: {R.bfind.start(T.reify(U32, Packed.from_string(S.encode(whole))), Local.count(S.encode(whole), 0), Route.anchors(ls)) ==
      (T.reify(U32, Packed.from_string(S.encode(whole))), Some{j}) : Lit.Find()}) ->
    RouteShape<whole, Route.Route(R.Need{ls, far}, E.utf8.encode(whole))>:
  +t = Packed.from_string(S.encode(whole))
  +len = Local.count(S.encode(whole), 0)
  +need : R.Need = R.Need{ls, far}
  -a = T.reify(U32, t)
  -buf : Bytes.Bytes = Bytes.Bytes{len, a}
  -enc = E.utf8.encode(whole)
  +d = Route.retreat(ls, far)
  +scan = Route.anchors(ls)
  +big = R.ancs.big(scan, 0)
  +cut = Route.restart(d, j)
  +inside = retreated(len, j, big, far, bounded(scan, t, len, j, 0, anchors(ls, shape), hit))
  +size = Packed.canonical_length(S.encode(whole), limit, bound, fit)
  rounded(whole, need, cut, limit, fit, bound, valid,
    (%size : N.lt(U32.to_nat(cut), _); inside),
    Equal.trans(Route.PackedResult(), Route.Route(need, enc), Route.Route(need, buf), R.need.fromb.k(Some{cut}, a, len),
      Route.packed.route(need, enc, len, a, Align.packed.source(whole, limit, fit, bound)),
      Route.literal.frame(t, len, d, j, R.bfind.start(a, len, scan), eq)))

type Capacity<-limit: Nat> is Data:
  Capacity{fit: N.le(limit, L.pow2(32n))}

def fits(+limit: Nat, room: Capacity<limit>) -> N.le(limit, L.pow2(32n)):
  Capacity{fit} = room
  fit

def selected(k: Maybe<&2, U32>, +whole: String, +ls: Route.Lits(), +far: Maybe<&2, U32>, +limit: Nat,
    room: Capacity<limit>, bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    valid: S.scalars(whole), shape: Shape.Literals(ls), hit: Lit.Outcome(k, Route.anchors(ls), Packed.from_string(S.encode(whole)), Local.count(S.encode(whole), 0)),
    eq: {R.bfind.start(T.reify(U32, Packed.from_string(S.encode(whole))), Local.count(S.encode(whole), 0), Route.anchors(ls)) ==
      (T.reify(U32, Packed.from_string(S.encode(whole))), k) : Lit.Find()}) ->
    RouteShape<whole, Route.Route(R.Need{ls, far}, E.utf8.encode(whole))>:
  match k:
    case None{}:
      absent(whole, ls, far, Align.packed.source(whole, limit, fits(limit, room), bound), eq)
    case Some{+j}:
      found(whole, ls, far, limit, j, fits(limit, room), bound, valid, shape, hit, eq)

def observe(+whole: String, +ls: Route.Lits(), +far: Maybe<&2, U32>, +limit: Nat,
    room: Capacity<limit>, bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    valid: S.scalars(whole), shape: Shape.Literals(ls), cert: Lit.Scan(Route.anchors(ls), Packed.from_string(S.encode(whole)), Local.count(S.encode(whole), 0),
      R.bfind.start(T.reify(U32, Packed.from_string(S.encode(whole))), Local.count(S.encode(whole), 0), Route.anchors(ls)))) ->
    RouteShape<whole, Route.Route(R.Need{ls, far}, E.utf8.encode(whole))>:
  (k, (eq, hit)) = cert
  selected(k, whole, ls, far, limit, room, bound, valid, shape, hit, eq)

def need(m: Maybe<&2, R.Need>, +whole: String, +limit: Nat,
    room: Capacity<limit>, bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    valid: S.scalars(whole), shape: Shape.Good(m)) -> RouteShape<whole, R.need.atb(m, E.utf8.encode(whole))>:
  match m:
    case None{}:
      From{SNil{}, whole, {==}, {==}}
    case Some{R.Need{+ls, +far}}:
      observe(whole, ls, far, limit, room, bound, valid, shape,
        Lit.scan(Packed.from_string(S.encode(whole)), Local.count(S.encode(whole), 0), Route.anchors(ls)))
