import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-path-text-proof.bend as Text
import ./pike-source-proof.bend as Origin
import ./pike-ast-compiled-proof.bend as Compile
import ./pike-compiled-entry-proof.bend as Entry
import ./pike-ast-invert-proof.bend as Invert
import ./pike-skip-proof.bend as Pike
import ./literal-derivation-proof.bend as Literal
import ./literal-candidate-proof.bend as Need
import ./dfa-plain-trace-proof.bend as Plain
import ./emit-width-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def whole(src: Origin.Source) -> String:
  Origin.Source{s, _, _} = src
  s

def valid.at(+bytes: Bool, source: Origin.Source, start: P.At, valid: Literal.Valid(bytes, whole(source)), root: P.Root(source, start)) ->
    Literal.Valid(bytes, P.text(start)):
  Origin.Source{+s, _, _} = source
  P.At{_, _, +rest} = start
  (+pre, (same, _)) = root
  Literal.valid.right(bytes, pre, rest, Literal.valid.cat(bytes, pre, rest, (%same : Literal.Valid(bytes, _); valid)))

def at(+bytes: Bool, +n: R.Node, +start: F.Point, +end: F.Point, valid: Literal.Valid(bytes, Text.rest(start)), cert: Compile.Match(n, start, end)) ->
    Need.Holds(R.need.of(n, bytes), Literal.view(bytes, Text.rest(start))):
  (+text, ((+split, _), (+fuel, trace))) = cert
  +tail = Text.rest(end)
  +rest = Text.rest(start)
  +consumed = Literal.valid.left(bytes, text, tail, Literal.valid.cat(bytes, text, tail, (%split : Literal.Valid(bytes, _); valid)))
  +m = R.need.of(n, bytes)
  +x = Literal.view(bytes, text)
  +y = Literal.view(bytes, tail)
  +eq = Literal.cat.view(bytes, rest, text, tail, split)
  %Equal.sym(String, Literal.view(bytes, rest), x ++ y, eq) : Need.Holds(m, _)
  Need.keep(m, x, y, Literal.need(fuel, n, bytes, text, Text.prev(start), tail, consumed, trace))

def Routed(+world: Origin.Source, +n: R.Node, +bytes: Bool, +init: List<&2, Maybe<&2, U32>>, answer: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Data:
  match answer:
    case None{}:
      Unit
    case Some{_}:
      +Sigma<P.At, start => +Sigma<P.Root(world, start), _ =>
        Need.Holds(R.need.of(n, bytes), Literal.view(bytes, Text.rest(F.Point{start, 0, init})))>>

def routed(answer: Maybe<&2, List<&2, Maybe<&2, U32>>>, +world: Origin.Source, +n: R.Node, +bytes: Bool, +init: List<&2, Maybe<&2, U32>>,
    valid: Literal.Valid(bytes, whole(world)), accepted: Compile.Accepted(world, n, init, answer)) -> Routed(world, n, bytes, init, answer):
  match answer:
    case None{}:
      Unit{}
    case Some{caps}:
      (+end, (+pc, (+start, (+root, proof)))) = accepted
      (start, (root, at(bytes, n, F.Point{start, 0, init}, F.Point{end, pc, caps}, valid.at(bytes, world, start, valid, root), proof)))

def canonical(+n: R.Node, +bytes: Bool, +s: String, +init: List<&2, Maybe<&2, U32>>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +any: Bool,
    +limit: Nat, cap: Invert.Capacity<limit>, fit: N.le(W.length(Plain.insts(n)), limit), valid: Literal.Valid(bytes, s)) ->
    Routed(Origin.Source{s, pos, prev}, n, bytes, init, Pike.plain.seed(s, Entry.prog(n), fuel, init, any, pos, prev)):
  routed(Pike.plain.seed(s, Entry.prog(n), fuel, init, any, pos, prev), Origin.Source{s, pos, prev}, n, bytes, init, valid,
    Compile.canonical(n, s, init, fuel, pos, prev, any, limit, cap, fit))
