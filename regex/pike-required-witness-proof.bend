import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-path-text-proof.bend as Text
import ./pike-ast-compiled-proof.bend as Compile
import ./pike-ast-invert-proof.bend as Invert
import ./pike-compiled-entry-proof.bend as Entry
import ./pike-skip-proof.bend as Pike
import ./dfa-plain-trace-proof.bend as Plain
import ./ast-required-proof.bend as Required
import ./ast-required-end-proof.bend as End
import ./emit-width-proof.bend as W
import ./pike-source-proof.bend as Origin
import bend-mathlib@0.8.0.0/nat.bend as N

def RequiredAt(+n: R.Node, +start: F.Point, +end: F.Point, byte: Maybe<&2, U32>) -> Data:
  match byte:
    case None{}:
      Unit
    case Some{+c}:
      +Sigma<String, consumed => +Sigma<Required.Occurs(Some{c}, consumed), _ =>
        +Sigma<Text.HasText(consumed, start, end), _ => +Sigma<Nat, f => End.Witness(n, f, Text.rest(start), Text.prev(start), c)>>>>

def build(byte: Maybe<&2, U32>, +n: R.Node, +start: F.Point, +end: F.Point,
    +eq: {R.required(n) == byte : Maybe<&2, U32>}, proof: Compile.Match(n, start, end)) -> RequiredAt(n, start, end, byte):
  match byte:
    case None{}:
      Unit{}
    case Some{+c}:
      (+s, ((+at, +prev), (+f, +derivation))) = proof
      +found : Required.Occurs(Some{c}, s) = (
        %eq : Required.Occurs(_, s)
        Required.witness(f, n, s, Text.prev(start), Text.rest(end), derivation))
      (s, (found, ((at, prev), (f, (
        %Equal.sym(String, Text.rest(start), s ++ Text.rest(end), at) : End.Witness(n, f, _, Text.prev(start), c)
        End.witness(n, f, s, Text.prev(start), Text.rest(end), c, eq, derivation))))))

def Routed(+world: Origin.Source, +n: R.Node, +init: List<&2, Maybe<&2, U32>>, answer: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Data:
  match answer:
    case None{}:
      Unit
    case Some{+caps}:
      +Sigma<P.At, end => +Sigma<U32, pc => +Sigma<P.At, start => +Sigma<P.Root(world, start), _ =>
        RequiredAt(n, F.Point{start, 0, init}, F.Point{end, pc, caps}, R.required(n))>>>>

def routed(answer: Maybe<&2, List<&2, Maybe<&2, U32>>>, +world: Origin.Source, +n: R.Node, +init: List<&2, Maybe<&2, U32>>,
    accepted: Compile.Accepted(world, n, init, answer)) -> Routed(world, n, init, answer):
  match answer:
    case None{}:
      Unit{}
    case Some{caps}:
      (+end, (+pc, (+start, (root, proof)))) = accepted
      (end, (pc, (start, (root, build(R.required(n), n, F.Point{start, 0, init}, F.Point{end, pc, caps}, {==}, proof)))))

def canonical(+n: R.Node, +s: String, +init: List<&2, Maybe<&2, U32>>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +any: Bool,
    +limit: Nat, cap: Invert.Capacity<limit>, fit: N.le(W.length(Plain.insts(n)), limit)) ->
    Routed(Origin.Source{s, pos, prev}, n, init, Pike.plain.seed(s, Entry.prog(n), fuel, init, any, pos, prev)):
  routed(Pike.plain.seed(s, Entry.prog(n), fuel, init, any, pos, prev), Origin.Source{s, pos, prev}, n, init,
    Compile.canonical(n, s, init, fuel, pos, prev, any, limit, cap, fit))
