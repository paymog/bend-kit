import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-scan-proof.bend as Scan
import ./pike-path-run-proof.bend as Run
import ./pike-skip-proof.bend as Plain
import ./pike-source-proof.bend as Origin

type Point is Data:
  Point{at: P.At, pc: U32, caps: List<&2, Maybe<&2, U32>>}

type Branch is Data:
  Primary{}
  Secondary{}

def branch(i: R.Inst, which: Branch) -> Maybe<&2, U32>:
  match i:
    case R.ISplit{x, y}:
      match which:
        case Primary{}:
          Some{x}
        case Secondary{}:
          Some{y}
    case R.IJmp{x}:
      Some{x}
    case _:
      None{}

type Move is Data:
  Branch{op: R.Inst, order: Branch, dest: U32}
  Save{k: U32}
  Assert{k: U32}
  Char{c: U32, neg: Bool, items: List<&2, R.Item>}

def tail(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{_, rest}:
      rest

def next(m: Move, pt: Point) -> Point:
  match m pt:
    case Branch{_, _, dest} Point{at, _, caps}:
      Point{at, dest, caps}
    case Save{k} Point{P.At{+pos, prev, rest}, pc, caps}:
      Point{P.At{pos, prev, rest}, (pc + 1 : U32), List.set(&2, Maybe<&2, U32>, caps, U32.to_nat(k), Some{pos})}
    case Assert{_} Point{at, pc, caps}:
      Point{at, (pc + 1 : U32), caps}
    case Char{c, _, _} Point{P.At{pos, _, rest}, pc, caps}:
      Point{P.At{(pos + 1 : U32), Some{Chr{c}}, tail(rest)}, (pc + 1 : U32), caps}

def Step(m: Move, +prog: R.Trie<R.Inst>, pt: Point) -> Data:
  match m pt:
    case Branch{+op, order, dest} Point{_, pc, _}:
      +Sigma<{R.trie.at(R.Inst, prog, pc) == Some{op} : Maybe<&2, R.Inst>}, _ => {branch(op, order) == Some{dest} : Maybe<&2, U32>}>
    case Save{k} Point{_, pc, _}:
      {R.trie.at(R.Inst, prog, pc) == Some{R.ISave{k}} : Maybe<&2, R.Inst>}
    case Assert{+k} Point{P.At{_, prev, rest}, pc, _}:
      +Sigma<{R.trie.at(R.Inst, prog, pc) == Some{R.IAssert{k}} : Maybe<&2, R.Inst>}, _ =>
        {R.assert.ok(k, prev, String.get(rest, 0n)) == True{} : Bool}>
    case Char{+c, +neg, +items} Point{P.At{_, _, rest}, pc, _}:
      +Sigma<{R.trie.at(R.Inst, prog, pc) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>}, _ =>
        +Sigma<{String.get(rest, 0n) == Some{Chr{c}} : Maybe<&2, Char>}, _ => {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}>>

def Trace(ms: List<&2, Move>, +prog: R.Trie<R.Inst>, +src: Point, +dest: Point) -> Data:
  match ms:
    case Nil{}:
      {src == dest : Point}
    case Con{+m, t}:
      +Sigma<Step(m, prog, src), _ => Trace(t, prog, next(m, src), dest)>

def Walk(+world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +dest: Point) -> Data:
  +Sigma<P.At, start => +Sigma<P.Root(world, start), _ =>
    +Sigma<List<&2, Move>, moves => Trace(moves, prog, Point{start, 0, init}, dest)>>>

def extend(log: P.Log, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: P.At, +pc: U32,
    +caps: List<&2, Maybe<&2, U32>>, +dest: Point, +moves: List<&2, Move>,
    valid: P.Path(log, world, prog, init, at, pc, caps), suffix: Trace(moves, prog, Point{at, pc, caps}, dest)) -> Walk(world, prog, init, dest):
  match log:
    case P.Seed{}:
      (entry, (blank, root)) = valid
      (at, (root, (moves, (
        %entry : Trace(moves, prog, Point{at, _, init}, dest)
        %blank : Trace(moves, prog, Point{at, pc, _}, dest)
        suffix))))
    case P.Jump{+p, prior}:
      (op, proof) = valid
      extend(prior, world, prog, init, at, p, caps, dest, Branch{R.IJmp{pc}, Primary{}, pc} <> moves, proof, ((op, {==}), suffix))
    case P.First{+p, +q, prior}:
      (op, proof) = valid
      extend(prior, world, prog, init, at, p, caps, dest, Branch{R.ISplit{pc, q}, Primary{}, pc} <> moves, proof, ((op, {==}), suffix))
    case P.Second{+p, +q, prior}:
      (op, proof) = valid
      extend(prior, world, prog, init, at, p, caps, dest, Branch{R.ISplit{q, pc}, Secondary{}, pc} <> moves, proof, ((op, {==}), suffix))
    case P.Save{+p, +k, +old, prior}:
      P.At{+pos, +prev, +s} = at
      (op, (advance, (saved, proof))) = valid
      +cursor = {P.At{pos, prev, s} : P.At}
      +cs = List.set(&2, Maybe<&2, U32>, old, U32.to_nat(k), Some{pos})
      extend(prior, world, prog, init, cursor, p, old, dest, Save{k} <> moves, proof, (op, (
        %advance : Trace(moves, prog, Point{cursor, _, cs}, dest)
        %saved : Trace(moves, prog, Point{cursor, pc, _}, dest)
        suffix)))
    case P.Test{+p, +k, prior}:
      P.At{+pos, +prev, +s} = at
      (op, (advance, (holds, proof))) = valid
      +cursor = {P.At{pos, prev, s} : P.At}
      extend(prior, world, prog, init, cursor, p, caps, dest, Assert{k} <> moves, proof, ((op, holds), (
        %advance : Trace(moves, prog, Point{cursor, _, caps}, dest)
        suffix)))
    case P.Take{+p, +c, +old, prev, +neg, +items, prior}:
      P.At{+pos, +recent, +s} = at
      (op, (advance, (tick, (side, (holds, proof))))) = valid
      +cursor = {P.At{old, prev, SCon{Chr{c}, s}} : P.At}
      extend(prior, world, prog, init, cursor, p, caps, dest, Char{c, neg, items} <> moves, proof, ((op, ({==}, holds)), (
        %advance : Trace(moves, prog, Point{P.At{(old + 1 : U32), Some{Chr{c}}, s}, _, caps}, dest)
        %tick : Trace(moves, prog, Point{P.At{_, Some{Chr{c}}, s}, pc, caps}, dest)
        %side : Trace(moves, prog, Point{P.At{pos, _, s}, pc, caps}, dest)
        suffix)))

def forward(+world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: P.At, +pc: U32, +caps: List<&2, Maybe<&2, U32>>,
    reached: P.Reached(world, prog, init, at, R.Th{pc, caps})) -> Walk(world, prog, init, Point{at, pc, caps}):
  (log, proof) = reached
  extend(log, world, prog, init, at, pc, caps, Point{at, pc, caps}, Nil{}, proof, {==})

def Accepted(+world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, best: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Data:
  match best:
    case None{}:
      Unit
    case Some{+caps}:
      +Sigma<P.At, at => +Sigma<U32, pc => +Sigma<{R.trie.at(R.Inst, prog, pc) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}, _ =>
        Walk(world, prog, init, Point{at, pc, caps})>>>

def accepted(best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>,
    cert: Scan.Best(world, prog, init, best)) -> Accepted(world, prog, init, best):
  match best:
    case None{}:
      Unit{}
    case Some{+caps}:
      (+at, (+pc, (op, reached))) = cert
      (at, (pc, (op, forward(world, prog, init, at, pc, caps, reached))))

def canonical(+s: String, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +fuel: Nat, +pos: U32,
    +prev: Maybe<&2, Char>, +any: Bool) -> Accepted(Origin.Source{s, pos, prev}, prog, init, Plain.plain.seed(s, prog, fuel, init, any, pos, prev)):
  accepted(Plain.plain.seed(s, prog, fuel, init, any, pos, prev), Origin.Source{s, pos, prev}, prog, init, Run.start(s, prog, init, fuel, pos, prev, any))
