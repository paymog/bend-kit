import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-source-proof.bend as Origin

# Saved matches retain the exact accepting PC, cursor and capture vector.
def Best(+world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, best: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Data:
  match best:
    case None{}:
      Unit
    case Some{+caps}:
      +Sigma<P.At, at => +Sigma<U32, pc => +Sigma<{R.trie.at(R.Inst, prog, pc) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}, _ =>
        P.Reached(world, prog, init, at, R.Th{pc, caps})>>>

def after(+pos: U32, +c: U32, s: String) -> P.At:
  P.At{(pos + 1 : U32), Some{Chr{c}}, s}

def next(at: P.At) -> P.At:
  P.At{+pos, _, s} = at
  match s:
    case SNil{}:
      P.At{pos, None{}, SNil{}}
    case SCon{Chr{c}, tail}:
      after(pos, c, tail)

def Closing(+world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: P.At, state: R.Sc) -> Data:
  R.Sc{items, best, _} = state
  +Sigma<P.Threads(world, prog, init, at, items), _ => Best(world, prog, init, best)>

def Scanned(+world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: P.At, state: R.Sc) -> Data:
  Closing(world, prog, init, next(at), state)

def accept(any: Bool, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: P.At, +pc: U32,
    +caps: List<&2, Maybe<&2, U32>>, +items: List<&2, R.Th>,
    i: {R.trie.at(R.Inst, prog, pc) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}, head: P.Reached(world, prog, init, at, R.Th{pc, caps}),
    pending: P.Threads(world, prog, init, next(at), items)) -> Scanned(world, prog, init, at, R.scan.hit(any, caps, items)):
  match any:
    case True{}:
      (Unit{}, (at, (pc, (i, head))))
    case False{}:
      (pending, (at, (pc, (i, head))))

def take(hit: Bool, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +c: U32, +s: String,
    +pc: U32, +neg: Bool, +set: List<&2, R.Item>, +caps: List<&2, Maybe<&2, U32>>, +items: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    i: {R.trie.at(R.Inst, prog, pc) == Some{R.ISet{neg, set}} : Maybe<&2, R.Inst>},
    holds: {Bool.xor(neg, R.items.has(set, c)) == hit : Bool},
    head: P.Reached(world, prog, init, P.At{pos, prev, SCon{Chr{c}, s}}, R.Th{pc, caps}),
    valid: Scanned(world, prog, init, P.At{pos, prev, SCon{Chr{c}, s}}, R.Sc{items, best, False{}})) ->
    Scanned(world, prog, init, P.At{pos, prev, SCon{Chr{c}, s}}, R.scan.set(hit, pc, caps, items, best)):
  match hit:
    case False{}:
      valid
    case True{}:
      (log, proof) = head
      (pending, done) = valid
      (((P.Take{pc, c, pos, prev, neg, set, log}, (i, ({==}, ({==}, ({==}, (holds, proof)))))), pending), done)

def char(s: String, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>,
    +pc: U32, +neg: Bool, +set: List<&2, R.Item>, +caps: List<&2, Maybe<&2, U32>>, +items: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    i: {R.trie.at(R.Inst, prog, pc) == Some{R.ISet{neg, set}} : Maybe<&2, R.Inst>},
    head: P.Reached(world, prog, init, P.At{pos, prev, s}, R.Th{pc, caps}),
    valid: Scanned(world, prog, init, P.At{pos, prev, s}, R.Sc{items, best, False{}})) ->
    Scanned(world, prog, init, P.At{pos, prev, s}, R.scan.char(String.get(s, 0n), neg, set, pc, caps, items, best)):
  match s:
    case SNil{}:
      valid
    case SCon{Chr{+c}, tail}:
      take(Bool.xor(neg, R.items.has(set, c)), world, prog, init, pos, prev, c, tail, pc, neg, set, caps, items, best, i, {==}, head, valid)

def instruction(op: Maybe<&2, R.Inst>, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +s: String,
    +any: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +items: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    i: {R.trie.at(R.Inst, prog, pc) == op : Maybe<&2, R.Inst>},
    head: P.Reached(world, prog, init, P.At{pos, prev, s}, R.Th{pc, caps}),
    valid: Scanned(world, prog, init, P.At{pos, prev, s}, R.Sc{items, best, False{}})) ->
    Scanned(world, prog, init, P.At{pos, prev, s}, R.scan.inst(op, String.get(s, 0n), any, pc, caps, items, best)):
  match op:
    case Some{R.IMatch{}}:
      (pending, _) = valid
      accept(any, world, prog, init, P.At{pos, prev, s}, pc, caps, items, i, head, pending)
    case Some{R.ISet{neg, set}}:
      char(s, world, prog, init, pos, prev, pc, neg, set, caps, items, best, i, head, valid)
    case None{}:
      valid
    case Some{R.ISave{_}}:
      valid
    case Some{R.IAssert{_}}:
      valid
    case Some{R.IJmp{_}}:
      valid
    case Some{R.ISplit{_, _}}:
      valid

def step(stop: Bool, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +s: String,
    +any: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +items: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    head: P.Reached(world, prog, init, P.At{pos, prev, s}, R.Th{pc, caps}),
    valid: Scanned(world, prog, init, P.At{pos, prev, s}, R.Sc{items, best, stop})) ->
    Scanned(world, prog, init, P.At{pos, prev, s}, R.scan.go(stop, R.Th{pc, caps}, prog, String.get(s, 0n), any, items, best)):
  match stop:
    case True{}:
      valid
    case False{}:
      instruction(R.trie.at(R.Inst, prog, pc), world, prog, init, pos, prev, s, any, pc, caps, items, best, {==}, head, valid)

def scan(xs: List<&2, R.Th>, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +s: String,
    +any: Bool, st: R.Sc, paths: P.Threads(world, prog, init, P.At{pos, prev, s}, xs),
    valid: Scanned(world, prog, init, P.At{pos, prev, s}, st)) -> Scanned(world, prog, init, P.At{pos, prev, s}, R.scan(xs, prog, String.get(s, 0n), any, st)):
  match xs st:
    case Nil{} R.Sc{_, _, _}:
      valid
    case Con{R.Th{+pc, +caps}, tail} R.Sc{+items, +best, +stop}:
      (head, rest) = paths
      scan(tail, world, prog, init, pos, prev, s, any, R.scan.go(stop, R.Th{pc, caps}, prog, String.get(s, 0n), any, items, best), rest,
        step(stop, world, prog, init, pos, prev, s, any, pc, caps, items, best, head, valid))
