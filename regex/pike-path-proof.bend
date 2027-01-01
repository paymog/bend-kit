import Base
import ./regex.bend as R
import ./pike-source-proof.bend as Origin

# A backwards log of a single real thread, including the captures overwritten
# by Save. Dropping another copy of a PC does not invalidate the retained log.
type Log is Data:
  Seed{}
  Jump{pc: U32, pre: Log}
  First{pc: U32, other: U32, pre: Log}
  Second{pc: U32, other: U32, pre: Log}
  Save{pc: U32, k: U32, old: List<&2, Maybe<&2, U32>>, pre: Log}
  Test{pc: U32, k: U32, pre: Log}
  Take{pc: U32, c: U32, pos: U32, prev: Maybe<&2, Char>, neg: Bool, items: List<&2, R.Item>, pre: Log}

type At is Data:
  At{pos: U32, prev: Maybe<&2, Char>, rest: String}

def text(at: At) -> String:
  At{_, _, s} = at
  s

def Root(+world: Origin.Source, at: At) -> Data:
  At{pos, prev, rest} = at
  Origin.Placed(world, pos, prev, rest)

def Path(log: Log, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: At, +pc: U32,
    +caps: List<&2, Maybe<&2, U32>>) -> Data:
  match log:
    case Seed{}:
      +Sigma<{pc == 0 : U32}, _ => +Sigma<{caps == init : List<&2, Maybe<&2, U32>>}, _ => Root(world, at)>>
    case Jump{+p, pre}:
      +Sigma<{R.trie.at(R.Inst, prog, p) == Some{R.IJmp{pc}} : Maybe<&2, R.Inst>}, _ => Path(pre, world, prog, init, at, p, caps)>
    case First{+p, q, pre}:
      +Sigma<{R.trie.at(R.Inst, prog, p) == Some{R.ISplit{pc, q}} : Maybe<&2, R.Inst>}, _ => Path(pre, world, prog, init, at, p, caps)>
    case Second{+p, q, pre}:
      +Sigma<{R.trie.at(R.Inst, prog, p) == Some{R.ISplit{q, pc}} : Maybe<&2, R.Inst>}, _ => Path(pre, world, prog, init, at, p, caps)>
    case Save{+p, +k, +old, pre}:
      At{pos, _, _} = at
      +Sigma<{R.trie.at(R.Inst, prog, p) == Some{R.ISave{k}} : Maybe<&2, R.Inst>}, _ =>
        +Sigma<{pc == (p + 1 : U32) : U32}, _ =>
          +Sigma<{caps == List.set(&2, Maybe<&2, U32>, old, U32.to_nat(k), Some{pos}) : List<&2, Maybe<&2, U32>>}, _ =>
            Path(pre, world, prog, init, at, p, old)>>>
    case Test{+p, +k, pre}:
      At{_, prev, rest} = at
      +Sigma<{R.trie.at(R.Inst, prog, p) == Some{R.IAssert{k}} : Maybe<&2, R.Inst>}, _ =>
        +Sigma<{pc == (p + 1 : U32) : U32}, _ =>
          +Sigma<{R.assert.ok(k, prev, String.get(rest, 0n)) == True{} : Bool}, _ => Path(pre, world, prog, init, at, p, caps)>>>
    case Take{+p, +c, +old, prev, neg, items, pre}:
      At{pos, cur, rest} = at
      +Sigma<{R.trie.at(R.Inst, prog, p) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>}, _ =>
        +Sigma<{pc == (p + 1 : U32) : U32}, _ => +Sigma<{pos == (old + 1 : U32) : U32}, _ =>
          +Sigma<{cur == Some{Chr{c}} : Maybe<&2, Char>}, _ =>
            +Sigma<{Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}, _ =>
              Path(pre, world, prog, init, At{old, prev, SCon{Chr{c}, rest}}, p, caps)>>>>>

def Reached(+world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: At, t: R.Th) -> Data:
  R.Th{pc, caps} = t
  +Sigma<Log, log => Path(log, world, prog, init, at, pc, caps)>

def Threads(+world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: At, xs: List<&2, R.Th>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{h, t}:
      +Sigma<Reached(world, prog, init, at, h), _ => Threads(world, prog, init, at, t)>

def reverse(+world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: At, xs: List<&2, R.Th>, +acc: List<&2, R.Th>,
    paths: Threads(world, prog, init, at, xs), done: Threads(world, prog, init, at, acc)) ->
    Threads(world, prog, init, at, List.reverse.go(&2, R.Th, xs, acc)):
  match xs:
    case Nil{}:
      done
    case Con{h, t}:
      (head, rest) = paths
      reverse(world, prog, init, at, t, h <> acc, rest, (head, done))

def Closed(+world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: At, state: R.Cl) -> Data:
  R.Cl{pending, _, done} = state
  +Sigma<Threads(world, prog, init, at, pending), _ => Threads(world, prog, init, at, done)>

def assertion(ok: Bool, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +s: String,
    +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +k: U32, +todo: List<&2, R.Th>, +past: R.Trie<Unit>, +out: List<&2, R.Th>,
    inst: {R.trie.at(R.Inst, prog, pc) == Some{R.IAssert{k}} : Maybe<&2, R.Inst>},
    holds: {R.assert.ok(k, prev, String.get(s, 0n)) == ok : Bool},
    head: Reached(world, prog, init, At{pos, prev, s}, R.Th{pc, caps}),
    stack: Threads(world, prog, init, At{pos, prev, s}, todo), done: Threads(world, prog, init, At{pos, prev, s}, out)) ->
    Closed(world, prog, init, At{pos, prev, s}, R.close.assert(ok, pc, caps, todo, past, out)):
  match ok:
    case False{}:
      (stack, done)
    case True{}:
      (log, proof) = head
      (((Test{pc, k, log}, (inst, ({==}, (holds, proof)))), stack), done)

def instruction(op: Maybe<&2, R.Inst>, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +s: String,
    +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +past: R.Trie<Unit>, +out: List<&2, R.Th>,
    +inst: {R.trie.at(R.Inst, prog, pc) == op : Maybe<&2, R.Inst>},
    +head: Reached(world, prog, init, At{pos, prev, s}, R.Th{pc, caps}),
    stack: Threads(world, prog, init, At{pos, prev, s}, todo), done: Threads(world, prog, init, At{pos, prev, s}, out)) ->
    Closed(world, prog, init, At{pos, prev, s}, R.close.inst(op, pc, caps, todo, past, out, pos, prev, String.get(s, 0n))):
  match op:
    case None{}:
      (stack, done)
    case Some{R.IJmp{_}}:
      (log, proof) = head
      (((Jump{pc, log}, (inst, proof)), stack), done)
    case Some{R.ISplit{+x, +y}}:
      (+log, +proof) = head
      (((First{pc, y, log}, (inst, proof)), ((Second{pc, x, log}, (inst, proof)), stack)), done)
    case Some{R.ISave{k}}:
      (log, proof) = head
      (((Save{pc, k, caps, log}, (inst, ({==}, ({==}, proof)))), stack), done)
    case Some{R.IAssert{+k}}:
      assertion(R.assert.ok(k, prev, String.get(s, 0n)), world, prog, init, pos, prev, s, pc, caps, k, todo, past, out, inst, {==}, head, stack, done)
    case Some{R.ISet{_, _}}:
      (stack, (head, done))
    case Some{R.IMatch{}}:
      (stack, (head, done))

def seen(hit: Bool, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +s: String,
    +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +past: R.Trie<Unit>, +out: List<&2, R.Th>,
    head: Reached(world, prog, init, At{pos, prev, s}, R.Th{pc, caps}),
    stack: Threads(world, prog, init, At{pos, prev, s}, todo), done: Threads(world, prog, init, At{pos, prev, s}, out)) ->
    Closed(world, prog, init, At{pos, prev, s}, R.close.seen(hit, prog, pc, caps, todo, past, out, pos, prev, String.get(s, 0n))):
  match hit:
    case True{}:
      (stack, done)
    case False{}:
      instruction(R.trie.at(R.Inst, prog, pc), world, prog, init, pos, prev, s, pc, caps, todo, R.trie.set(Unit, past, pc, Unit{}), out,
        {==}, head, stack, done)

def close(fuel: Nat, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +s: String,
    state: R.Cl, valid: Closed(world, prog, init, At{pos, prev, s}, state)) ->
    Threads(world, prog, init, At{pos, prev, s}, R.close(fuel, prog, pos, prev, String.get(s, 0n), state)):
  match fuel state:
    case 0n R.Cl{_, _, out}:
      (_, done) = valid
      reverse(world, prog, init, At{pos, prev, s}, out, Nil{}, done, Unit{})
    case 1n+_ R.Cl{Nil{}, _, out}:
      (_, done) = valid
      reverse(world, prog, init, At{pos, prev, s}, out, Nil{}, done, Unit{})
    case 1n+f R.Cl{Con{R.Th{+pc, +caps}, +todo}, +past, +out}:
      ((head, tail), done) = valid
      +hit = Maybe.is_some(&2, Unit, R.trie.at(Unit, past, pc))
      close(f, world, prog, init, pos, prev, s, R.close.seen(hit, prog, pc, caps, todo, past, out, pos, prev, String.get(s, 0n)),
        seen(hit, world, prog, init, pos, prev, s, pc, caps, todo, past, out, head, tail, done))
