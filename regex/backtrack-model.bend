import Base
import ./regex.bend as R

def Answer() -> Data:
  Maybe<&2, List<&2, Maybe<&2, U32>>>

type Choice is Data:
  Follow{stack: List<&2, R.Th>}
  Consume{next: R.Th, rest: List<&2, R.Th>}
  Accept{caps: List<&2, Maybe<&2, U32>>}

def select(ok: Bool, +pc: U32, caps: List<&2, Maybe<&2, U32>>, rest: List<&2, R.Th>) -> Choice:
  match ok:
    case False{}:
      Follow{rest}
    case True{}:
      Follow{R.Th{(pc + 1 : U32), caps} <> rest}

def advance(hit: Bool, +pc: U32, caps: List<&2, Maybe<&2, U32>>, rest: List<&2, R.Th>) -> Choice:
  match hit:
    case False{}:
      Follow{rest}
    case True{}:
      Consume{R.Th{(pc + 1 : U32), caps}, rest}

def choose(op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, rest: List<&2, R.Th>,
    pos: U32, prev: Maybe<&2, Char>, current: Maybe<&2, Char>) -> Choice:
  match op:
    case None{}:
      Follow{rest}
    case Some{R.IJmp{to}}:
      Follow{R.Th{to, caps} <> rest}
    case Some{R.ISplit{first, second}}:
      Follow{R.Th{first, caps} <> R.Th{second, caps} <> rest}
    case Some{R.ISave{slot}}:
      Follow{R.Th{(pc + 1 : U32), List.set(&2, Maybe<&2, U32>, caps, U32.to_nat(slot), Some{pos})} <> rest}
    case Some{R.IAssert{k}}:
      select(R.assert.ok(k, prev, current), pc, caps, rest)
    case Some{R.ISet{neg, items}}:
      match current:
        case None{}:
          Follow{rest}
        case Some{Chr{x}}:
          advance(Bool.xor(neg, R.items.has(items, x)), pc, caps, rest)
    case Some{R.IMatch{}}:
      Accept{caps}

def visit(seen: Bool, +prog: R.Trie<R.Inst>, +pc: U32, caps: List<&2, Maybe<&2, U32>>,
    rest: List<&2, R.Th>, pos: U32, prev: Maybe<&2, Char>, c: Maybe<&2, Char>) -> Choice:
  match seen:
    case True{}:
      Follow{rest}
    case False{}:
      choose(R.trie.at(R.Inst, prog, pc), pc, caps, rest, pos, prev, c)

def or_else(r: Answer(), fallback: Unit -> Answer()) -> Answer():
  match r:
    case None{}:
      fallback(Unit{})
    case Some{x}:
      Some{x}

def resolve(choice: Choice, step: R.Th -> Answer(), retry: List<&2, R.Th> -> Answer()) -> Answer():
  match choice:
    case Follow{stack}:
      retry(stack)
    case Consume{next, rest}:
      or_else(step(next), _ => retry(rest))
    case Accept{caps}:
      Some{caps}

def mark(seen: Bool, set: R.Trie<Unit>, p: U32) -> R.Trie<Unit>:
  match seen:
    case True{}:
      set
    case False{}:
      R.trie.set(Unit, set, p, Unit{})

# At a split, work on the first branch stays ahead of its sibling. A consuming
# branch tries the entire remaining input before any sibling is considered.
# Repeated epsilon PCs at this position are skipped, cutting nullable cycles.
def run(s: String, fuel: Nat, +budget: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>,
    stack: List<&2, R.Th>, +seen: R.Trie<Unit>) -> Answer():
  match s fuel stack:
    case _ 0n _:
      None{}
    case _ 1n+_ Nil{}:
      None{}
    case SNil{} 1n+ +f Con{R.Th{+p, +caps}, +rest}:
      +hit = Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, p))
      resolve(visit(hit, prog, p, caps, rest, pos, prev, None{}), _ => None{},
        todo => run(SNil{}, f, budget, prog, pos, prev, todo, mark(hit, seen, p)))
    case SCon{+h, +tail} 1n+ +f Con{R.Th{+p, +caps}, +rest}:
      +hit = Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, p))
      resolve(visit(hit, prog, p, caps, rest, pos, prev, Some{h}),
        t => run(tail, budget, budget, prog, (pos + 1 : U32), Some{h}, [t], R.TTip{}),
        todo => run(SCon{h, tail}, f, budget, prog, pos, prev, todo, mark(hit, seen, p)))

def anchored(s: String, +fuel: Nat, prog: R.Trie<R.Inst>, pos: U32, prev: Maybe<&2, Char>, th: R.Th) -> Answer():
  run(s, fuel, fuel, prog, pos, prev, [th], R.TTip{})

def find(s: String, +fuel: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>) -> Answer():
  match s:
    case SNil{}:
      anchored(SNil{}, fuel, prog, pos, prev, R.Th{0, init})
    case SCon{+h, +tail}:
      or_else(anchored(SCon{h, tail}, fuel, prog, pos, prev, R.Th{0, init}),
        _ => find(tail, fuel, prog, (pos + 1 : U32), Some{h}, init))

def captures(re: R.Regex, s: String) -> Answer():
  R.Regex{prog, fuel, slots, _, _, _, _, _, _, _, _, _, _} = re
  find(s, fuel, prog, 0, None{}, List.replicate(Maybe<&2, U32>, slots, None{}))

def spans(re: R.Regex, s: String) -> Maybe<&2, List<&2, Maybe<&2, R.Span>>>:
  R.find.spans(captures(re, s))
