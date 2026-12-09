import Base
import ./regex.bend as R
import ./dfa-step-proof.bend as Step
import ./dfa-search-proof.bend as Search

# None means the prefix already accepted. Some carries the frontier before
# the next character: an empty PC list is precisely the restart state.
def advance(st: Maybe<&2, R.Sk>, +c: Char, +prog: R.Trie<R.Inst>, +fuel: Nat) -> Maybe<&2, R.Sk>:
  match st:
    case None{}:
      None{}
    case Some{k}:
      +step = R.dfa.go(prog, fuel, k, Some{c})
      Bool.pick(Maybe<&2, R.Sk>, R.dt.hit(step), None{}, Some{R.dk.key(Step.kind(Some{c}), R.dt.pcs(step))})

def prefix(s: String, st: Maybe<&2, R.Sk>, +prog: R.Trie<R.Inst>, +fuel: Nat) -> Maybe<&2, R.Sk>:
  match s:
    case SNil{}:
      st
    case SCon{c, t}:
      prefix(t, advance(st, c, prog, fuel), prog, fuel)

def resume(st: Maybe<&2, R.Sk>, s: String, prog: R.Trie<R.Inst>, fuel: Nat) -> Bool:
  match st:
    case None{}:
      True{}
    case Some{k}:
      Search.trace(s, k, prog, fuel)

def resume.step(hit: Bool, +k: R.Sk, +s: String, +prog: R.Trie<R.Inst>, +fuel: Nat) ->
    {resume(Bool.pick(Maybe<&2, R.Sk>, hit, None{}, Some{k}), s, prog, fuel) == (hit || Search.trace(s, k, prog, fuel)) : Bool}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def cons(+st: Maybe<&2, R.Sk>, +c: Char, +s: String, +prog: R.Trie<R.Inst>, +fuel: Nat) ->
    {resume(advance(st, c, prog, fuel), s, prog, fuel) == resume(st, SCon{c, s}, prog, fuel) : Bool}:
  match st:
    case None{}:
      {==}
    case Some{k}:
      +step = R.dfa.go(prog, fuel, k, Some{c})
      resume.step(R.dt.hit(step), R.dk.key(Step.kind(Some{c}), R.dt.pcs(step)), s, prog, fuel)

def split(+a: String, +b: String, +st: Maybe<&2, R.Sk>, +prog: R.Trie<R.Inst>, +fuel: Nat) ->
    {resume(prefix(a, st, prog, fuel), b, prog, fuel) == resume(st, a ++ b, prog, fuel) : Bool}:
  match a:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      +next = advance(st, c, prog, fuel)
      Equal.trans(Bool, resume(prefix(t, next, prog, fuel), b, prog, fuel), resume(next, t ++ b, prog, fuel),
        resume(st, SCon{c, t ++ b}, prog, fuel), split(t, b, next, prog, fuel), cons(st, c, t ++ b, prog, fuel))

# A witnessed idle frontier permits the Pike search to start on the suffix
# with a fresh seed and the real preceding scalar.
def restart(+a: String, +b: String, +k: R.Sk, +prog: R.Trie<R.Inst>, +fuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, tags: Search.Tags(prog),
    idle: {prefix(a, Some{k}, prog, fuel) == Some{R.dk.key(Step.kind(prev), Nil{})} : Maybe<&2, R.Sk>}) ->
    {Search.trace(a ++ b, k, prog, fuel) ==
      Search.run.any(b, prog, fuel, init, pos, R.Vm{Search.closed(prog, fuel, pos, prev, String.get(b, 0n), Nil{}, init), None{}}) : Bool}:
  +r = prefix(a, Some{k}, prog, fuel)
  +key = R.dk.key(Step.kind(prev), Nil{})
  +want = Search.run.any(b, prog, fuel, init, pos, R.Vm{Search.closed(prog, fuel, pos, prev, String.get(b, 0n), Nil{}, init), None{}})
  %split(a, b, Some{k}, prog, fuel) : {_ == want : Bool}
  %Equal.sym(Maybe<&2, R.Sk>, r, Some{key}, idle) : {resume(_, b, prog, fuel) == want : Bool}
  Search.trace.agrees(b, prog, fuel, init, pos, prev, Nil{}, tags)
