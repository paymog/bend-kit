import Base
import ./regex.bend as R
import ./dfa-search-proof.bend as Search
import ./capture-dfa-reset-proof.bend as Reset
import ./pike-skip-proof.bend as Pike
import ./dfa-idle-proof.bend as Rows
import ./dfa-restart-proof.bend as Restart
import ./dfa-learn-proof.bend as Learn
import ../lemmas/array.bend as T

# The DFA key forgets captures, but it preserves the ordered pre-close PCs.
type Engine is Data:
  Engine{prog: R.Trie<R.Inst>, fuel: Nat, wb: Bool, init: List<&2, Maybe<&2, U32>>}

def Engine.prog(e: Engine) -> R.Trie<R.Inst>:
  Engine{p, _, _, _} = e
  p

def Engine.fuel(e: Engine) -> Nat:
  Engine{_, f, _, _} = e
  f

def Engine.wb(e: Engine) -> Bool:
  Engine{_, _, w, _} = e
  w

def Engine.init(e: Engine) -> List<&2, Maybe<&2, U32>>:
  Engine{_, _, _, i} = e
  i

type At is Data:
  At{text: String, offset: U32, prev: Maybe<&2, Char>, threads: List<&2, R.Th>}

def Answer() -> Data:
  Maybe<&2, List<&2, Maybe<&2, U32>>>
def key(at: At, k: U32) -> R.Sk:
  At{_, _, _, xs} = at
  R.dk.key(k, R.vm.pcs(xs))

def answer(e: Engine, at: At) -> Answer():
  Engine{+prog, +fuel, _, +init} = e
  At{+s, +p, +prev, +xs} = at
  Pike.ref(s, Pike.Runner{Pike.Engine{prog, fuel, init, False{}}, None{}, None{}, None{}}, p,
    R.Vm{Search.closed(prog, fuel, p, prev, String.get(s, 0n), xs, init), None{}})

def front(+s: String, +p: U32, +c: U32, xs: List<&2, R.Th>) -> At:
  At{s, (p + 1 : U32), Some{Chr{c}}, List.reverse(&2, R.Th, xs)}

def close.next(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +p: U32,
    +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {R.run.close(R.Sc{xs, None{}, False{}}, prog, fuel, init, None{}, p, prev, next) ==
      R.Vm{Search.closed(prog, fuel, p, prev, next, List.reverse(&2, R.Th, xs), init), None{}} : R.Vm}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def resume(+e: Engine, +s: String, +p: U32, +prev: Maybe<&2, Char>, +c: U32, +xs: List<&2, R.Th>, +consumed: List<&2, R.Th>,
    scan: {Reset.ordered(Engine.prog(e), Some{Chr{c}}, Search.closed(Engine.prog(e), Engine.fuel(e), p, prev, Some{Chr{c}}, xs, Engine.init(e))) ==
      R.Sc{consumed, None{}, False{}} : R.Sc}) ->
    {answer(e, At{SCon{Chr{c}, s}, p, prev, xs}) == answer(e, front(s, p, c, consumed)) : Answer()}:
  Engine{+prog, +fuel, _, +init} = e
  +eng = {Pike.Engine{prog, fuel, init, False{}} : Pike.Engine}
  +r = {Pike.Runner{eng, None{}, None{}, None{}} : Pike.Runner}
  +vm = {R.Vm{Search.closed(prog, fuel, p, prev, Some{Chr{c}}, xs, init), None{}} : R.Vm}
  +sc = Reset.ordered(prog, Some{Chr{c}}, Search.closed(prog, fuel, p, prev, Some{Chr{c}}, xs, init))
  +j = (p + 1 : U32)
  +result = {R.Vm{Search.closed(prog, fuel, j, Some{Chr{c}}, String.get(s, 0n), List.reverse(&2, R.Th, consumed), init), None{}} : R.Vm}
  +next = Pike.next.vm(None{}, sc, eng, j, c, s)
  +updated = Pike.next.vm(None{}, R.Sc{consumed, None{}, False{}}, eng, j, c, s)
  Equal.trans(Answer(), Pike.ref(SCon{Chr{c}, s}, r, p, vm), Pike.ref(s, r, j, next), Pike.ref(s, r, j, result),
    Pike.ref.next(s, c, eng, None{}, None{}, None{}, p, vm, sc, {==}),
    Equal.cong(R.Vm, Answer(), x => Pike.ref(s, r, j, x), next, result,
      Equal.trans(R.Vm, next, updated, result,
        Equal.cong(R.Sc, R.Vm, a => Pike.next.vm(None{}, a, eng, j, c, s), sc, R.Sc{consumed, None{}, False{}}, scan),
        close.next(consumed, prog, fuel, init, j, Some{Chr{c}}, String.get(s, 0n)))))

def Advance(+e: Engine, +s: String, +p: U32, +prev: Maybe<&2, Char>, +c: U32, +xs: List<&2, R.Th>, +dt: R.Dt) -> Data:
  +Sigma<List<&2, R.Th>, ts =>
    +Sigma<{Learn.target(dt, Engine.wb(e), c) == key(At{s, (p + 1 : U32), Some{Chr{c}}, ts}, R.dk.of(Engine.wb(e), c)) : R.Sk}, _ =>
      {answer(e, At{SCon{Chr{c}, s}, p, prev, xs}) == answer(e, At{s, (p + 1 : U32), Some{Chr{c}}, ts}) : Answer()}>>

def pack(+e: Engine, +s: String, +p: U32, +prev: Maybe<&2, Char>, +c: U32, +xs: List<&2, R.Th>, +dt: R.Dt,
    advanced: Reset.Advanced(Reset.ordered(Engine.prog(e), Some{Chr{c}},
      Search.closed(Engine.prog(e), Engine.fuel(e), p, prev, Some{Chr{c}}, xs, Engine.init(e))), dt)) -> Advance(e, s, p, prev, c, xs, dt):
  (+out, (sc, pcs)) = advanced
  (List.reverse(&2, R.Th, out), (Equal.cong(List<&2, U32>, R.Sk, ps => R.dk.key(R.dk.of(Engine.wb(e), c), ps),
    R.dt.pcs(dt), R.vm.pcs(List.reverse(&2, R.Th, out)), pcs), resume(e, s, p, prev, c, xs, out, sc)))

# Shared by learned and warm nonaccepting edges, before choosing the restart.
def step(+e: Engine, +s: String, +p: U32, +prev: Maybe<&2, Char>, +c: U32, +xs: List<&2, R.Th>, +k: U32,
    tags: Search.ContextTags(Engine.wb(e), Engine.prog(e)), ctx: Search.SameContext(Engine.wb(e), R.dk.prev(k), prev),
    +dt: R.Dt, +edge: {R.dfa.go(Engine.prog(e), Engine.fuel(e), R.dk.key(k, R.vm.pcs(xs)), Some{Chr{c}}) == dt : R.Dt},
    no: {R.dt.hit(dt) == False{} : Bool}) -> Advance(e, s, p, prev, c, xs, dt):
  Engine{+prog, +fuel, +wb, +init} = e
  +en = {Engine{prog, fuel, wb, init} : Engine}
  +go = R.dfa.go(prog, fuel, R.dk.key(k, R.vm.pcs(xs)), Some{Chr{c}})
  %edge : Advance(en, s, p, prev, c, xs, _)
  pack(en, s, p, prev, c, xs, go, Reset.round(prog, fuel, wb, k, p, prev, Some{Chr{c}}, xs, init, tags, ctx,
    (%Equal.sym(R.Dt, go, dt, edge) : {R.dt.hit(_) == False{} : Bool}; no)))

def target.empty(+states: T.Tree<R.Sk>, +dst: U32, +dt: R.Dt, +wb: Bool, +c: U32,
    rows: Rows.Rows(states), small: {U32.is_le(dst, 2) == True{} : Bool},
    exact: {T.read(R.Sk, states, dst) == Learn.target(dt, wb, c) : R.Sk}) -> {R.dt.pcs(dt) == Nil{} : List<&2, U32>}:
  +r = T.read(R.Sk, states, dst)
  Equal.trans(List<&2, U32>, R.dt.pcs(dt), R.dk.pcs(r), Nil{},
    Equal.cong(R.Sk, List<&2, U32>, R.dk.pcs, Learn.target(dt, wb, c), r, Equal.sym(R.Sk, r, Learn.target(dt, wb, c), exact)),
    Equal.cong(R.Sk, List<&2, U32>, R.dk.pcs, r, R.dk.key(dst, Nil{}), Rows.read(dst, states, rows, Restart.small(dst, small))))

# The actual row-index test in save.choose may move the replay index only
# when the ordered capture run can start over at the newly saved boundary.
def save.choose(+e: Engine, +s: String, +p: U32, +prev: Maybe<&2, Char>, +c: U32, +xs: List<&2, R.Th>, +k: U32,
    tags: Search.ContextTags(Engine.wb(e), Engine.prog(e)), ctx: Search.SameContext(Engine.wb(e), R.dk.prev(k), prev),
    +states: T.Tree<R.Sk>, +dst: U32, +dt: R.Dt, rows: Rows.Rows(states), small: {U32.is_le(dst, 2) == True{} : Bool},
    exact: {T.read(R.Sk, states, dst) == Learn.target(dt, Engine.wb(e), c) : R.Sk},
    +edge: {R.dfa.go(Engine.prog(e), Engine.fuel(e), R.dk.key(k, R.vm.pcs(xs)), Some{Chr{c}}) == dt : R.Dt},
    no: {R.dt.hit(dt) == False{} : Bool}) ->
    {answer(e, At{SCon{Chr{c}, s}, p, prev, xs}) == answer(e, At{s, (p + 1 : U32), Some{Chr{c}}, Nil{}}) : Answer()}:
  Engine{+prog, +fuel, +wb, +init} = e
  Reset.retired(prog, fuel, wb, k, p, prev, c, s, xs, init, tags, ctx,
    (%Equal.sym(R.Dt, R.dfa.go(prog, fuel, R.dk.key(k, R.vm.pcs(xs)), Some{Chr{c}}), dt, edge) : {R.dt.hit(_) == False{} : Bool}; no),
    (%Equal.sym(R.Dt, R.dfa.go(prog, fuel, R.dk.key(k, R.vm.pcs(xs)), Some{Chr{c}}), dt, edge) : {R.dt.pcs(_) == Nil{} : List<&2, U32>};
      target.empty(states, dst, dt, wb, c, rows, small, exact)))
