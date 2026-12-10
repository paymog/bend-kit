import Base
import ./regex.bend as R
import ./bit-round-proof.bend as Bit
import ./bit-scan-proof.bend as Scan
import ./bit-seed-order-proof.bend as Order
import ./closure-coverage-proof.bend as C
import ./closure-observe-proof.bend as O
import ./closure-union-proof.bend as Union
import ./dfa-search-proof.bend as Search
import ./scan-successor-proof.bend as Bound
import ./closure-drain-proof.bend as Drain
import ./emit-target-proof.bend as Target
import bend-mathlib@0.8.0.0/nat.bend as N

def program(xs: List<&2, R.Inst>) -> R.Trie<R.Inst>:
  R.trie.from(R.Inst, xs, 0, R.TTip{})

def size(xs: List<&2, R.Inst>) -> Nat:
  List.length(&2, R.Inst, xs)

def fuel(xs: List<&2, R.Inst>) -> Nat:
  Nat.add(Nat.mul(3n, size(xs)), 2n)

def ready(+xs: List<&2, R.Inst>, +key: R.Sk, +next: Maybe<&2, Char>) -> List<&2, R.Th>:
  R.close(fuel(xs), program(xs), 0, R.dk.prev(R.dk.kind(key)), next, R.Cl{R.dk.ths(R.dk.pcs(key)), R.TTip{}, Nil{}})

def scan(+xs: List<&2, R.Inst>, rs: List<&2, R.Th>, +c: Maybe<&2, Char>) -> R.Sc:
  R.scan(rs, program(xs), c, True{}, R.Sc{Nil{}, None{}, False{}})

def hit(+xs: List<&2, R.Inst>, +key: R.Sk, +next: Maybe<&2, Char>) ->
    {R.dt.hit(R.dfa.go(program(xs), fuel(xs), key, next)) == O.observed(R.vm.pcs(ready(xs, key, next)), program(xs), O.Accept{}) : Bool}:
  O.scan.hit(ready(xs, key, next), program(xs), next)

def budget.next(+xs: List<&2, R.Inst>, +key: R.Sk, +c: Maybe<&2, Char>, +code: C.Code(C.Context{xs, None{}, None{}}),
    +live: Drain.Live(R.dk.ths(R.dk.pcs(key)), size(xs))) -> Bound.Scan(scan(xs, ready(xs, key, c), c), size(xs), size(xs)):
  (fit, edges) = code
  Bound.successors(xs, 0, R.dk.prev(R.dk.kind(key)), c, True{}, R.dk.ths(R.dk.pcs(key)), fit, edges, live)

def range(+xs: List<&2, R.Inst>, +key: R.Sk, +c: Maybe<&2, Char>, code: C.Code(C.Context{xs, None{}, None{}}),
    live: Drain.Live(R.dk.ths(R.dk.pcs(key)), size(xs))) -> Drain.Live(ready(xs, key, c), size(xs)):
  (fit, edges) = code
  Bound.closure(fuel(xs), xs, 0, R.dk.prev(R.dk.kind(key)), c, R.Cl{R.dk.ths(R.dk.pcs(key)), R.TTip{}, Nil{}}, fit, edges, live, Unit{})

# With only begin/end assertions, the closure sees presence, not the scalar.
def observe(+xs: List<&2, R.Inst>, +p: U32, +a: Maybe<&2, Char>, +b: Maybe<&2, Char>, +c: Maybe<&2, Char>, +d: Maybe<&2, Char>,
    +seeds: List<&2, R.Th>, +q: O.Query, tags: Search.TagsWith(2n, O.prog(C.Context{xs, a, c})),
    prev: Search.SameContext(False{}, a, b), next: Search.SameContext(False{}, c, d)) ->
    {O.observed(O.pcs(C.Context{xs, a, c}, p, seeds), O.prog(C.Context{xs, a, c}), q) ==
      O.observed(O.pcs(C.Context{xs, b, d}, p, seeds), O.prog(C.Context{xs, b, d}), q) : Bool}:
  +ctx : C.Context = C.Context{xs, a, c}
  +prog = O.prog(ctx)
  +fuel = Union.Fuel(ctx)
  +st : R.Cl = R.Cl{seeds, R.TTip{}, Nil{}}
  Equal.cong(List<&2, R.Th>, Bool, ready => O.observed(R.vm.pcs(ready), prog, q),
    R.close(fuel, prog, p, a, c, st), R.close(fuel, prog, p, b, d, st),
    Search.close.with(fuel, False{}, prog, p, a, b, c, d, st, tags, prev, next))

def seen(+xs: List<&2, R.Inst>, +ready: List<&2, R.Th>, +view: Bit.View, +c: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) -> Bool:
  +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
  +sc = R.scan(ready, prog, Some{Chr{c}}, True{}, R.Sc{Nil{}, None{}, False{}})
  +ctx : C.Context = C.Context{xs, prev, next}
  O.observed(O.pcs(ctx, 0, R.dk.ths(R.dt.pcs(R.dt.of(sc)))), prog, Scan.query(view))

def advance(+xs: List<&2, R.Inst>, +ready: List<&2, R.Th>, +view: Bit.View, +c: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    tags: Search.TagsWith(2n, O.prog(Scan.next(xs, c, view))), code: C.Code(Scan.next(xs, c, view)),
    dfa_ok: Order.Budget(Order.dfa(R.scan(ready, O.prog(Scan.next(xs, c, view)), Some{Chr{c}}, True{}, R.Sc{Nil{}, None{}, False{}})), C.size(Scan.next(xs, c, view))),
    bit_ok: Order.Budget(Scan.seeds(ready, O.prog(Scan.next(xs, c, view)), c), C.size(Scan.next(xs, c, view))),
    prior: Search.SameContext(False{}, Some{Chr{c}}, prev), following: Search.SameContext(False{}, Scan.next.char(view), next)) ->
    {Scan.continued(xs, ready, view, c) == seen(xs, ready, view, c, prev, next) : Bool}:
  +ctx = Scan.next(xs, c, view)
  +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
  +sc = R.scan(ready, prog, Some{Chr{c}}, True{}, R.Sc{Nil{}, None{}, False{}})
  +q = Scan.query(view)
  +seeds = Order.dfa(sc)
  Equal.trans(Bool, Scan.continued(xs, ready, view, c), O.observed(O.pcs(ctx, 0, seeds), prog, q), seen(xs, ready, view, c, prev, next),
    Equal.sym(Bool, O.observed(O.pcs(ctx, 0, seeds), prog, q), Scan.continued(xs, ready, view, c), Order.closure.agrees(ctx, 0, sc, q, code, dfa_ok, bit_ok)),
    observe(xs, 0, Some{Chr{c}}, prev, Scan.next.char(view), next, seeds, q, tags, prior, following))

def seed.live(+seeds: List<&2, R.Th>, +n: Nat, budget: Order.Budget(seeds, n)) -> Drain.Live(seeds, n):
  (live, _) = budget
  live

def seed.fuel(+seeds: List<&2, R.Th>, +n: Nat, budget: Order.Budget(seeds, n)) -> N.le(Drain.count(seeds), Nat.add(n, 2n)):
  (_, enough) = budget
  enough

def next.live(+xs: List<&2, R.Inst>, +key: R.Sk, +c: U32, +code: C.Code(C.Context{xs, None{}, None{}}),
    zero: Target.At(size(xs), 0), live: Drain.Live(R.dk.ths(R.dk.pcs(key)), size(xs))) ->
    Drain.Live(R.dk.ths(R.dt.pcs(R.dfa.go(program(xs), fuel(xs), key, Some{Chr{c}}))), size(xs)):
  +here : Maybe<&2, Char> = Some{Chr{c}}
  +sc = scan(xs, ready(xs, key, here), here)
  seed.live(Order.dfa(sc), size(xs), Order.dfa.budget(sc, size(xs), zero, budget.next(xs, key, here, code, live)))

def step(+xs: List<&2, R.Inst>, +key: R.Sk, +view: Bit.View, +cur: U32, +c: U32, +acc: R.Bs, +next: Maybe<&2, Char>,
    +code: C.Code(C.Context{xs, None{}, None{}}), +zero: Target.At(size(xs), 0), +tags: Search.TagsWith(2n, program(xs)),
    +live: Drain.Live(R.dk.ths(R.dk.pcs(key)), size(xs)), layout: Scan.MaskOf(ready(xs, key, Some{Chr{c}}), program(xs), cur),
    miss: Scan.Miss(ready(xs, key, Some{Chr{c}}), program(xs)), initial: Scan.Initial(xs, view, c, acc), query_fit: O.Fit(Scan.query(view)),
    following: Search.SameContext(False{}, Scan.next.char(view), next)) ->
    {Bit.see(view, R.bits.step(R.bits.sets(xs, fuel(xs), program(xs), 0), cur, c, acc)) ==
      O.observed(R.vm.pcs(ready(xs, R.dk.key(1, R.dt.pcs(R.dfa.go(program(xs), fuel(xs), key, Some{Chr{c}}))), next)), program(xs), Scan.query(view)) : Bool}:
  +here : Maybe<&2, Char> = Some{Chr{c}}
  +rs = ready(xs, key, here)
  +sc = scan(xs, rs, here)
  +n = size(xs)
  +bound = budget.next(xs, key, here, code, live)
  +dfa_ok = Order.dfa.budget(sc, n, zero, bound)
  +seeds = Order.bit(sc)
  +bit_ok = Order.bit.budget(sc, n, zero, bound)
  fit = C.cap(C.Context{xs, None{}, None{}}, code)
  Equal.trans(Bool, Scan.outcome(xs, view, cur, c, acc), Scan.continued(xs, rs, view, c), seen(xs, rs, view, c, R.dk.prev(1), next),
    Scan.step.agrees(xs, rs, view, cur, c, acc, fit, layout, miss, initial, query_fit, tags, code,
      seed.live(seeds, n, bit_ok), seed.fuel(seeds, n, bit_ok), range(xs, key, here, code, live)),
    advance(xs, rs, view, c, R.dk.prev(1), next, tags, code, dfa_ok, bit_ok, {==}, following))
