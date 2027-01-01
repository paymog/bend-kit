import Base
import ./regex.bend as R
import ./dfa-step-proof.bend as D
import ./utf8-run-proof.bend as Utf8
import ./utf8-aligned-proof.bend as Aligned
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def assert.test.context(k: R.Assertion, +p: Maybe<&2, Char>, +q: Maybe<&2, Char>, +c: Maybe<&2, Char>, +d: Maybe<&2, Char>, eq: D.context(p, q), next: D.context(c, d)) ->
    {R.assert.test(k, p, c) == R.assert.test(k, q, d) : Bool}:
  match k:
    case R.AssertBegin{}:
      (first, _) = eq
      first
    case R.AssertEnd{}:
      (last, _) = next
      last
    case R.AssertBoundary{}:
      (_, before) = eq
      (_, after) = next
      %before : {Bool.xor(R.word(p), R.word(c)) == Bool.xor(_, R.word(d)) : Bool}
      %after : {Bool.xor(R.word(p), R.word(c)) == Bool.xor(R.word(p), _) : Bool}
      {==}
    case R.AssertNonBoundary{}:
      (_, before) = eq
      (_, after) = next
      %before : {Bool.not(Bool.xor(R.word(p), R.word(c))) == Bool.not(Bool.xor(_, R.word(d))) : Bool}
      %after : {Bool.not(Bool.xor(R.word(p), R.word(c))) == Bool.not(Bool.xor(R.word(p), _)) : Bool}
      {==}

def TaggedWith(+bound: Nat, i: Maybe<&2, R.Inst>) -> Data:
  match i:
    case Some{R.IAssert{k}}:
      N.lt(U32.to_nat(k), bound)
    case _:
      Unit

def TagsWith(+bound: Nat, t: R.Trie<R.Inst>) -> Data:
  match t:
    case R.TTip{}:
      Unit
    case R.TNode{v, lo, hi}:
      +Sigma<TaggedWith(bound, v), _ => +Sigma<TagsWith(bound, lo), _ => TagsWith(bound, hi)>>

def Tags(t: R.Trie<R.Inst>) -> Data:
  TagsWith(4n, t)

def get.tagged(+t: R.Trie<R.Inst>, +bound: Nat, here: Bool, left: Bool, +n: U32, tags: TagsWith(bound, t)) ->
    TaggedWith(bound, R.trie.get(R.Inst, t, here, left, n)):
  match t:
    case R.TTip{}:
      Unit{}
    case R.TNode{_, +lo, +hi}:
      match here:
        case True{}:
          (v, (_, _)) = tags
          v
        case False{}:
          match left:
            case True{}:
              (_, (low, _)) = tags
              +k = U32.shr(n)
              get.tagged(lo, bound, U32.is_eq(k, 1), U32.is_even(k), k, low)
            case False{}:
              (_, (_, high)) = tags
              +k = U32.shr(n)
              get.tagged(hi, bound, U32.is_eq(k, 1), U32.is_even(k), k, high)

def at.tagged(+t: R.Trie<R.Inst>, +bound: Nat, +pc: U32, tags: TagsWith(bound, t)) -> TaggedWith(bound, R.trie.at(R.Inst, t, pc)):
  +k = (pc + 1 : U32)
  get.tagged(t, bound, U32.is_eq(k, 1), U32.is_even(k), k, tags)

def ContextTags(word: Bool, t: R.Trie<R.Inst>) -> Data:
  match word:
    case True{}:
      Unit
    case False{}:
      TagsWith(2n, t)

def ContextAssert(word: Bool, +k: U32) -> Data:
  match word:
    case True{}:
      Unit
    case False{}:
      N.lt(U32.to_nat(k), 2n)

def ContextInst(word: Bool, +i: Maybe<&2, R.Inst>) -> Data:
  match word:
    case True{}:
      Unit
    case False{}:
      TaggedWith(2n, i)

def context.inst(+word: Bool, +t: R.Trie<R.Inst>, +pc: U32, tags: ContextTags(word, t)) -> ContextInst(word, R.trie.at(R.Inst, t, pc)):
  match word:
    case True{}:
      Unit{}
    case False{}:
      at.tagged(t, 2n, pc, tags)

def context.assert(word: Bool, +k: U32, tagged: ContextInst(word, Some{R.IAssert{k}})) -> ContextAssert(word, k):
  match word:
    case True{}:
      Unit{}
    case False{}:
      tagged

def SameContext(word: Bool, +p: Maybe<&2, Char>, +q: Maybe<&2, Char>) -> Data:
  match word:
    case True{}:
      D.context(p, q)
    case False{}:
      {Maybe.is_none(&2, Char, p) == Maybe.is_none(&2, Char, q) : Bool}

def assert.plain(tag: Nat, +k: U32, +p: Maybe<&2, Char>, +q: Maybe<&2, Char>, +c: Maybe<&2, Char>, +d: Maybe<&2, Char>,
    eq: {U32.to_nat(k) == tag : Nat}, h: N.lt(tag, 2n), same: SameContext(False{}, p, q), next: SameContext(False{}, c, d)) ->
    {R.assert.ok(k, p, c) == R.assert.ok(k, q, d) : Bool}:
  match tag:
    case 0n:
      %Equal.sym(U32, k, 0, L.u32_to_nat_inj(k, 0, eq)) : {R.assert.ok(_, p, c) == R.assert.ok(_, q, d) : Bool}
      same
    case 1n:
      %Equal.sym(U32, k, 1, L.u32_to_nat_inj(k, 1, eq)) : {R.assert.ok(_, p, c) == R.assert.ok(_, q, d) : Bool}
      next
    case 2n+j:
      Empty.absurd({R.assert.ok(k, p, c) == R.assert.ok(k, q, d) : Bool}, N.lt_zero(j)(h))

def assert.same(word: Bool, +k: U32, +p: Maybe<&2, Char>, +q: Maybe<&2, Char>, +c: Maybe<&2, Char>, +d: Maybe<&2, Char>,
    bound: ContextAssert(word, k), eq: SameContext(word, p, q), next: SameContext(word, c, d)) ->
    {R.assert.ok(k, p, c) == R.assert.ok(k, q, d) : Bool}:
  match word:
    case True{}:
      assert.test.context(R.assert.kind(k), p, q, c, d, eq, next)
    case False{}:
      assert.plain(U32.to_nat(k), k, p, q, c, d, {==}, bound, eq, next)

def inst.context(+i: Maybe<&2, R.Inst>, +word: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>,
    +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +pos: U32, +p: Maybe<&2, Char>, +q: Maybe<&2, Char>,
    +c: Maybe<&2, Char>, +d: Maybe<&2, Char>, tagged: ContextInst(word, i), eq: SameContext(word, p, q), next: SameContext(word, c, d)) ->
    {R.close.inst(i, pc, caps, stack, seen, out, pos, p, c) == R.close.inst(i, pc, caps, stack, seen, out, pos, q, d) : R.Cl}:
  match i:
    case Some{R.IAssert{+k}}:
      Equal.cong(Bool, R.Cl, b => R.close.assert(b, pc, caps, stack, seen, out), R.assert.ok(k, p, c), R.assert.ok(k, q, d),
        assert.same(word, k, p, q, c, d, context.assert(word, k, tagged), eq, next))
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.ISet{_, _}}:
      {==}
    case Some{R.IMatch{}}:
      {==}
    case None{}:
      {==}

def seen.context(hit: Bool, +word: Bool, +prog: R.Trie<R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>,
    +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +pos: U32, +p: Maybe<&2, Char>, +q: Maybe<&2, Char>,
    +c: Maybe<&2, Char>, +d: Maybe<&2, Char>, tags: ContextTags(word, prog), eq: SameContext(word, p, q), next: SameContext(word, c, d)) ->
    {R.close.seen(hit, prog, pc, caps, stack, seen, out, pos, p, c) ==
      R.close.seen(hit, prog, pc, caps, stack, seen, out, pos, q, d) : R.Cl}:
  match hit:
    case True{}:
      {==}
    case False{}:
      inst.context(R.trie.at(R.Inst, prog, pc), word, pc, caps, stack, R.trie.set(Unit, seen, pc, Unit{}), out, pos, p, q, c, d,
        context.inst(word, prog, pc, tags), eq, next)

def close.with(fuel: Nat, +word: Bool, +prog: R.Trie<R.Inst>, +pos: U32, +p: Maybe<&2, Char>, +q: Maybe<&2, Char>, +c: Maybe<&2, Char>, +d: Maybe<&2, Char>,
    st: R.Cl, +tags: ContextTags(word, prog), +eq: SameContext(word, p, q), +next: SameContext(word, c, d)) ->
    {R.close(fuel, prog, pos, p, c, st) == R.close(fuel, prog, pos, q, d, st) : List<&2, R.Th>}:
  match fuel:
    case 0n:
      R.Cl{_, _, _} = st
      {==}
    case 1n+ +f:
      match st:
        case R.Cl{Nil{}, _, _}:
          {==}
        case R.Cl{Con{R.Th{+pc, +caps}, +stack}, +seen, +out}:
          +hit = Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, pc))
          %seen.context(hit, word, prog, pc, caps, stack, seen, out, pos, p, q, c, d, tags, eq, next) :
            {R.close(f, prog, pos, p, c, R.close.seen(hit, prog, pc, caps, stack, seen, out, pos, p, c)) ==
              R.close(f, prog, pos, q, d, _) : List<&2, R.Th>}
          close.with(f, word, prog, pos, p, q, c, d, R.close.seen(hit, prog, pc, caps, stack, seen, out, pos, p, c), tags, eq, next)

def close.context(fuel: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +p: Maybe<&2, Char>, +q: Maybe<&2, Char>, +c: Maybe<&2, Char>,
    st: R.Cl, eq: D.context(p, q)) ->
    {R.close(fuel, prog, pos, p, c, st) == R.close(fuel, prog, pos, q, c, st) : List<&2, R.Th>}:
  close.with(fuel, True{}, prog, pos, p, q, c, c, st, Unit{}, eq, ({==}, {==}))

def closed(+prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>,
    xs: List<&2, R.Th>, init: List<&2, Maybe<&2, U32>>) -> List<&2, R.Th>:
  R.close(fuel, prog, pos, prev, c, R.Cl{R.seed(None{}, xs, init), R.TTip{}, Nil{}})

def step.agrees(+prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>,
    +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) ->
    {R.dfa.go(prog, fuel, R.dk.key(D.kind(prev), R.vm.pcs(xs)), c) ==
      R.dt.of(R.scan(closed(prog, fuel, pos, prev, c, xs, init), prog, c, True{}, R.Sc{Nil{}, None{}, False{}})) : R.Dt}:
  +kind = D.kind(prev)
  +start = {R.Sc{Nil{}, None{}, False{}} : R.Sc}
  +st = {R.Cl{R.seed(None{}, xs, init), R.TTip{}, Nil{}} : R.Cl}
  %Equal.sym(List<&2, R.Th>, R.close(fuel, prog, pos, prev, c, st), R.close(fuel, prog, pos, R.dk.prev(kind), c, st),
      close.context(fuel, prog, pos, prev, R.dk.prev(kind), c, st, D.normalized(prev))) :
    {R.dfa.go(prog, fuel, R.dk.key(kind, R.vm.pcs(xs)), c) ==
      R.dt.of(R.scan(_, prog, c, True{}, start)) : R.Dt}
  D.step.agrees(prog, fuel, pos, kind, c, xs, init)

# Existence-only scans either have no match or have stopped at the first
# match and discarded every active thread.
def scan.good.parts(hit: Bool, best: Maybe<&2, List<&2, Maybe<&2, U32>>>, xs: List<&2, R.Th>) -> Data:
  match hit best:
    case False{} None{}:
      Unit
    case True{} Some{_}:
      match xs:
        case Nil{}:
          Unit
        case Con{_, _}:
          Empty
    case _ _:
      Empty

def ScanGood(sc: R.Sc) -> Data:
  R.Sc{xs, best, hit} = sc
  scan.good.parts(hit, best, xs)

def scan.set.good(ok: Bool, +pc: U32, caps: List<&2, Maybe<&2, U32>>, xs: List<&2, R.Th>) ->
    ScanGood(R.scan.set(ok, pc, caps, xs, None{})):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      Unit{}

def scan.char.good(c: Maybe<&2, Char>, neg: Bool, set: List<&2, R.Item>, pc: U32, caps: List<&2, Maybe<&2, U32>>, xs: List<&2, R.Th>) ->
    ScanGood(R.scan.char(c, neg, set, pc, caps, xs, None{})):
  match c:
    case None{}:
      Unit{}
    case Some{Chr{+x}}:
      scan.set.good(Bool.xor(neg, R.items.has(set, x)), pc, caps, xs)

def scan.inst.good(i: Maybe<&2, R.Inst>, c: Maybe<&2, Char>, pc: U32, caps: List<&2, Maybe<&2, U32>>, xs: List<&2, R.Th>) ->
    ScanGood(R.scan.inst(i, c, True{}, pc, caps, xs, None{})):
  match i:
    case Some{R.ISet{neg, set}}:
      scan.char.good(c, neg, set, pc, caps, xs)
    case Some{R.IMatch{}}:
      Unit{}
    case Some{R.IAssert{_}}:
      Unit{}
    case Some{R.ISave{_}}:
      Unit{}
    case Some{R.IJmp{_}}:
      Unit{}
    case Some{R.ISplit{_, _}}:
      Unit{}
    case None{}:
      Unit{}

def scan.step.good(sc: R.Sc, th: R.Th, +prog: R.Trie<R.Inst>, c: Maybe<&2, Char>, ok: ScanGood(sc)) ->
    ScanGood(R.scan.step(sc, th, prog, c, True{})):
  match sc:
    case R.Sc{Nil{}, Some{_}, True{}}:
      Unit{}
    case R.Sc{xs, None{}, False{}}:
      R.Th{+pc, caps} = th
      scan.inst.good(R.trie.at(R.Inst, prog, pc), c, pc, caps, xs)
    case R.Sc{Con{_, _}, Some{_}, True{}}:
      match ok:
    case R.Sc{_, None{}, True{}}:
      match ok:
    case R.Sc{_, Some{_}, False{}}:
      match ok:

def scan.good(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +sc: R.Sc, ok: ScanGood(sc)) ->
    ScanGood(R.scan(xs, prog, c, True{}, sc)):
  match xs:
    case Nil{}:
      ok
    case Con{+h, t}:
      scan.good(t, prog, c, R.scan.step(sc, h, prog, c, True{}), scan.step.good(sc, h, prog, c, ok))

def accepted(m: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Bool:
  Maybe.is_some(&2, List<&2, Maybe<&2, U32>>, m)

def scan.end.good(sc: R.Sc, ok: ScanGood(sc)) -> {R.dt.hit(R.dt.of(sc)) == accepted(R.run.end(sc)) : Bool}:
  match sc:
    case R.Sc{Nil{}, Some{_}, True{}}:
      {==}
    case R.Sc{_, None{}, False{}}:
      {==}
    case R.Sc{Con{_, _}, Some{_}, True{}}:
      match ok:
    case R.Sc{_, None{}, True{}}:
      match ok:
    case R.Sc{_, Some{_}, False{}}:
      match ok:

# A cache-free trace of the shipped capture-free transition, used to
# separate correctness of the transitions from correctness of the cache.
def trace(+s: String, +key: R.Sk, +prog: R.Trie<R.Inst>, +cfuel: Nat) -> Bool:
  match s:
    case SNil{}:
      R.dt.hit(R.dfa.go(prog, cfuel, key, None{}))
    case SCon{+c, +t}:
      +step = R.dfa.go(prog, cfuel, key, Some{c})
      R.dt.hit(step) || trace(t, R.dk.key(D.kind(Some{c}), R.dt.pcs(step)), prog, cfuel)

def run.any(+s: String, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>, +p: U32, st: R.Vm) -> Bool:
  accepted(R.run(1n+String.length(s), s, prog, cfuel, init, None{}, None{}, None{}, True{}, p, st))

def run.done(s: String, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>, +p: U32,
    caps: List<&2, Maybe<&2, U32>>) -> {run.any(s, prog, cfuel, init, p, R.Vm{Nil{}, Some{caps}}) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

def close.empty(fuel: Nat, +prog: R.Trie<R.Inst>, +p: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {R.close(fuel, prog, p, prev, next, R.Cl{Nil{}, R.TTip{}, Nil{}}) == Nil{} : List<&2, R.Th>}:
  match fuel:
    case 0n:
      {==}
    case 1n+_:
      {==}

def seed.unfiltered(xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +next: Maybe<&2, Char>) ->
    {R.seed.skip(xs, m, None{}, next) == False{} : Bool}:
  match xs:
    case Nil{}:
      match m:
        case None{}:
          {==}
        case Some{_}:
          {==}
    case Con{_, _}:
      {==}

def TraceGoal(+s: String, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +p: U32, +prev: Maybe<&2, Char>, +xs: List<&2, R.Th>) -> Data:
  {trace(s, R.dk.key(D.kind(prev), R.vm.pcs(xs)), prog, cfuel) ==
    run.any(s, prog, cfuel, init, p, R.Vm{closed(prog, cfuel, p, prev, String.get(s, 0n), xs, init), None{}}) : Bool}

def trace.next(+sc: R.Sc, +s: String, +prog: R.Trie<R.Inst>, +cfuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +p: U32, +c: Char, ok: ScanGood(sc),
    next: @xs:List<&2, R.Th> -> TraceGoal(s, prog, cfuel, init, p, Some{c}, xs)) ->
    {R.dt.hit(R.dt.of(sc)) || trace(s, R.dk.key(D.kind(Some{c}), R.dt.pcs(R.dt.of(sc))), prog, cfuel) ==
      run.any(s, prog, cfuel, init, p, R.run.close(sc, prog, cfuel, init, None{}, p, Some{c}, String.get(s, 0n))) : Bool}:
  match sc:
    case R.Sc{Nil{}, Some{+caps}, True{}}:
      +cur = String.get(s, 0n)
      %Equal.sym(List<&2, R.Th>, R.close(cfuel, prog, p, Some{c}, cur, R.Cl{Nil{}, R.TTip{}, Nil{}}), Nil{},
          close.empty(cfuel, prog, p, Some{c}, cur)) :
        {True{} == run.any(s, prog, cfuel, init, p, R.Vm{_, Some{caps}}) : Bool}
      Equal.sym(Bool, run.any(s, prog, cfuel, init, p, R.Vm{Nil{}, Some{caps}}), True{},
        run.done(s, prog, cfuel, init, p, caps))
    case R.Sc{+xs, None{}, False{}}:
      +cur = String.get(s, 0n)
      +ys = List.reverse(&2, R.Th, xs)
      %Equal.sym(Bool, R.seed.skip(xs, None{}, None{}, cur), False{}, seed.unfiltered(xs, None{}, cur)) :
        {trace(s, R.dk.key(D.kind(Some{c}), R.vm.pcs(ys)), prog, cfuel) ==
          run.any(s, prog, cfuel, init, p, R.run.seed(_, xs, None{}, prog, cfuel, init, p, Some{c}, cur)) : Bool}
      next(ys)
    case R.Sc{Con{_, _}, Some{_}, True{}}:
      match ok:
    case R.Sc{_, None{}, True{}}:
      match ok:
    case R.Sc{_, Some{_}, False{}}:
      match ok:

def run.cons(+xs: List<&2, R.Th>, +c: Char, +t: String, +prog: R.Trie<R.Inst>, +cfuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +p: U32) ->
    {run.any(SCon{c, t}, prog, cfuel, init, p, R.Vm{xs, None{}}) ==
      run.any(t, prog, cfuel, init, (p + 1 : U32),
        R.run.step(R.Vm{xs, None{}}, prog, cfuel, init, None{}, True{}, (p + 1 : U32), c, String.get(t, 0n))) : Bool}:
  match xs:
    case Nil{}:
      Chr{+x} = c
      +p2 = (p + 1 : U32)
      %Equal.sym(U32, (p2 + 0 : U32), p2, Utf8.add.zero(p2)) :
        {run.any(t, prog, cfuel, init, _, R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, cfuel, init, None{}, _, Some{Chr{x}}, String.get(t, 0n))) ==
          run.any(t, prog, cfuel, init, p2, R.run.step(R.Vm{Nil{}, None{}}, prog, cfuel, init, None{}, True{}, p2, Chr{x}, String.get(t, 0n))) : Bool}
      {==}
    case Con{_, _}:
      {==}

def trace.agrees(+s: String, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>, +p: U32,
    +prev: Maybe<&2, Char>, +xs: List<&2, R.Th>) ->
    TraceGoal(s, prog, cfuel, init, p, prev, xs):
  match s:
    case SNil{}:
      +ready = closed(prog, cfuel, p, prev, None{}, xs, init)
      +init_sc = {R.Sc{Nil{}, None{}, False{}} : R.Sc}
      +sc = R.scan(ready, prog, None{}, True{}, init_sc)
      %Equal.sym(R.Dt, R.dfa.go(prog, cfuel, R.dk.key(D.kind(prev), R.vm.pcs(xs)), None{}), R.dt.of(sc),
          step.agrees(prog, cfuel, p, prev, None{}, xs, init)) :
        {R.dt.hit(_) == accepted(R.run.end(sc)) : Bool}
      scan.end.good(sc, scan.good(ready, prog, None{}, init_sc, Unit{}))
    case SCon{+c, +t}:
      +ready = closed(prog, cfuel, p, prev, Some{c}, xs, init)
      +init_sc = {R.Sc{Nil{}, None{}, False{}} : R.Sc}
      +sc = R.scan(ready, prog, Some{c}, True{}, init_sc)
      +step = R.dfa.go(prog, cfuel, R.dk.key(D.kind(prev), R.vm.pcs(xs)), Some{c})
      +next = String.get(t, 0n)
      +p2 = (p + 1 : U32)
      +result = run.any(t, prog, cfuel, init, p2, R.run.close(sc, prog, cfuel, init, None{}, p2, Some{c}, next))
      %Equal.sym(Bool, run.any(SCon{c, t}, prog, cfuel, init, p, R.Vm{ready, None{}}), result,
          run.cons(ready, c, t, prog, cfuel, init, p)) :
        {R.dt.hit(step) || trace(t, R.dk.key(D.kind(Some{c}), R.dt.pcs(step)), prog, cfuel) == _ : Bool}
      %Equal.sym(R.Dt, step, R.dt.of(sc), step.agrees(prog, cfuel, p, prev, Some{c}, xs, init)) :
        {R.dt.hit(_) || trace(t, R.dk.key(D.kind(Some{c}), R.dt.pcs(_)), prog, cfuel) == result : Bool}
      trace.next(sc, t, prog, cfuel, init, p2, c, scan.good(ready, prog, Some{c}, init_sc, Unit{}),
        ys => trace.agrees(t, prog, cfuel, init, p2, Some{c}, ys))

def trace.pike(+s: String, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    bound: N.lt(String.length(s), L.pow2(32n))) ->
    {trace(s, R.dk.key(0, Nil{}), prog, cfuel) ==
      accepted(R.exec.pike(s, 0, U32.from_nat(String.length(s)), prog, cfuel, init, None{}, None{}, None{}, True{})) : Bool}:
  +st = Aligned.seed.string(s, prog, cfuel, init, None{})
  +m = R.run(1n+String.length(s), s, prog, cfuel, init, None{}, None{}, None{}, True{}, 0, st)
  +r = R.exec.pike(s, 0, U32.from_nat(String.length(s)), prog, cfuel, init, None{}, None{}, None{}, True{})
  %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, r, m, Aligned.run.pike(s, prog, cfuel, init, None{}, True{}, bound)) :
    {trace(s, R.dk.key(0, Nil{}), prog, cfuel) == accepted(_) : Bool}
  trace.agrees(s, prog, cfuel, init, 0, None{}, Nil{})

def NodeTags(node: R.Node) -> Data:
  match node:
    case R.NAssert{k}:
      N.lt(U32.to_nat(k), 4n)
    case R.NCat{a, b}:
      +Sigma<NodeTags(a), _ => NodeTags(b)>
    case R.NAlt{a, b}:
      +Sigma<NodeTags(a), _ => NodeTags(b)>
    case R.NPlus{_, a}:
      NodeTags(a)
    case R.NQuest{_, a}:
      NodeTags(a)
    case R.NGroup{_, a}:
      NodeTags(a)
    case _:
      Unit

def ListTagsWith(+bound: Nat, xs: List<&2, R.Inst>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{h, t}:
      +Sigma<TaggedWith(bound, Some{h}), _ => ListTagsWith(bound, t)>

def ListTags(xs: List<&2, R.Inst>) -> Data:
  ListTagsWith(4n, xs)

def emit.tags(node: R.Node, +pc: U32, +rest: List<&2, R.Inst>, tags: NodeTags(node), tail: ListTags(rest)) ->
    ListTags(R.emit(node, pc, rest)):
  match node:
    case R.NEmpty{}:
      tail
    case R.NSet{_, _}:
      (Unit{}, tail)
    case R.NAssert{_}:
      (tags, tail)
    case R.NCat{+a, +b}:
      (left, right) = tags
      emit.tags(a, pc, R.emit(b, (pc + R.size(a) : U32), rest), left, emit.tags(b, (pc + R.size(a) : U32), rest, right, tail))
    case R.NAlt{+a, +b}:
      (left, right) = tags
      +j = (pc + 1 + R.size(a) : U32)
      +jump = {R.IJmp{(j + 1 + R.size(b) : U32)} : R.Inst}
      (Unit{}, emit.tags(a, (pc + 1 : U32), jump <> R.emit(b, (j + 1 : U32), rest), left,
        (Unit{}, emit.tags(b, (j + 1 : U32), rest, right, tail))))
    case R.NPlus{+g, +a}:
      +out = (pc + 1 + R.size(a) : U32)
      emit.tags(a, pc, R.ISplit{Bool.pick(U32, g, pc, out), Bool.pick(U32, g, out, pc)} <> rest, tags, (Unit{}, tail))
    case R.NQuest{_, +a}:
      (Unit{}, emit.tags(a, (pc + 1 : U32), rest, tags, tail))
    case R.NGroup{+i, a}:
      (Unit{}, emit.tags(a, (pc + 1 : U32), R.ISave{(2 * i + 1 : U32)} <> rest, tags, (Unit{}, tail)))

def put.tags(fuel: Nat, +bound: Nat, +t: R.Trie<R.Inst>, here: Bool, left: Bool, +n: U32, +v: R.Inst,
    h: TagsWith(bound, t), value: TaggedWith(bound, Some{v})) ->
    TagsWith(bound, R.trie.put(R.Inst, fuel, t, here, left, n, v)):
  match fuel:
    case 0n:
      h
    case 1n+ +f:
      match t:
        case R.TTip{}:
          match here:
            case True{}:
              (value, (Unit{}, Unit{}))
            case False{}:
              match left:
                case True{}:
                  +k = U32.shr(n)
                  (Unit{}, (put.tags(f, bound, R.TTip{}, U32.is_eq(k, 1), U32.is_even(k), k, v, Unit{}, value), Unit{}))
                case False{}:
                  +k = U32.shr(n)
                  (Unit{}, (Unit{}, put.tags(f, bound, R.TTip{}, U32.is_eq(k, 1), U32.is_even(k), k, v, Unit{}, value)))
        case R.TNode{_, +lo, +hi}:
          match here:
            case True{}:
              (_, (l, r)) = h
              (value, (l, r))
            case False{}:
              match left:
                case True{}:
                  (x, (l, r)) = h
                  +k = U32.shr(n)
                  (x, (put.tags(f, bound, lo, U32.is_eq(k, 1), U32.is_even(k), k, v, l, value), r))
                case False{}:
                  (x, (l, r)) = h
                  +k = U32.shr(n)
                  (x, (l, put.tags(f, bound, hi, U32.is_eq(k, 1), U32.is_even(k), k, v, r, value)))

def from.tags(+xs: List<&2, R.Inst>, +bound: Nat, +pc: U32, +t: R.Trie<R.Inst>, h: TagsWith(bound, t), values: ListTagsWith(bound, xs)) ->
    TagsWith(bound, R.trie.from(R.Inst, xs, pc, t)):
  match xs:
    case Nil{}:
      h
    case Con{+v, +rest}:
      (head, tail) = values
      +k = (pc + 1 : U32)
      from.tags(rest, bound, k, R.trie.set(R.Inst, t, pc, v),
        put.tags(32n, bound, t, U32.is_eq(k, 1), U32.is_even(k), k, v, h, head), tail)

def program(re: R.Regex) -> R.Trie<R.Inst>:
  R.Regex{prog, _, _, _, _, _, _, _, _, _, _, _, _} = re
  prog

def build.tags(+node: R.Node, groups: U32, tags: NodeTags(node)) -> Tags(program(R.build(node, groups))):
  +rest = {[R.ISave{1}, R.IMatch{}] : List<&2, R.Inst>}
  from.tags(R.ISave{0} <> R.emit(node, 1, rest), 4n, 0, R.TTip{}, Unit{},
    (Unit{}, emit.tags(node, 1, rest, tags, (Unit{}, (Unit{}, Unit{})))))
