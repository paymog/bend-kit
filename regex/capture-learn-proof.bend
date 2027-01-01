import Base
import ./regex.bend as R
import ./capture-close-proof.bend as C
import ./capture-scan-proof.bend as Scan
import ./capture-symbols-proof.bend as Sym
import ./capture-shape-proof.bend as Shape
import ./capture-same-proof.bend as Same
import ./dfa-search-proof.bend as Search
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# Before a scan hits IMatch, it keeps the original best flag. After it
# hits, the new best comes from that thread and the scan stops.
def seen(m: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Bool:
  Maybe.is_some(&2, List<&2, Maybe<&2, U32>>, m)

def Pending(+prior: Bool, sc: R.Sc) -> Data:
  R.Sc{_, m, stop} = sc
  {seen(m) == prior || stop : Bool}

def pending.consume(flag: Bool, +prior: Bool, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>,
    +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, proof: Pending(prior, R.Sc{xs, m, False{}})) ->
    Pending(prior, R.scan.set(flag, pc, cs, xs, m)):
  match flag:
    case False{}:
      proof
    case True{}:
      proof

def pending.hit(any: Bool, prior: Bool, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>) -> Pending(prior, R.scan.hit(any, cs, xs)):
  match any prior:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def pending.inst(i: Maybe<&2, R.Inst>, +prior: Bool, +any: Bool, +x: U32, +pc: U32, +cs: List<&2, Maybe<&2, U32>>,
    +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, proof: Pending(prior, R.Sc{xs, m, False{}})) ->
    Pending(prior, R.scan.inst(i, Some{Chr{x}}, any, pc, cs, xs, m)):
  match i:
    case None{}:
      proof
    case Some{R.IJmp{_}}:
      proof
    case Some{R.ISplit{_, _}}:
      proof
    case Some{R.ISave{_}}:
      proof
    case Some{R.IAssert{_}}:
      proof
    case Some{R.ISet{neg, set}}:
      pending.consume(Bool.xor(neg, R.items.has(set, x)), prior, pc, cs, xs, m, proof)
    case Some{R.IMatch{}}:
      pending.hit(any, prior, cs, xs)

def pending.go(stop: Bool, +prior: Bool, h: R.Th, +prog: R.Trie<R.Inst>, +x: U32, +any: Bool,
    +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, proof: Pending(prior, R.Sc{xs, m, stop})) ->
    Pending(prior, R.scan.go(stop, h, prog, Some{Chr{x}}, any, xs, m)):
  match stop:
    case True{}:
      proof
    case False{}:
      R.Th{+pc, cs} = h
      pending.inst(R.trie.at(R.Inst, prog, pc), prior, any, x, pc, cs, xs, m, proof)

def pending.step(sc: R.Sc, +prior: Bool, +h: R.Th, +prog: R.Trie<R.Inst>, +x: U32, +any: Bool,
    proof: Pending(prior, sc)) -> Pending(prior, R.scan.step(sc, h, prog, Some{Chr{x}}, any)):
  R.Sc{xs, m, stop} = sc
  pending.go(stop, prior, h, prog, x, any, xs, m, proof)

def pending.scan(xs: List<&2, R.Th>, +prior: Bool, +sc: R.Sc, +prog: R.Trie<R.Inst>, +x: U32, +any: Bool,
    proof: Pending(prior, sc)) -> Pending(prior, R.scan(xs, prog, Some{Chr{x}}, any, sc)):
  match xs:
    case Nil{}:
      proof
    case Con{+h, t}:
      pending.scan(t, prior, R.scan.step(sc, h, prog, Some{Chr{x}}, any), prog, x, any, pending.step(sc, prior, h, prog, x, any, proof))

def pending.initial(prior: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Pending(seen(prior), R.Sc{Nil{}, R.sym.best(prior), False{}}):
  match prior:
    case None{}:
      {==}
    case Some{_}:
      {==}

def best.flag(stop: Bool, m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +before: Maybe<&2, List<&2, Maybe<&2, U32>>>, +env: C.Env,
    +limit: Nat, hit: Scan.Winner(limit, stop, m), pending: {seen(m) == seen(before) || stop : Bool}) ->
    {seen(m) == seen(Scan.best(stop, env, m, before)) : Bool}:
  match stop m:
    case False{} +m:
      match before:
        case None{}:
          pending
        case Some{_}:
          pending
    case True{} Some{_}:
      {==}
    case True{} None{}:
      Empty.absurd({seen(None{}) == seen(Scan.best(True{}, env, None{}, before)) : Bool}, hit)

def append(+env: C.Env, xs: List<&2, R.Th>, +tail: List<&2, R.Th>) ->
    {C.threads(env, List.append(&2, R.Th, xs, tail)) == List.append(&2, R.Th, C.threads(env, xs), C.threads(env, tail)) : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +one = C.thread(env, h)
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, rest => one <> rest,
        C.threads(env, List.append(&2, R.Th, t, tail)), List.append(&2, R.Th, C.threads(env, t), C.threads(env, tail)), append(env, t, tail))

def append.valid(+slots: Nat, xs: List<&2, R.Th>, +tail: List<&2, R.Th>, live: C.Ready(slots, xs), ready: C.Ready(slots, tail)) ->
    C.Ready(slots, List.append(&2, R.Th, xs, tail)):
  match xs:
    case Nil{}:
      ready
    case Con{R.Th{_, _}, t}:
      (head, rest) = live
      (head, append.valid(slots, t, tail, rest, ready))

def reverse.valid(+slots: Nat, xs: List<&2, R.Th>, +acc: List<&2, R.Th>, live: C.Ready(slots, xs), ready: C.Ready(slots, acc)) ->
    C.Ready(slots, List.reverse.go(&2, R.Th, xs, acc)):
  match xs:
    case Nil{}:
      ready
    case Con{R.Th{+pc, +cs}, t}:
      (head, rest) = live
      reverse.valid(slots, t, R.Th{pc, cs} <> acc, rest, (head, ready))

def seed.valid(m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +xs: List<&2, R.Th>, ready: C.Ready(slots, xs)) ->
    C.Ready(slots, R.seed(m, xs, R.sym.caps(slots, R.seed.id()))):
  match m:
    case None{}:
      append.valid(slots, xs, [R.Th{0, R.sym.caps(slots, R.seed.id())}], ready, (Shape.fresh(slots, R.seed.id()), Unit{}))
    case Some{_}:
      ready

def seeded(m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) -> List<&2, R.Th>:
  R.seed(m, List.reverse(&2, R.Th, xs), init)

def seed.equal(m: Maybe<&2, List<&2, Maybe<&2, U32>>>, actual: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +slots: Nat, +ths: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +xs: List<&2, R.Th>, flag: {seen(m) == seen(actual) : Bool}) ->
    {C.threads(C.Env{ths, init, pos}, seeded(m, xs, R.sym.caps(slots, R.seed.id()))) ==
      seeded(actual, C.threads(C.Env{ths, init, pos}, xs), init) : List<&2, R.Th>}:
  match m actual:
    case Some{_} Some{_}:
      C.reverse(C.Env{ths, init, pos}, xs, Nil{})
    case Some{_} None{}:
      Empty.absurd({C.threads(C.Env{ths, init, pos}, List.reverse(&2, R.Th, xs)) ==
        seeded(None{}, C.threads(C.Env{ths, init, pos}, xs), init) : List<&2, R.Th>}, B.true_ne_false()(flag))
    case None{} Some{_}:
      Empty.absurd({C.threads(C.Env{ths, init, pos}, seeded(None{}, xs, R.sym.caps(slots, R.seed.id()))) ==
        List.reverse(&2, R.Th, C.threads(C.Env{ths, init, pos}, xs)) : List<&2, R.Th>}, B.false_ne_true()(flag))
    case None{} None{}:
      +env = {C.Env{ths, init, pos} : C.Env}
      +rev = List.reverse(&2, R.Th, xs)
      +seed = {[R.Th{0, R.sym.caps(slots, R.seed.id())}] : List<&2, R.Th>}
      %Equal.sym(List<&2, R.Th>, C.threads(env, List.append(&2, R.Th, rev, seed)),
          List.append(&2, R.Th, C.threads(env, rev), C.threads(env, seed)), append(env, rev, seed)) :
        {_ == seeded(None{}, C.threads(env, xs), init) : List<&2, R.Th>}
      %Equal.sym(List<&2, R.Th>, C.threads(env, rev), List.reverse(&2, R.Th, C.threads(env, xs)), C.reverse(env, xs, Nil{})) :
        {List.append(&2, R.Th, _, C.threads(env, seed)) == seeded(None{}, C.threads(env, xs), init) : List<&2, R.Th>}
      +got = Equal.trans(List<&2, R.Th>, C.threads(env, seed), C.replay(env, seed), [R.Th{0, init}],
        Equal.sym(List<&2, R.Th>, C.replay(env, seed), C.threads(env, seed), C.replay.agrees(env, seed)), Sym.seed(slots, ths, init, pos))
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, tail => List.append(&2, R.Th, List.reverse(&2, R.Th, C.threads(env, xs)), tail),
        C.threads(env, seed), [R.Th{0, init}], got)

def skip.off(items: List<&2, R.Th>, m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +c: U32) ->
    {R.seed.skip(items, m, None{}, Some{Chr{c}}) == False{} : Bool}:
  match items m:
    case Nil{} None{}:
      {==}
    case Nil{} Some{_}:
      {==}
    case Con{_, _} _:
      {==}

def closed(+fuel: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +c: U32, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +items: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) -> List<&2, R.Th>:
  R.close(fuel, prog, pos, Some{Chr{c}}, Some{Chr{c}}, R.Cl{seeded(m, items, init), R.TTip{}, Nil{}})

def close.off(+fuel: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +c: U32, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +items: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) ->
    {R.run.seed(R.seed.skip(items, m, None{}, Some{Chr{c}}), items, m, prog, fuel, init, pos, Some{Chr{c}}, Some{Chr{c}}) ==
      R.Vm{closed(fuel, prog, pos, c, m, items, init), m} : R.Vm}:
  %Equal.sym(Bool, R.seed.skip(items, m, None{}, Some{Chr{c}}), False{}, skip.off(items, m, c)) :
    {R.run.seed(_, items, m, prog, fuel, init, pos, Some{Chr{c}}, Some{Chr{c}}) ==
      R.Vm{closed(fuel, prog, pos, c, m, items, init), m} : R.Vm}
  {==}

def replay.lr(result: R.Lr, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>,
    +next: Maybe<&2, Char>) -> R.Vm:
  R.Lr{hit, ops, _, fresh} = result
  R.replay.vm(fresh, hit, ops, st, init, pos, start, next)

def replay.open(fresh: Bool, +stop: Bool, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +ths: List<&2, R.Th>,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +c: U32, +ops: List<&2, R.Op>) ->
    {R.replay.vm(Bool.not(False{} || stop) && fresh, R.sym.hit(stop, m), ops, R.Vm{ths, None{}}, init, pos, None{}, Some{Chr{c}}) ==
      R.Vm{R.replay(ops, ths, init, pos), R.replay.best(U32.is_eq(R.sym.hit(stop, m), 0), R.sym.hit(stop, m), ths, init, None{})} : R.Vm}:
  match fresh stop:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def replay.raw(prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +stop: Bool, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +out: List<&2, R.Th>, +ths: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +c: U32) ->
    {replay.lr(R.sym.lr(R.sym.hit(stop, m), seen(prior) || stop, R.Vm{out, m}), R.Vm{ths, prior}, init, pos, None{}, Some{Chr{c}}) ==
      R.Vm{R.replay(R.sym.outs(out), ths, init, pos), R.replay.best(U32.is_eq(R.sym.hit(stop, m), 0), R.sym.hit(stop, m), ths, init, prior)} : R.Vm}:
  match prior:
    case None{}:
      replay.open(R.sym.fresh(R.sym.outs(out)), stop, m, ths, init, pos, c, R.sym.outs(out))
    case Some{_}:
      {==}

def replay.inputs(+slots: Nat, +limit: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +pos: U32,
    +ths: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, sc: R.Sc,
    code: C.Code(slots, prog), valid: Scan.Valid(slots, U32.to_nat(limit), sc), pending: Pending(seen(prior), sc)) ->
    {replay.lr(R.sym.close(sc, seen(prior), prog, fuel, slots, c), R.Vm{ths, prior}, init, pos, None{}, Some{Chr{c}}) ==
      R.run.close(Scan.state(C.Env{ths, init, pos}, prior, sc), prog, fuel, init, None{}, pos, Some{Chr{c}}, Some{Chr{c}}) : R.Vm}:
  R.Sc{+xs, +m, +stop} = sc
  (ready, +hit) = valid
  +env = {C.Env{ths, init, pos} : C.Env}
  +cap = R.sym.caps(slots, R.seed.id())
  +actual = Scan.best(stop, env, m, prior)
  +sym = closed(fuel, prog, 0, c, m, xs, cap)
  +cp = {Some{Chr{c}} : Maybe<&2, Char>}
  +symcl = {R.Cl{seeded(m, xs, cap), R.TTip{}, Nil{}} : R.Cl}
  +closed_valid = seed.valid(m, slots, List.reverse(&2, R.Th, xs), reverse.valid(slots, xs, Nil{}, ready, Unit{}))
  +expr = R.run.seed(R.seed.skip(xs, m, None{}, cp), xs, m, prog, fuel, cap, 0, cp, cp)
  %Equal.sym(R.Vm, expr, R.Vm{sym, m}, close.off(fuel, prog, 0, c, m, xs, cap)) :
    {replay.lr(R.sym.lr(R.sym.hit(stop, m), seen(prior) || stop, _), R.Vm{ths, prior}, init, pos, None{}, cp) ==
      R.run.close(R.Sc{C.threads(env, xs), actual, stop}, prog, fuel, init, None{}, pos, cp, cp) : R.Vm}
  %Equal.sym(R.Vm, R.run.close(R.Sc{C.threads(env, xs), actual, stop}, prog, fuel, init, None{}, pos, cp, cp),
      R.Vm{closed(fuel, prog, pos, c, actual, C.threads(env, xs), init), actual},
      close.off(fuel, prog, pos, c, actual, C.threads(env, xs), init)) :
    {replay.lr(R.sym.lr(R.sym.hit(stop, m), seen(prior) || stop, R.Vm{sym, m}), R.Vm{ths, prior}, init, pos, None{}, cp) == _ : R.Vm}
  +r = R.replay(R.sym.outs(sym), ths, init, pos)
  +b = R.replay.best(U32.is_eq(R.sym.hit(stop, m), 0), R.sym.hit(stop, m), ths, init, prior)
  %Equal.sym(R.Vm, replay.lr(R.sym.lr(R.sym.hit(stop, m), seen(prior) || stop, R.Vm{sym, m}), R.Vm{ths, prior}, init, pos, None{}, cp),
      R.Vm{r, b}, replay.raw(prior, stop, m, sym, ths, init, pos, c)) :
    {_ == R.Vm{closed(fuel, prog, pos, c, actual, C.threads(env, xs), init), actual} : R.Vm}
  %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, b, actual, Scan.replay.hit(stop, m, ths, init, pos, prior, limit, hit)) :
    {R.Vm{r, _} == R.Vm{closed(fuel, prog, pos, c, actual, C.threads(env, xs), init), actual} : R.Vm}
  %Equal.sym(List<&2, R.Th>, r, R.close(fuel, prog, pos, cp, cp, C.state(env, symcl)),
      C.replay.close(fuel, env, slots, prog, cp, cp, symcl, code, (closed_valid, Unit{}))) :
    {R.Vm{_, actual} == R.Vm{closed(fuel, prog, pos, c, actual, C.threads(env, xs), init), actual} : R.Vm}
  +source = C.threads(env, seeded(m, xs, cap))
  +target = seeded(actual, C.threads(env, xs), init)
  Equal.cong(List<&2, R.Th>, R.Vm, seeds => R.Vm{R.close(fuel, prog, pos, cp, cp, R.Cl{seeds, R.TTip{}, Nil{}}), actual},
    source, target, seed.equal(m, actual, slots, ths, init, pos, xs, best.flag(stop, m, prior, env, U32.to_nat(limit), hit, pending)))

def vm.count(st: R.Vm) -> Nat:
  R.Vm{ths, _} = st
  Same.count(ths)

def learn.no_skip(st: R.Vm, +slots: Nat, +last: U32, +lastEq: {last == R.seed.id() : U32},
    +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +pos: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    code: C.Code(slots, prog), +fit: N.le(vm.count(st), U32.to_nat(last))) ->
    {replay.lr(R.learn(st, c, prog, fuel, slots, any), st, init, pos, None{}, Some{Chr{c}}) ==
      R.run.step(st, prog, fuel, init, None{}, any, pos, Chr{c}, Some{Chr{c}}) : R.Vm}:
  R.Vm{+ths, +prior} = st
  +cp = {Some{Chr{c}} : Maybe<&2, Char>}
  +start = {R.Sc{Nil{}, R.sym.best(prior), False{}} : R.Sc}
  +base = R.sym.ths(ths, slots, 0)
  +sc = R.scan(base, prog, cp, any, start)
  +vm = {R.Vm{ths, prior} : R.Vm}
  +env = {C.Env{ths, init, pos} : C.Env}
  %Scan.learned(ths, slots, last, lastEq, prog, c, any, init, pos, prior, fit) :
    {replay.lr(R.sym.close(sc, seen(prior), prog, fuel, slots, c), vm, init, pos, None{}, cp) ==
      R.run.close(_, prog, fuel, init, None{}, pos, cp, cp) : R.Vm}
  replay.inputs(slots, last, prog, fuel, c, pos, ths, init, prior, sc, code, Scan.learned.valid(ths, slots, last, prog, c, any, prior, fit),
    pending.scan(base, seen(prior), start, prog, c, any, pending.initial(prior)))

def skip.safe(items: List<&2, R.Th>, m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +next: Maybe<&2, Char>, good: {R.seed.skip(Nil{}, None{}, start, next) == False{} : Bool}) ->
    {R.seed.skip(items, m, start, next) == False{} : Bool}:
  match items m:
    case Nil{} None{}:
      good
    case Nil{} Some{_}:
      {==}
    case Con{_, _} _:
      {==}

def replay.same(+lr: R.Lr, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>,
    +c: U32, +d: U32, good: {R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == False{} : Bool}) ->
    {replay.lr(lr, st, init, pos, start, Some{Chr{d}}) == replay.lr(lr, st, init, pos, None{}, Some{Chr{c}}) : R.Vm}:
  match lr:
    case R.Lr{hit, outs, _, False{}}:
      R.Vm{_, _} = st
      {==}
    case R.Lr{_, +outs, _, True{}}:
      R.Vm{+ths, _} = st
      Equal.cong(Bool, R.Vm, skip => R.replay.fresh(skip, outs, ths, init, pos),
        R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}), False{}, good)

def concrete.context(sc: R.Sc, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +pos: U32, +c: U32, +d: U32, +start: Maybe<&2, List<&2, R.Inst>>,
    good: {R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == False{} : Bool}, tags: Search.ContextTags(False{}, prog)) ->
    {R.run.close(sc, prog, fuel, init, None{}, pos, Some{Chr{c}}, Some{Chr{c}}) ==
      R.run.close(sc, prog, fuel, init, start, pos, Some{Chr{c}}, Some{Chr{d}}) : R.Vm}:
  R.Sc{+xs, +m, _} = sc
  +p = {Some{Chr{c}} : Maybe<&2, Char>}
  +q = {Some{Chr{d}} : Maybe<&2, Char>}
  +seeds = {R.Cl{seeded(m, xs, init), R.TTip{}, Nil{}} : R.Cl}
  %Equal.sym(R.Vm, R.run.seed(R.seed.skip(xs, m, None{}, p), xs, m, prog, fuel, init, pos, p, p),
      R.Vm{closed(fuel, prog, pos, c, m, xs, init), m}, close.off(fuel, prog, pos, c, m, xs, init)) :
    {_ == R.run.seed(R.seed.skip(xs, m, start, q), xs, m, prog, fuel, init, pos, p, q) : R.Vm}
  %Equal.sym(Bool, R.seed.skip(xs, m, start, q), False{}, skip.safe(xs, m, start, q, good)) :
    {R.Vm{closed(fuel, prog, pos, c, m, xs, init), m} == R.run.seed(_, xs, m, prog, fuel, init, pos, p, q) : R.Vm}
  Equal.cong(List<&2, R.Th>, R.Vm, ths => R.Vm{ths, m}, R.close(fuel, prog, pos, p, p, seeds), R.close(fuel, prog, pos, p, q, seeds),
    Search.close.with(fuel, False{}, prog, pos, p, p, p, q, seeds, tags, {==}, {==}))

# On interior text the dummy next character is interchangeable with the
# real next character for start/end-only programs. A passing seed check
# means neither replay nor the direct Pike step prunes at this position.
def learn.step(st: R.Vm, +slots: Nat, +last: U32, +lastEq: {last == R.seed.id() : U32}, +prog: R.Trie<R.Inst>,
    +fuel: Nat, +c: U32, +d: U32, +pos: U32, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool,
    code: C.Code(slots, prog), fit: N.le(vm.count(st), U32.to_nat(last)), tags: Search.ContextTags(False{}, prog),
    +good: {R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == False{} : Bool}) ->
    {replay.lr(R.learn(st, c, prog, fuel, slots, any), st, init, pos, start, Some{Chr{d}}) ==
      R.run.step(st, prog, fuel, init, start, any, pos, Chr{c}, Some{Chr{d}}) : R.Vm}:
  R.Vm{+ths, +m} = st
  +vm = {R.Vm{ths, m} : R.Vm}
  +lr = R.learn(vm, c, prog, fuel, slots, any)
  +p = {Some{Chr{c}} : Maybe<&2, Char>}
  +q = {Some{Chr{d}} : Maybe<&2, Char>}
  %Equal.sym(R.Vm, replay.lr(lr, vm, init, pos, start, q), replay.lr(lr, vm, init, pos, None{}, p),
      replay.same(lr, vm, init, pos, start, c, d, good)) :
    {_ == R.run.step(vm, prog, fuel, init, start, any, pos, Chr{c}, q) : R.Vm}
  %Equal.sym(R.Vm, replay.lr(lr, vm, init, pos, None{}, p), R.run.step(vm, prog, fuel, init, None{}, any, pos, Chr{c}, p),
      learn.no_skip(vm, slots, last, lastEq, prog, fuel, c, pos, init, any, code, fit)) :
    {_ == R.run.step(vm, prog, fuel, init, start, any, pos, Chr{c}, q) : R.Vm}
  concrete.context(R.scan(ths, prog, p, any, R.Sc{Nil{}, m, False{}}), prog, fuel, init, pos, c, d, start, good, tags)

def symbolic(pcs: List<&2, U32>, +slots: Nat, +i: U32) -> List<&2, R.Th>:
  match pcs:
    case Nil{}:
      Nil{}
    case Con{pc, t}:
      R.Th{pc, R.sym.caps(slots, i)} <> symbolic(t, slots, (i + 1 : U32))

def symbolic.key(xs: List<&2, R.Th>, +slots: Nat, +i: U32) ->
    {R.sym.ths(xs, slots, i) == symbolic(R.vm.pcs(xs), slots, i) : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{pc, _}, +t}:
      +h = {R.Th{pc, R.sym.caps(slots, i)} : R.Th}
      +j = (i + 1 : U32)
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, rest => h <> rest, R.sym.ths(t, slots, j),
        symbolic(R.vm.pcs(t), slots, j), symbolic.key(t, slots, j))

def best.mark(done: Bool) -> Maybe<&2, List<&2, Maybe<&2, U32>>>:
  match done:
    case False{}:
      None{}
    case True{}:
      Some{Nil{}}

def best.key(m: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> {R.sym.best(m) == best.mark(seen(m)) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def from.key(sk: R.Sk, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +any: Bool) -> R.Lr:
  R.Sk{pcs, +done} = sk
  R.sym.close(R.scan(symbolic(pcs, slots, 0), prog, Some{Chr{c}}, any, R.Sc{Nil{}, best.mark(done), False{}}), done, prog, fuel, slots, c)

# The transition cache may reuse a learned operation list for all real
# capture values that have the same ordered PC list and done bit.
def learn.key(st: R.Vm, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +any: Bool) ->
    {R.learn(st, c, prog, fuel, slots, any) == from.key(R.vm.key(st), c, prog, fuel, slots, any) : R.Lr}:
  R.Vm{+ths, +m} = st
  %symbolic.key(ths, slots, 0) :
    {R.learn(R.Vm{ths, m}, c, prog, fuel, slots, any) ==
      R.sym.close(R.scan(_, prog, Some{Chr{c}}, any, R.Sc{Nil{}, best.mark(seen(m)), False{}}), seen(m), prog, fuel, slots, c) : R.Lr}
  %best.key(m) :
    {R.learn(R.Vm{ths, m}, c, prog, fuel, slots, any) ==
      R.sym.close(R.scan(R.sym.ths(ths, slots, 0), prog, Some{Chr{c}}, any, R.Sc{Nil{}, _, False{}}), seen(m), prog, fuel, slots, c) : R.Lr}
  {==}

def key(lr: R.Lr) -> R.Sk:
  R.Lr{_, _, k, _} = lr
  k

def replay.pcs(xs: List<&2, R.Th>, +ths: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32) ->
    {R.vm.pcs(R.replay(R.sym.outs(xs), ths, init, pos)) == R.vm.pcs(xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+pc, _}, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, rest => pc <> rest, R.vm.pcs(R.replay(R.sym.outs(t), ths, init, pos)), R.vm.pcs(t), replay.pcs(t, ths, init, pos))

def key.inputs(+limit: U32, +slots: Nat, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +pos: U32, +ths: List<&2, R.Th>,
    +init: List<&2, Maybe<&2, U32>>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, sc: R.Sc,
    valid: Scan.Valid(slots, U32.to_nat(limit), sc), +pending: Pending(seen(prior), sc)) ->
    {R.vm.key(replay.lr(R.sym.close(sc, seen(prior), prog, fuel, slots, c), R.Vm{ths, prior}, init, pos, None{}, Some{Chr{c}})) ==
      key(R.sym.close(sc, seen(prior), prog, fuel, slots, c)) : R.Sk}:
  R.Sc{+xs, +m, +stop} = sc
  (_, +winner) = valid
  +cap = R.sym.caps(slots, R.seed.id())
  +done = seen(prior) || stop
  +cp = {Some{Chr{c}} : Maybe<&2, Char>}
  +vm = {R.Vm{ths, prior} : R.Vm}
  +out = closed(fuel, prog, 0, c, m, xs, cap)
  +h = R.sym.hit(stop, m)
  +env = {C.Env{ths, init, pos} : C.Env}
  %Equal.sym(R.Vm, R.run.seed(R.seed.skip(xs, m, None{}, cp), xs, m, prog, fuel, cap, 0, cp, cp),
      R.Vm{out, m}, close.off(fuel, prog, 0, c, m, xs, cap)) :
    {R.vm.key(replay.lr(R.sym.lr(h, done, _), vm, init, pos, None{}, cp)) == key(R.sym.lr(h, done, _)) : R.Sk}
  +r = R.replay(R.sym.outs(out), ths, init, pos)
  +b = R.replay.best(U32.is_eq(h, 0), h, ths, init, prior)
  %Equal.sym(R.Vm, replay.lr(R.sym.lr(h, done, R.Vm{out, m}), vm, init, pos, None{}, cp), R.Vm{r, b},
      replay.raw(prior, stop, m, out, ths, init, pos, c)) :
    {R.vm.key(_) == R.Sk{R.vm.pcs(out), done} : R.Sk}
  %Equal.sym(List<&2, U32>, R.vm.pcs(r), R.vm.pcs(out), replay.pcs(out, ths, init, pos)) :
    {R.Sk{_, seen(b)} == R.Sk{R.vm.pcs(out), done} : R.Sk}
  +actual = Scan.best(stop, env, m, prior)
  %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, b, actual, Scan.replay.hit(stop, m, ths, init, pos, prior, limit, winner)) :
    {R.Sk{R.vm.pcs(out), seen(_)} == R.Sk{R.vm.pcs(out), done} : R.Sk}
  +ok = Equal.trans(Bool, seen(actual), seen(m), done, Equal.sym(Bool, seen(m), seen(actual),
    best.flag(stop, m, prior, env, U32.to_nat(limit), winner, pending)), pending)
  Equal.cong(Bool, R.Sk, b2 => R.Sk{R.vm.pcs(out), b2}, seen(actual), done, ok)

def step.key(st: R.Vm, +slots: Nat, +last: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +d: U32, +pos: U32,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, fit: N.le(vm.count(st), U32.to_nat(last)),
    good: {R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == False{} : Bool}) ->
    {R.vm.key(replay.lr(R.learn(st, c, prog, fuel, slots, any), st, init, pos, start, Some{Chr{d}})) ==
      key(R.learn(st, c, prog, fuel, slots, any)) : R.Sk}:
  R.Vm{+ths, +prior} = st
  +vm = {R.Vm{ths, prior} : R.Vm}
  +lr = R.learn(vm, c, prog, fuel, slots, any)
  %Equal.sym(R.Vm, replay.lr(lr, vm, init, pos, start, Some{Chr{d}}), replay.lr(lr, vm, init, pos, None{}, Some{Chr{c}}),
      replay.same(lr, vm, init, pos, start, c, d, good)) :
    {R.vm.key(_) == key(lr) : R.Sk}
  +initial = {R.Sc{Nil{}, R.sym.best(prior), False{}} : R.Sc}
  +base = R.sym.ths(ths, slots, 0)
  key.inputs(last, slots, prog, fuel, c, pos, ths, init, prior, R.scan(base, prog, Some{Chr{c}}, any, initial),
    Scan.learned.valid(ths, slots, last, prog, c, any, prior, fit), pending.scan(base, seen(prior), initial, prog, c, any, pending.initial(prior)))
