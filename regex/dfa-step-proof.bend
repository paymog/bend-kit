import Base
import ./regex.bend as R

def erase(th: R.Th) -> R.Th:
  R.Th{pc, _} = th
  R.Th{pc, Nil{}}

def threads(xs: List<&2, R.Th>) -> List<&2, R.Th>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      erase(h) <> threads(t)

def reverse.go(+xs: List<&2, R.Th>, +acc: List<&2, R.Th>) -> {threads(List.reverse.go(&2, R.Th, xs, acc)) == List.reverse.go(&2, R.Th, threads(xs), threads(acc)) : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{pc, caps}, t}:
      reverse.go(t, R.Th{pc, caps} <> acc)

def reverse(+xs: List<&2, R.Th>) -> {threads(List.reverse(&2, R.Th, xs)) == List.reverse(&2, R.Th, threads(xs)) : List<&2, R.Th>}:
  reverse.go(xs, Nil{})

def state(cl: R.Cl) -> R.Cl:
  R.Cl{xs, seen, out} = cl
  R.Cl{threads(xs), seen, threads(out)}

def close.assert(ok: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>) ->
    {state(R.close.assert(ok, pc, caps, stack, seen, out)) == R.close.assert(ok, pc, Nil{}, threads(stack), seen, threads(out)) : R.Cl}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def close.inst(+ins: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    +pos: U32, +pos2: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {state(R.close.inst(ins, pc, caps, stack, seen, out, pos, prev, next)) == R.close.inst(ins, pc, Nil{}, threads(stack), seen, threads(out), pos2, prev, next) : R.Cl}:
  match ins:
    case None{}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.IAssert{k}}:
      close.assert(R.assert.ok(k, prev, next), pc, caps, stack, seen, out)
    case Some{R.ISet{_, _}}:
      {==}
    case Some{R.IMatch{}}:
      {==}

def close.seen(hit: Bool, +prog: R.Trie<R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    +pos: U32, +pos2: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {state(R.close.seen(hit, prog, pc, caps, stack, seen, out, pos, prev, next)) == R.close.seen(hit, prog, pc, Nil{}, threads(stack), seen, threads(out), pos2, prev, next) : R.Cl}:
  match hit:
    case True{}:
      {==}
    case False{}:
      close.inst(R.trie.at(R.Inst, prog, pc), pc, caps, stack, R.trie.set(Unit, seen, pc, Unit{}), out, pos, pos2, prev, next)

def close.step(+th: R.Th, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +prog: R.Trie<R.Inst>,
    +pos: U32, +pos2: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {state(R.close.step(th, stack, seen, out, prog, pos, prev, next)) == R.close.step(erase(th), threads(stack), seen, threads(out), prog, pos2, prev, next) : R.Cl}:
  match th:
    case R.Th{+pc, caps}:
      close.seen(Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, pc)), prog, pc, caps, stack, seen, out, pos, pos2, prev, next)

def close(f: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +pos2: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +cl: R.Cl) ->
    {threads(R.close(f, prog, pos, prev, next, cl)) == R.close(f, prog, pos2, prev, next, state(cl)) : List<&2, R.Th>}:
  match f:
    case 0n:
      R.Cl{_, _, out} = cl
      reverse(out)
    case 1n+ +k:
      match cl:
        case R.Cl{Nil{}, _, out}:
          reverse(out)
        case R.Cl{Con{+h, +t}, +seen, +out}:
          %close.step(h, t, seen, out, prog, pos, pos2, prev, next) :
            {threads(R.close(k, prog, pos, prev, next, R.close.step(h, t, seen, out, prog, pos, prev, next))) ==
              R.close(k, prog, pos2, prev, next, _) : List<&2, R.Th>}
          close(k, prog, pos, pos2, prev, next, R.close.step(h, t, seen, out, prog, pos, prev, next))

def best(m: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Maybe<&2, List<&2, Maybe<&2, U32>>>:
  match m:
    case None{}:
      None{}
    case Some{_}:
      Some{Nil{}}

def scan.state(s: R.Sc) -> R.Sc:
  R.Sc{xs, m, done} = s
  R.Sc{threads(xs), best(m), done}

def scan.set(hit: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {scan.state(R.scan.set(hit, pc, caps, xs, m)) == R.scan.set(hit, pc, Nil{}, threads(xs), best(m)) : R.Sc}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def scan.char(+c: Maybe<&2, Char>, +neg: Bool, +set: List<&2, R.Item>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {scan.state(R.scan.char(c, neg, set, pc, caps, xs, m)) == R.scan.char(c, neg, set, pc, Nil{}, threads(xs), best(m)) : R.Sc}:
  match c:
    case None{}:
      {==}
    case Some{Chr{x}}:
      scan.set(Bool.xor(neg, R.items.has(set, x)), pc, caps, xs, m)

def scan.hit(any: Bool, +caps: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>) ->
    {scan.state(R.scan.hit(any, caps, xs)) == R.scan.hit(any, Nil{}, threads(xs)) : R.Sc}:
  match any:
    case True{}:
      {==}
    case False{}:
      {==}

def scan.inst(+i: Maybe<&2, R.Inst>, +c: Maybe<&2, Char>, +any: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>,
    +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {scan.state(R.scan.inst(i, c, any, pc, caps, xs, m)) == R.scan.inst(i, c, any, pc, Nil{}, threads(xs), best(m)) : R.Sc}:
  match i:
    case Some{R.IMatch{}}:
      scan.hit(any, caps, xs)
    case Some{R.ISet{neg, set}}:
      scan.char(c, neg, set, pc, caps, xs, m)
    case None{}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.IAssert{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.IJmp{_}}:
      {==}

def scan.go(stop: Bool, +th: R.Th, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +any: Bool, +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {scan.state(R.scan.go(stop, th, prog, c, any, xs, m)) == R.scan.go(stop, erase(th), prog, c, any, threads(xs), best(m)) : R.Sc}:
  match stop:
    case True{}:
      {==}
    case False{}:
      R.Th{+pc, caps} = th
      scan.inst(R.trie.at(R.Inst, prog, pc), c, any, pc, caps, xs, m)

def scan.step(+s: R.Sc, +th: R.Th, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +any: Bool) ->
    {scan.state(R.scan.step(s, th, prog, c, any)) == R.scan.step(scan.state(s), erase(th), prog, c, any) : R.Sc}:
  R.Sc{xs, m, done} = s
  scan.go(done, th, prog, c, any, xs, m)

def scan(+xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +any: Bool, +sc: R.Sc) ->
    {scan.state(R.scan(xs, prog, c, any, sc)) == R.scan(threads(xs), prog, c, any, scan.state(sc)) : R.Sc}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %scan.step(sc, h, prog, c, any) :
        {scan.state(R.scan(t, prog, c, any, R.scan.step(sc, h, prog, c, any))) == R.scan(threads(t), prog, c, any, _) : R.Sc}
      scan(t, prog, c, any, R.scan.step(sc, h, prog, c, any))

def pcs(+xs: List<&2, R.Th>) -> {R.vm.pcs(threads(xs)) == R.vm.pcs(xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+pc, _}, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, ys => pc <> ys, R.vm.pcs(threads(t)), R.vm.pcs(t), pcs(t))

def dt(+s: R.Sc) -> {R.dt.of(scan.state(s)) == R.dt.of(s) : R.Dt}:
  R.Sc{+xs, m, +stop} = s
  %reverse(xs) : {R.Dt{R.vm.pcs(_), stop} == R.Dt{R.vm.pcs(List.reverse(&2, R.Th, xs)), stop} : R.Dt}
  Equal.cong(List<&2, U32>, R.Dt, ys => R.Dt{ys, stop}, R.vm.pcs(threads(List.reverse(&2, R.Th, xs))), R.vm.pcs(List.reverse(&2, R.Th, xs)), pcs(List.reverse(&2, R.Th, xs)))

def seed(+xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) ->
    {R.dk.ths(R.vm.pcs(xs)) == threads(R.seed(None{}, xs, init)) : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+pc, _}, +t}:
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, ys => R.Th{pc, Nil{}} <> ys, R.dk.ths(R.vm.pcs(t)), threads(R.seed(None{}, t, init)), seed(t, init))

def close.seeded(+prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +kind: U32, +c: Maybe<&2, Char>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) -> List<&2, R.Th>:
  R.close(fuel, prog, pos, R.dk.prev(kind), c, R.Cl{R.seed(None{}, xs, init), R.TTip{}, Nil{}})

def step.pike(+prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +kind: U32, +c: Maybe<&2, Char>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) -> R.Sc:
  R.scan(close.seeded(prog, fuel, pos, kind, c, xs, init), prog, c, True{}, R.Sc{Nil{}, None{}, False{}})

# From the same frontier and assertion context, captureless DFA stepping
# has exactly the Pike step's next PCs and acceptance bit.
def step.agrees(+prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +kind: U32, +c: Maybe<&2, Char>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) ->
    {R.dfa.go(prog, fuel, R.dk.key(kind, R.vm.pcs(xs)), c) == R.dt.of(step.pike(prog, fuel, pos, kind, c, xs, init)) : R.Dt}:
  +prev = R.dk.prev(kind)
  +th = R.seed(None{}, xs, init)
  +ready = close.seeded(prog, fuel, pos, kind, c, xs, init)
  +sc = {R.Sc{Nil{}, None{}, False{}} : R.Sc}
  +done = step.pike(prog, fuel, pos, kind, c, xs, init)
  %Equal.sym(List<&2, R.Th>, R.dk.ths(R.vm.pcs(xs)), threads(th), seed(xs, init)) :
    {R.dt.of(R.scan(R.close(fuel, prog, 0, prev, c, R.Cl{_, R.TTip{}, Nil{}}), prog, c, True{}, sc)) == R.dt.of(done) : R.Dt}
  %close(fuel, prog, pos, 0, prev, c, R.Cl{th, R.TTip{}, Nil{}}) :
    {R.dt.of(R.scan(_, prog, c, True{}, sc)) == R.dt.of(done) : R.Dt}
  %scan(ready, prog, c, True{}, sc) : {R.dt.of(_) == R.dt.of(done) : R.Dt}
  dt(done)

def kind(p: Maybe<&2, Char>) -> U32:
  match p:
    case None{}:
      0
    case Some{Chr{c}}:
      R.dk.of(True{}, c)

def context(+p: Maybe<&2, Char>, +q: Maybe<&2, Char>) -> Data:
  +Sigma<{Maybe.is_none(&2, Char, p) == Maybe.is_none(&2, Char, q) : Bool}, _ => {R.word(p) == R.word(q) : Bool}>

def context.char(word: Bool, +c: U32, eq: {R.is_word(c) == word : Bool}) ->
    context(Some{Chr{c}}, R.dk.prev(Bool.pick(U32, word, 2, 1))):
  match word:
    case True{}:
      ({==}, eq)
    case False{}:
      ({==}, eq)

def normalized(+p: Maybe<&2, Char>) -> context(p, R.dk.prev(kind(p))):
  match p:
    case None{}:
      ({==}, {==})
    case Some{Chr{+c}}:
      context.char(R.is_word(c), c, {==})

type Assertion is Data:
  Begin{}
  End{}
  Boundary{}
  NonBoundary{}

def assertion(k: Assertion) -> U32:
  match k:
    case Begin{}:
      0
    case End{}:
      1
    case Boundary{}:
      2
    case NonBoundary{}:
      3

def assert.context(k: Assertion, +p: Maybe<&2, Char>, +q: Maybe<&2, Char>, +c: Maybe<&2, Char>, eq: context(p, q)) ->
    {R.assert.ok(assertion(k), p, c) == R.assert.ok(assertion(k), q, c) : Bool}:
  match k:
    case Begin{}:
      (first, word) = eq
      first
    case End{}:
      {==}
    case Boundary{}:
      (first, word) = eq
      Equal.cong(Bool, Bool, w => Bool.xor(w, R.word(c)), R.word(p), R.word(q), word)
    case NonBoundary{}:
      (first, word) = eq
      Equal.cong(Bool, Bool, w => Bool.not(Bool.xor(w, R.word(c))), R.word(p), R.word(q), word)

def vm.state(s: R.Vm) -> R.Vm:
  R.Vm{xs, m} = s
  R.Vm{threads(xs), best(m)}

def append.seed(+xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) ->
    {threads(List.append(&2, R.Th, xs, [R.Th{0, init}])) == List.append(&2, R.Th, threads(xs), [R.Th{0, Nil{}}]) : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+pc, _}, +t}:
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, ys => R.Th{pc, Nil{}} <> ys, threads(List.append(&2, R.Th, t, [R.Th{0, init}])), List.append(&2, R.Th, threads(t), [R.Th{0, Nil{}}]), append.seed(t, init))

def seed.erase(+m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) ->
    {threads(R.seed(m, xs, init)) == R.seed(best(m), threads(xs), Nil{}) : List<&2, R.Th>}:
  match m:
    case None{}:
      append.seed(xs, init)
    case Some{_}:
      {==}

def seed.skip(+xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>) ->
    {R.seed.skip(xs, m, start, next) == R.seed.skip(threads(xs), best(m), start, next) : Bool}:
  match xs:
    case Con{_, _}:
      {==}
    case Nil{}:
      match m:
        case None{}:
          {==}
        case Some{_}:
          {==}

def run.seed(skip: Bool, +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +prog: R.Trie<R.Inst>,
    +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {vm.state(R.run.seed(skip, xs, m, prog, fuel, init, pos, prev, next)) ==
      R.run.seed(skip, threads(xs), best(m), prog, fuel, Nil{}, pos, prev, next) : R.Vm}:
  match skip:
    case True{}:
      {==}
    case False{}:
      +rev = List.reverse(&2, R.Th, xs)
      +st = {R.Cl{R.seed(m, rev, init), R.TTip{}, Nil{}} : R.Cl}
      %reverse(xs) :
        {vm.state(R.run.seed(False{}, xs, m, prog, fuel, init, pos, prev, next)) ==
          R.Vm{R.close(fuel, prog, pos, prev, next, R.Cl{R.seed(best(m), _, Nil{}), R.TTip{}, Nil{}}), best(m)} : R.Vm}
      %seed.erase(m, rev, init) :
        {vm.state(R.run.seed(False{}, xs, m, prog, fuel, init, pos, prev, next)) ==
          R.Vm{R.close(fuel, prog, pos, prev, next, R.Cl{_, R.TTip{}, Nil{}}), best(m)} : R.Vm}
      Equal.cong(List<&2, R.Th>, R.Vm, ys => R.Vm{ys, best(m)}, threads(R.close(fuel, prog, pos, prev, next, st)), R.close(fuel, prog, pos, prev, next, state(st)), close(fuel, prog, pos, pos, prev, next, st))

def run.close(+sc: R.Sc, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {vm.state(R.run.close(sc, prog, fuel, init, start, pos, prev, next)) ==
      R.run.close(scan.state(sc), prog, fuel, Nil{}, start, pos, prev, next) : R.Vm}:
  R.Sc{+xs, +m, stop} = sc
  %seed.skip(xs, m, start, next) :
    {vm.state(R.run.close(R.Sc{xs, m, stop}, prog, fuel, init, start, pos, prev, next)) ==
      R.run.seed(_, threads(xs), best(m), prog, fuel, Nil{}, pos, prev, next) : R.Vm}
  run.seed(R.seed.skip(xs, m, start, next), xs, m, prog, fuel, init, pos, prev, next)

def run.step(+st: R.Vm, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, +pos: U32, +c: Char, +next: Maybe<&2, Char>) ->
    {vm.state(R.run.step(st, prog, fuel, init, start, any, pos, c, next)) ==
      R.run.step(vm.state(st), prog, fuel, Nil{}, start, any, pos, c, next) : R.Vm}:
  R.Vm{+xs, +m} = st
  +sc = {R.Sc{Nil{}, m, False{}} : R.Sc}
  %scan(xs, prog, Some{c}, any, sc) :
    {vm.state(R.run.step(R.Vm{xs, m}, prog, fuel, init, start, any, pos, c, next)) ==
      R.run.close(_, prog, fuel, Nil{}, start, pos, Some{c}, next) : R.Vm}
  run.close(R.scan(xs, prog, Some{c}, any, sc), prog, fuel, init, start, pos, Some{c}, next)

def run.end(+sc: R.Sc) -> {best(R.run.end(sc)) == R.run.end(scan.state(sc)) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  R.Sc{_, _, _} = sc
  {==}

# Capture erasure commutes with the entire Pike loop, including idle skips.
def run(fuel: Nat, +s: String, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +any: Bool, +pos: U32, +st: R.Vm) ->
    {best(R.run(fuel, s, prog, cfuel, init, start, lead, asc, any, pos, st)) ==
      R.run(fuel, s, prog, cfuel, Nil{}, start, lead, asc, any, pos, vm.state(st)) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match fuel:
    case 0n:
      {==}
    case 1n+ +f:
      match s:
        case SNil{}:
          R.Vm{+xs, +m} = st
          +sc = {R.Sc{Nil{}, m, False{}} : R.Sc}
          %scan(xs, prog, None{}, any, sc) :
            {best(R.run(1n+f, SNil{}, prog, cfuel, init, start, lead, asc, any, pos, R.Vm{xs, m})) == R.run.end(_) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
          run.end(R.scan(xs, prog, None{}, any, sc))
        case SCon{+c, +t}:
          match st:
            case R.Vm{Nil{}, Some{_}}:
              {==}
            case R.Vm{Nil{}, None{}}:
              +ps = R.skip.lead(lead, asc, t, c)
              +r = R.str.drop(U32.to_nat(R.Pass.n(ps)), t)
              +p = ((pos + 1 : U32) + R.Pass.n(ps) : U32)
              +sc = {R.Sc{Nil{}, None{}, False{}} : R.Sc}
              +prev = {Some{Chr{R.Pass.prev(ps)}} : Maybe<&2, Char>}
              +next = String.get(r, 0n)
              %run.close(sc, prog, cfuel, init, start, p, prev, next) :
                {best(R.run(1n+f, SCon{c, t}, prog, cfuel, init, start, lead, asc, any, pos, R.Vm{Nil{}, None{}})) ==
                  R.run(f, r, prog, cfuel, Nil{}, start, lead, asc, any, p, _) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
              run(f, r, prog, cfuel, init, start, lead, asc, any, p, R.run.close(sc, prog, cfuel, init, start, p, prev, next))
            case R.Vm{Con{+h, +xs}, +m}:
              +p = (pos + 1 : U32)
              +next = String.get(t, 0n)
              +s0 = {R.Vm{Con{h, xs}, m} : R.Vm}
              %run.step(s0, prog, cfuel, init, start, any, p, c, next) :
                {best(R.run(1n+f, SCon{c, t}, prog, cfuel, init, start, lead, asc, any, pos, s0)) ==
                  R.run(f, t, prog, cfuel, Nil{}, start, lead, asc, any, p, _) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
              run(f, t, prog, cfuel, init, start, lead, asc, any, p, R.run.step(s0, prog, cfuel, init, start, any, p, c, next))

def exec.pike(+s: String, +p: U32, +total: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +any: Bool) ->
    {best(R.exec.pike(s, p, total, prog, cfuel, init, start, lead, asc, any)) ==
      R.exec.pike(s, p, total, prog, cfuel, Nil{}, start, lead, asc, any) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  +r = R.str.drop(U32.to_nat(p), s)
  +fuel = Nat.add(U32.to_nat((total - p : U32)), 1n)
  +prev = R.str.prev.if(U32.is_eq(p, 0), p, s)
  +next = String.get(r, 0n)
  +sc = {R.Sc{Nil{}, None{}, False{}} : R.Sc}
  %run.close(sc, prog, cfuel, init, start, p, prev, next) :
    {best(R.exec.pike(s, p, total, prog, cfuel, init, start, lead, asc, any)) ==
      R.run(fuel, r, prog, cfuel, Nil{}, start, lead, asc, any, p, _) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  run(fuel, r, prog, cfuel, init, start, lead, asc, any, p, R.run.close(sc, prog, cfuel, init, start, p, prev, next))

def exec.dr(d: R.Dr, +any: Bool, +s: String, +total: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>) ->
    {best(R.exec.dr(d, any, s, total, prog, cfuel, init, start, lead, asc)) ==
      R.exec.dr(d, any, s, total, prog, cfuel, Nil{}, start, lead, asc) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match d:
    case R.DNo{}:
      {==}
    case R.DHit{p}:
      match any:
        case True{}:
          {==}
        case False{}:
          exec.pike(s, p, total, prog, cfuel, init, start, lead, asc, False{})
    case R.DFull{p}:
      exec.pike(s, p, total, prog, cfuel, init, start, lead, asc, any)
