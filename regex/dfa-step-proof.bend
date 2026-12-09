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
    +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {state(R.close.inst(ins, pc, caps, stack, seen, out, pos, prev, next)) == R.close.inst(ins, pc, Nil{}, threads(stack), seen, threads(out), 0, prev, next) : R.Cl}:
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
    +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {state(R.close.seen(hit, prog, pc, caps, stack, seen, out, pos, prev, next)) == R.close.seen(hit, prog, pc, Nil{}, threads(stack), seen, threads(out), 0, prev, next) : R.Cl}:
  match hit:
    case True{}:
      {==}
    case False{}:
      close.inst(R.trie.at(R.Inst, prog, pc), pc, caps, stack, R.trie.set(Unit, seen, pc, Unit{}), out, pos, prev, next)

def close.step(+th: R.Th, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +prog: R.Trie<R.Inst>,
    +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {state(R.close.step(th, stack, seen, out, prog, pos, prev, next)) == R.close.step(erase(th), threads(stack), seen, threads(out), prog, 0, prev, next) : R.Cl}:
  match th:
    case R.Th{+pc, caps}:
      close.seen(Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, pc)), prog, pc, caps, stack, seen, out, pos, prev, next)

def close(f: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +cl: R.Cl) ->
    {threads(R.close(f, prog, pos, prev, next, cl)) == R.close(f, prog, 0, prev, next, state(cl)) : List<&2, R.Th>}:
  match f:
    case 0n:
      R.Cl{_, _, out} = cl
      reverse(out)
    case 1n+ +k:
      match cl:
        case R.Cl{Nil{}, _, out}:
          reverse(out)
        case R.Cl{Con{+h, +t}, +seen, +out}:
          %close.step(h, t, seen, out, prog, pos, prev, next) :
            {threads(R.close(k, prog, pos, prev, next, R.close.step(h, t, seen, out, prog, pos, prev, next))) ==
              R.close(k, prog, 0, prev, next, _) : List<&2, R.Th>}
          close(k, prog, pos, prev, next, R.close.step(h, t, seen, out, prog, pos, prev, next))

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
  %close(fuel, prog, pos, prev, c, R.Cl{th, R.TTip{}, Nil{}}) :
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
