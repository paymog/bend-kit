import Base
import ./regex.bend as R
import ./capture-proof.bend as Capture

def threads(xs: List<&2, R.Th>) -> List<&2, R.Th>:
  Capture.threads(Capture.Erase{}, xs)

def best(m: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Maybe<&2, List<&2, Maybe<&2, U32>>>:
  Capture.best(Capture.Erase{}, m)

def pcs(+xs: List<&2, R.Th>) -> {R.vm.pcs(threads(xs)) == R.vm.pcs(xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+pc, _}, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, ys => pc <> ys, R.vm.pcs(threads(t)), R.vm.pcs(t), pcs(t))

def dt(+s: R.Sc) -> {R.dt.of(Capture.scan.state(Capture.Erase{}, s)) == R.dt.of(s) : R.Dt}:
  R.Sc{+xs, m, +stop} = s
  %Capture.reverse(Capture.Erase{}, xs, Nil{}) : {R.Dt{R.vm.pcs(_), stop} == R.Dt{R.vm.pcs(List.reverse(&2, R.Th, xs)), stop} : R.Dt}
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
  %Capture.close(fuel, Capture.Erase{}, prog, pos, 0, prev, c, R.Cl{th, R.TTip{}, Nil{}}) :
    {R.dt.of(R.scan(_, prog, c, True{}, sc)) == R.dt.of(done) : R.Dt}
  %Capture.scan(ready, Capture.Erase{}, prog, c, True{}, sc) : {R.dt.of(_) == R.dt.of(done) : R.Dt}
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

def run.end(+sc: R.Sc) -> {best(R.run.end(sc)) == R.run.end(Capture.scan.state(Capture.Erase{}, sc)) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  R.Sc{_, _, _} = sc
  {==}

# Capture erasure commutes with the entire Pike loop, including idle skips.
def run(fuel: Nat, +s: String, +prog: R.Trie<R.Inst>, +cfuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +any: Bool, +pos: U32, +st: R.Vm) ->
    {best(R.run(fuel, s, prog, cfuel, init, start, lead, asc, any, pos, st)) ==
      R.run(fuel, s, prog, cfuel, Nil{}, start, lead, asc, any, pos, Capture.vm.state(Capture.Erase{}, st)) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match fuel:
    case 0n:
      {==}
    case 1n+ +f:
      match s:
        case SNil{}:
          R.Vm{+xs, +m} = st
          +sc = {R.Sc{Nil{}, m, False{}} : R.Sc}
          %Capture.scan(xs, Capture.Erase{}, prog, None{}, any, sc) :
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
              %Capture.run.close(Capture.Erase{}, sc, prog, cfuel, init, start, p, p, prev, next) :
                {best(R.run(1n+f, SCon{c, t}, prog, cfuel, init, start, lead, asc, any, pos, R.Vm{Nil{}, None{}})) ==
                  R.run(f, r, prog, cfuel, Nil{}, start, lead, asc, any, p, _) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
              run(f, r, prog, cfuel, init, start, lead, asc, any, p, R.run.close(sc, prog, cfuel, init, start, p, prev, next))
            case R.Vm{Con{+h, +xs}, +m}:
              +p = (pos + 1 : U32)
              +next = String.get(t, 0n)
              +s0 = {R.Vm{Con{h, xs}, m} : R.Vm}
              %Capture.run.step(Capture.Erase{}, s0, prog, cfuel, init, start, any, p, p, c, next) :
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
  %Capture.run.close(Capture.Erase{}, sc, prog, cfuel, init, start, p, p, prev, next) :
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
