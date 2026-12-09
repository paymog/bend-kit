import Base
import ./regex.bend as R
import ../encoding/utf8-spec.bend as Utf8

# The DFA drops captures; the UTF-8 search saves byte offsets instead.
type Projection is Data:
  Erase{}
  Utf8Offsets{text: String}

def offset(+s: String, p: U32) -> U32:
  U32.from_nat(String.length(Utf8.encode(String.take(s, U32.to_nat(p)))))

def position(pr: Projection, p: U32, q: U32) -> U32:
  match pr:
    case Erase{}:
      q
    case Utf8Offsets{s}:
      offset(s, p)

def slot(+s: String, p: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match p:
    case None{}:
      None{}
    case Some{x}:
      Some{offset(s, x)}

def offsets(+s: String, xs: List<&2, Maybe<&2, U32>>) -> List<&2, Maybe<&2, U32>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      slot(s, h) <> offsets(s, t)

def set.offsets(+s: String, +xs: List<&2, Maybe<&2, U32>>, +k: Nat, +p: U32) ->
    {offsets(s, List.set(&2, Maybe<&2, U32>, xs, k, Some{p})) ==
      List.set(&2, Maybe<&2, U32>, offsets(s, xs), k, Some{offset(s, p)}) : List<&2, Maybe<&2, U32>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match k:
        case 0n:
          {==}
        case 1n+j:
          Equal.cong(List<&2, Maybe<&2, U32>>, List<&2, Maybe<&2, U32>>, ys => slot(s, h) <> ys,
            offsets(s, List.set(&2, Maybe<&2, U32>, t, j, Some{p})),
            List.set(&2, Maybe<&2, U32>, offsets(s, t), j, Some{offset(s, p)}), set.offsets(s, t, j, p))

def caps(pr: Projection, xs: List<&2, Maybe<&2, U32>>) -> List<&2, Maybe<&2, U32>>:
  match pr:
    case Erase{}:
      Nil{}
    case Utf8Offsets{s}:
      offsets(s, xs)

def set(+pr: Projection, +xs: List<&2, Maybe<&2, U32>>, +k: Nat, +p: U32, +q: U32) ->
    {caps(pr, List.set(&2, Maybe<&2, U32>, xs, k, Some{p})) ==
      List.set(&2, Maybe<&2, U32>, caps(pr, xs), k, Some{position(pr, p, q)}) : List<&2, Maybe<&2, U32>>}:
  match pr:
    case Erase{}:
      {==}
    case Utf8Offsets{s}:
      set.offsets(s, xs, k, p)

def thread(+pr: Projection, th: R.Th) -> R.Th:
  R.Th{pc, cs} = th
  R.Th{pc, caps(pr, cs)}

def threads(+pr: Projection, xs: List<&2, R.Th>) -> List<&2, R.Th>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      thread(pr, h) <> threads(pr, t)

def state(+pr: Projection, cl: R.Cl) -> R.Cl:
  R.Cl{xs, seen, out} = cl
  R.Cl{threads(pr, xs), seen, threads(pr, out)}

def reverse(+pr: Projection, +xs: List<&2, R.Th>, +acc: List<&2, R.Th>) ->
    {threads(pr, List.reverse.go(&2, R.Th, xs, acc)) == List.reverse.go(&2, R.Th, threads(pr, xs), threads(pr, acc)) : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{pc, cs}, t}:
      reverse(pr, t, R.Th{pc, cs} <> acc)

def close.assert(ok: Bool, +pr: Projection, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>) ->
    {state(pr, R.close.assert(ok, pc, cs, stack, seen, out)) ==
      R.close.assert(ok, pc, caps(pr, cs), threads(pr, stack), seen, threads(pr, out)) : R.Cl}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def close.inst(+ins: Maybe<&2, R.Inst>, +pr: Projection, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    +pos: U32, +q: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {state(pr, R.close.inst(ins, pc, cs, stack, seen, out, pos, prev, next)) ==
      R.close.inst(ins, pc, caps(pr, cs), threads(pr, stack), seen, threads(pr, out), position(pr, pos, q), prev, next) : R.Cl}:
  match ins:
    case None{}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISave{+k}}:
      Equal.cong(List<&2, Maybe<&2, U32>>, R.Cl, ys => R.Cl{R.Th{(pc + 1 : U32), ys} <> threads(pr, stack), seen, threads(pr, out)},
        caps(pr, List.set(&2, Maybe<&2, U32>, cs, U32.to_nat(k), Some{pos})),
        List.set(&2, Maybe<&2, U32>, caps(pr, cs), U32.to_nat(k), Some{position(pr, pos, q)}), set(pr, cs, U32.to_nat(k), pos, q))
    case Some{R.IAssert{k}}:
      close.assert(R.assert.ok(k, prev, next), pr, pc, cs, stack, seen, out)
    case Some{R.ISet{_, _}}:
      {==}
    case Some{R.IMatch{}}:
      {==}

def close.seen(hit: Bool, +pr: Projection, +prog: R.Trie<R.Inst>, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    +pos: U32, +q: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {state(pr, R.close.seen(hit, prog, pc, cs, stack, seen, out, pos, prev, next)) ==
      R.close.seen(hit, prog, pc, caps(pr, cs), threads(pr, stack), seen, threads(pr, out), position(pr, pos, q), prev, next) : R.Cl}:
  match hit:
    case True{}:
      {==}
    case False{}:
      close.inst(R.trie.at(R.Inst, prog, pc), pr, pc, cs, stack, R.trie.set(Unit, seen, pc, Unit{}), out, pos, q, prev, next)

def close.step(+th: R.Th, +pr: Projection, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +prog: R.Trie<R.Inst>,
    +pos: U32, +q: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {state(pr, R.close.step(th, stack, seen, out, prog, pos, prev, next)) ==
      R.close.step(thread(pr, th), threads(pr, stack), seen, threads(pr, out), prog, position(pr, pos, q), prev, next) : R.Cl}:
  R.Th{+pc, cs} = th
  close.seen(Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, pc)), pr, prog, pc, cs, stack, seen, out, pos, q, prev, next)

def close(fuel: Nat, +pr: Projection, +prog: R.Trie<R.Inst>, +pos: U32, +q: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +cl: R.Cl) ->
    {threads(pr, R.close(fuel, prog, pos, prev, next, cl)) == R.close(fuel, prog, position(pr, pos, q), prev, next, state(pr, cl)) : List<&2, R.Th>}:
  match fuel:
    case 0n:
      R.Cl{_, _, out} = cl
      reverse(pr, out, Nil{})
    case 1n+ +f:
      match cl:
        case R.Cl{Nil{}, _, out}:
          reverse(pr, out, Nil{})
        case R.Cl{Con{+h, +t}, +seen, +out}:
          %close.step(h, pr, t, seen, out, prog, pos, q, prev, next) :
            {threads(pr, R.close(f, prog, pos, prev, next, R.close.step(h, t, seen, out, prog, pos, prev, next))) ==
              R.close(f, prog, position(pr, pos, q), prev, next, _) : List<&2, R.Th>}
          close(f, pr, prog, pos, q, prev, next, R.close.step(h, t, seen, out, prog, pos, prev, next))

def best(+pr: Projection, m: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Maybe<&2, List<&2, Maybe<&2, U32>>>:
  match m:
    case None{}:
      None{}
    case Some{cs}:
      Some{caps(pr, cs)}

def scan.state(+pr: Projection, sc: R.Sc) -> R.Sc:
  R.Sc{xs, m, hit} = sc
  R.Sc{threads(pr, xs), best(pr, m), hit}

def scan.set(hit: Bool, +pr: Projection, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {scan.state(pr, R.scan.set(hit, pc, cs, xs, m)) == R.scan.set(hit, pc, caps(pr, cs), threads(pr, xs), best(pr, m)) : R.Sc}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def scan.char(+c: Maybe<&2, Char>, +pr: Projection, +neg: Bool, +set: List<&2, R.Item>, +pc: U32, +cs: List<&2, Maybe<&2, U32>>,
    +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {scan.state(pr, R.scan.char(c, neg, set, pc, cs, xs, m)) ==
      R.scan.char(c, neg, set, pc, caps(pr, cs), threads(pr, xs), best(pr, m)) : R.Sc}:
  match c:
    case None{}:
      {==}
    case Some{Chr{x}}:
      scan.set(Bool.xor(neg, R.items.has(set, x)), pr, pc, cs, xs, m)

def scan.hit(any: Bool, +pr: Projection, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>) ->
    {scan.state(pr, R.scan.hit(any, cs, xs)) == R.scan.hit(any, caps(pr, cs), threads(pr, xs)) : R.Sc}:
  match any:
    case True{}:
      {==}
    case False{}:
      {==}

def scan.inst(+ins: Maybe<&2, R.Inst>, +pr: Projection, +c: Maybe<&2, Char>, +any: Bool, +pc: U32, +cs: List<&2, Maybe<&2, U32>>,
    +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {scan.state(pr, R.scan.inst(ins, c, any, pc, cs, xs, m)) ==
      R.scan.inst(ins, c, any, pc, caps(pr, cs), threads(pr, xs), best(pr, m)) : R.Sc}:
  match ins:
    case None{}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.IAssert{_}}:
      {==}
    case Some{R.ISet{neg, set}}:
      scan.char(c, pr, neg, set, pc, cs, xs, m)
    case Some{R.IMatch{}}:
      scan.hit(any, pr, cs, xs)

def scan.go(stop: Bool, +pr: Projection, +th: R.Th, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +any: Bool,
    +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {scan.state(pr, R.scan.go(stop, th, prog, c, any, xs, m)) ==
      R.scan.go(stop, thread(pr, th), prog, c, any, threads(pr, xs), best(pr, m)) : R.Sc}:
  match stop:
    case True{}:
      {==}
    case False{}:
      R.Th{+pc, cs} = th
      scan.inst(R.trie.at(R.Inst, prog, pc), pr, c, any, pc, cs, xs, m)

def scan.step(+pr: Projection, +sc: R.Sc, +th: R.Th, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +any: Bool) ->
    {scan.state(pr, R.scan.step(sc, th, prog, c, any)) == R.scan.step(scan.state(pr, sc), thread(pr, th), prog, c, any) : R.Sc}:
  R.Sc{xs, m, stop} = sc
  scan.go(stop, pr, th, prog, c, any, xs, m)

def scan(+xs: List<&2, R.Th>, +pr: Projection, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +any: Bool, +sc: R.Sc) ->
    {scan.state(pr, R.scan(xs, prog, c, any, sc)) == R.scan(threads(pr, xs), prog, c, any, scan.state(pr, sc)) : R.Sc}:
  match xs:
    case Nil{}:
      {==}
    case Con{+th, +t}:
      %scan.step(pr, sc, th, prog, c, any) :
        {scan.state(pr, R.scan(t, prog, c, any, R.scan.step(sc, th, prog, c, any))) == R.scan(threads(pr, t), prog, c, any, _) : R.Sc}
      scan(t, pr, prog, c, any, R.scan.step(sc, th, prog, c, any))

def vm.state(+pr: Projection, st: R.Vm) -> R.Vm:
  R.Vm{xs, m} = st
  R.Vm{threads(pr, xs), best(pr, m)}

def seed.threads(+pr: Projection, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) ->
    {threads(pr, List.append(&2, R.Th, xs, [R.Th{0, init}])) == List.append(&2, R.Th, threads(pr, xs), [R.Th{0, caps(pr, init)}]) : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, ys => thread(pr, h) <> ys,
        threads(pr, List.append(&2, R.Th, t, [R.Th{0, init}])),
        List.append(&2, R.Th, threads(pr, t), [R.Th{0, caps(pr, init)}]), seed.threads(pr, t, init))

def seed(+m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +pr: Projection, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) ->
    {threads(pr, R.seed(m, xs, init)) == R.seed(best(pr, m), threads(pr, xs), caps(pr, init)) : List<&2, R.Th>}:
  match m:
    case None{}:
      seed.threads(pr, xs, init)
    case Some{_}:
      {==}

def seed.skip(+xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +pr: Projection,
    +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>) ->
    {R.seed.skip(xs, m, start, next) == R.seed.skip(threads(pr, xs), best(pr, m), start, next) : Bool}:
  match xs:
    case Con{_, _}:
      {==}
    case Nil{}:
      match m:
        case None{}:
          {==}
        case Some{_}:
          {==}

def run.seed(skip: Bool, +pr: Projection, +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +prog: R.Trie<R.Inst>,
    +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +p: U32, +q: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {vm.state(pr, R.run.seed(skip, xs, m, prog, fuel, init, p, prev, next)) ==
      R.run.seed(skip, threads(pr, xs), best(pr, m), prog, fuel, caps(pr, init), position(pr, p, q), prev, next) : R.Vm}:
  match skip:
    case True{}:
      {==}
    case False{}:
      +rev = List.reverse(&2, R.Th, xs)
      +st = {R.Cl{R.seed(m, rev, init), R.TTip{}, Nil{}} : R.Cl}
      %reverse(pr, xs, Nil{}) :
        {vm.state(pr, R.run.seed(False{}, xs, m, prog, fuel, init, p, prev, next)) ==
          R.Vm{R.close(fuel, prog, position(pr, p, q), prev, next, R.Cl{R.seed(best(pr, m), _, caps(pr, init)), R.TTip{}, Nil{}}), best(pr, m)} : R.Vm}
      %seed(m, pr, rev, init) :
        {vm.state(pr, R.run.seed(False{}, xs, m, prog, fuel, init, p, prev, next)) ==
          R.Vm{R.close(fuel, prog, position(pr, p, q), prev, next, R.Cl{_, R.TTip{}, Nil{}}), best(pr, m)} : R.Vm}
      Equal.cong(List<&2, R.Th>, R.Vm, ys => R.Vm{ys, best(pr, m)}, threads(pr, R.close(fuel, prog, p, prev, next, st)),
        R.close(fuel, prog, position(pr, p, q), prev, next, state(pr, st)), close(fuel, pr, prog, p, q, prev, next, st))

def run.close(+pr: Projection, +sc: R.Sc, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +p: U32, +q: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {vm.state(pr, R.run.close(sc, prog, fuel, init, start, p, prev, next)) ==
      R.run.close(scan.state(pr, sc), prog, fuel, caps(pr, init), start, position(pr, p, q), prev, next) : R.Vm}:
  R.Sc{+xs, +m, hit} = sc
  %seed.skip(xs, m, pr, start, next) :
    {vm.state(pr, R.run.close(R.Sc{xs, m, hit}, prog, fuel, init, start, p, prev, next)) ==
      R.run.seed(_, threads(pr, xs), best(pr, m), prog, fuel, caps(pr, init), position(pr, p, q), prev, next) : R.Vm}
  run.seed(R.seed.skip(xs, m, start, next), pr, xs, m, prog, fuel, init, p, q, prev, next)

# The shared Pike step changes only how it records saved positions.
def run.step(+pr: Projection, +st: R.Vm, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, +p: U32, +q: U32, +c: Char, +next: Maybe<&2, Char>) ->
    {vm.state(pr, R.run.step(st, prog, fuel, init, start, any, p, c, next)) ==
      R.run.step(vm.state(pr, st), prog, fuel, caps(pr, init), start, any, position(pr, p, q), c, next) : R.Vm}:
  R.Vm{+xs, +m} = st
  +sc = {R.Sc{Nil{}, m, False{}} : R.Sc}
  %scan(xs, pr, prog, Some{c}, any, sc) :
    {vm.state(pr, R.run.step(R.Vm{xs, m}, prog, fuel, init, start, any, p, c, next)) ==
      R.run.close(_, prog, fuel, caps(pr, init), start, position(pr, p, q), Some{c}, next) : R.Vm}
  run.close(pr, R.scan(xs, prog, Some{c}, any, sc), prog, fuel, init, start, p, q, Some{c}, next)

def span(+s: String, x: Maybe<&2, R.Span>) -> Maybe<&2, R.Span>:
  match x:
    case None{}:
      None{}
    case Some{R.Span{a, b}}:
      Some{R.Span{offset(s, a), offset(s, b)}}

def spans(+s: String, xs: List<&2, Maybe<&2, R.Span>>) -> List<&2, Maybe<&2, R.Span>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      span(s, h) <> spans(s, t)

def spans.step(a: Maybe<&2, U32>, b: Maybe<&2, U32>, +s: String, +xs: List<&2, Maybe<&2, U32>>,
    eq: {R.spans(offsets(s, xs)) == spans(s, R.spans(xs)) : List<&2, Maybe<&2, R.Span>>}) ->
    {R.spans(offsets(s, a <> b <> xs)) == spans(s, R.spans(a <> b <> xs)) : List<&2, Maybe<&2, R.Span>>}:
  match a b:
    case Some{+a0} Some{+b0}:
      Equal.cong(List<&2, Maybe<&2, R.Span>>, List<&2, Maybe<&2, R.Span>>,
        ys => Some{R.Span{offset(s, a0), offset(s, b0)}} <> ys, R.spans(offsets(s, xs)), spans(s, R.spans(xs)), eq)
    case None{} Some{_}:
      Equal.cong(List<&2, Maybe<&2, R.Span>>, List<&2, Maybe<&2, R.Span>>,
        ys => None{} <> ys, R.spans(offsets(s, xs)), spans(s, R.spans(xs)), eq)
    case None{} None{}:
      Equal.cong(List<&2, Maybe<&2, R.Span>>, List<&2, Maybe<&2, R.Span>>,
        ys => None{} <> ys, R.spans(offsets(s, xs)), spans(s, R.spans(xs)), eq)
    case Some{_} None{}:
      Equal.cong(List<&2, Maybe<&2, R.Span>>, List<&2, Maybe<&2, R.Span>>,
        ys => None{} <> ys, R.spans(offsets(s, xs)), spans(s, R.spans(xs)), eq)

# Remapping capture slots and then assembling spans equals remapping the result spans.
def spans.offsets(+s: String, +xs: List<&2, Maybe<&2, U32>>) ->
    {R.spans(offsets(s, xs)) == spans(s, R.spans(xs)) : List<&2, Maybe<&2, R.Span>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{None{}, Nil{}}:
      {==}
    case Con{Some{_}, Nil{}}:
      {==}
    case Con{a, Con{b, +t}}:
      spans.step(a, b, s, t, spans.offsets(s, t))

def result(+s: String, m: Maybe<&2, List<&2, Maybe<&2, R.Span>>>) -> Maybe<&2, List<&2, Maybe<&2, R.Span>>>:
  match m:
    case None{}:
      None{}
    case Some{xs}:
      Some{spans(s, xs)}

def find.spans(+s: String, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {R.find.spans(best(Utf8Offsets{s}, m)) == result(s, R.find.spans(m)) : Maybe<&2, List<&2, Maybe<&2, R.Span>>>}:
  match m:
    case None{}:
      {==}
    case Some{+xs}:
      Equal.cong(List<&2, Maybe<&2, R.Span>>, Maybe<&2, List<&2, Maybe<&2, R.Span>>>,
        ys => Some{ys}, R.spans(offsets(s, xs)), spans(s, R.spans(xs)), spans.offsets(s, xs))
