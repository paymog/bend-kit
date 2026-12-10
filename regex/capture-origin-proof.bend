import Base
import ./regex.bend as R
import ./capture-shape-proof.bend as Shape
import ./capture-saves-proof.bend as Save
import ./capture-close-proof.bend as C
import ./capture-scan-proof.bend as Scan
import ./capture-learn-proof.bend as Learn
import ./capture-symbols-proof.bend as Sym
import ./capture-same-proof.bend as Same
import bend-mathlib@0.8.0.0/nat.bend as N

def mark.tag(+mask: List<&2, Maybe<&2, U32>>, +src: U32, +k: Nat, fit: N.lt(k, List.length(&2, Maybe<&2, U32>, mask))) ->
    {R.sym.src(Save.mark(Save.tag(mask, src), k)) == R.sym.src(Save.tag(mask, src)) : U32}:
  +tag = Save.tag(mask, src)
  +after = Save.tag(Save.mark(mask, k), src)
  +e = Equal.cong(List<&2, Maybe<&2, U32>>, U32, R.sym.src, Save.mark(tag, k), after, Save.tag.mark(mask, k, src, fit))
  Equal.trans(U32, R.sym.src(Save.mark(tag, k)), R.sym.src(after), R.sym.src(tag), e,
    Equal.trans(U32, R.sym.src(after), src, R.sym.src(tag), Save.origin(Save.mark(mask, k), src),
      Equal.sym(U32, R.sym.src(tag), src, Save.origin(mask, src))))

def mark.decoded(+slots: Nat, +cs: List<&2, Maybe<&2, U32>>, +k: Nat, desc: Shape.Decoded(slots, cs), fit: N.lt(k, slots)) ->
    {R.sym.src(Save.mark(cs, k)) == R.sym.src(cs) : U32}:
  (+mask, (+src, (sz, eq))) = desc
  %Equal.sym(List<&2, Maybe<&2, U32>>, cs, Save.tag(mask, src), eq) : {R.sym.src(Save.mark(_, k)) == R.sym.src(_) : U32}
  mark.tag(mask, src, k, (%Equal.sym(Nat, List.length(&2, Maybe<&2, U32>, mask), slots, sz) : N.lt(k, _); fit))

def mark(+slots: Nat, +cs: List<&2, Maybe<&2, U32>>, +k: Nat, valid: Shape.Ready(slots, cs), fit: N.lt(k, slots)) ->
    {R.sym.src(Save.mark(cs, k)) == R.sym.src(cs) : U32}:
  mark.decoded(slots, cs, k, Shape.decode(slots, cs, valid), fit)

def Source(is_seed: Bool, +limit: Nat, +src: U32) -> Data:
  match is_seed:
    case True{}:
      Unit
    case False{}:
      N.lt(U32.to_nat(src), limit)

def InRange(+limit: Nat, +cs: List<&2, Maybe<&2, U32>>) -> Data:
  +src = R.sym.src(cs)
  Source(U32.is_eq(src, R.seed.id()), limit, src)

def Threads(+limit: Nat, xs: List<&2, R.Th>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{R.Th{_, cs}, tail}:
      +Sigma<InRange(limit, cs), _ => Threads(limit, tail)>

def Valid(+limit: Nat, st: R.Cl) -> Data:
  R.Cl{waiting, _, done} = st
  +Sigma<Threads(limit, waiting), _ => Threads(limit, done)>

def reverse(+limit: Nat, xs: List<&2, R.Th>, +acc: List<&2, R.Th>, live: Threads(limit, xs), done: Threads(limit, acc)) ->
    Threads(limit, List.reverse.go(&2, R.Th, xs, acc)):
  match xs:
    case Nil{}:
      done
    case Con{R.Th{+pc, +cs}, tail}:
      (head, rest) = live
      reverse(limit, tail, R.Th{pc, cs} <> acc, rest, (head, done))

def assertion(ok: Bool, +limit: Nat, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>, +seen: R.Trie<Unit>,
    +out: List<&2, R.Th>, head: InRange(limit, cs), rest: Threads(limit, stack), done: Threads(limit, out)) ->
    Valid(limit, R.close.assert(ok, pc, cs, stack, seen, out)):
  match ok:
    case False{}:
      (rest, done)
    case True{}:
      ((head, rest), done)

def saved(+limit: Nat, +slots: Nat, +cs: List<&2, Maybe<&2, U32>>, +k: Nat, shape: Shape.Ready(slots, cs), fit: N.lt(k, slots),
    origin: InRange(limit, cs)) -> InRange(limit, Save.mark(cs, k)):
  %Equal.sym(U32, R.sym.src(Save.mark(cs, k)), R.sym.src(cs), mark(slots, cs, k, shape, fit)) :
    Source(U32.is_eq(_, R.seed.id()), limit, _)
  origin

def inst(+i: Maybe<&2, R.Inst>, +limit: Nat, +slots: Nat, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +stack: List<&2, R.Th>,
    +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, shape: Shape.Ready(slots, cs), fit: C.Fits(slots, i),
    +head: InRange(limit, cs), rest: Threads(limit, stack), done: Threads(limit, out)) ->
    Valid(limit, R.close.inst(i, pc, cs, stack, seen, out, 0, prev, next)):
  match i:
    case Some{R.ISave{k}}:
      ((saved(limit, slots, cs, U32.to_nat(k), shape, fit, head), rest), done)
    case Some{R.IAssert{k}}:
      assertion(R.assert.ok(k, prev, next), limit, pc, cs, stack, seen, out, head, rest, done)
    case Some{R.IJmp{_}}:
      ((head, rest), done)
    case Some{R.ISplit{_, _}}:
      ((head, (head, rest)), done)
    case Some{R.ISet{_, _}}:
      (rest, (head, done))
    case Some{R.IMatch{}}:
      (rest, (head, done))
    case None{}:
      (rest, done)

def visited(hit: Bool, +limit: Nat, +slots: Nat, +prog: R.Trie<R.Inst>, +pc: U32, +cs: List<&2, Maybe<&2, U32>>,
    +stack: List<&2, R.Th>, +past: R.Trie<Unit>, +out: List<&2, R.Th>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    code: C.Code(slots, prog), shape: Shape.Ready(slots, cs), head: InRange(limit, cs), rest: Threads(limit, stack), done: Threads(limit, out)) ->
    Valid(limit, R.close.seen(hit, prog, pc, cs, stack, past, out, 0, prev, next)):
  match hit:
    case True{}:
      (rest, done)
    case False{}:
      inst(R.trie.at(R.Inst, prog, pc), limit, slots, pc, cs, stack, R.trie.set(Unit, past, pc, Unit{}), out, prev, next,
        shape, C.code.at(slots, prog, pc, code), head, rest, done)

def close(fuel: Nat, +limit: Nat, +slots: Nat, +prog: R.Trie<R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    st: R.Cl, +code: C.Code(slots, prog), shape: C.Valid(slots, st), live: Valid(limit, st)) ->
    Threads(limit, R.close(fuel, prog, 0, prev, next, st)):
  match fuel st:
    case 0n R.Cl{_, _, +out}:
      (_, done) = live
      reverse(limit, out, Nil{}, done, Unit{})
    case 1n+_ R.Cl{Nil{}, _, +out}:
      (_, done) = live
      reverse(limit, out, Nil{}, done, Unit{})
    case 1n+f R.Cl{Con{R.Th{+pc, +cs}, +stack}, +past, +out}:
      ((+cap, restShape), outShape) = shape
      ((head, rest), done) = live
      +hit = Maybe.is_some(&2, Unit, R.trie.at(Unit, past, pc))
      +step = R.close.seen(hit, prog, pc, cs, stack, past, out, 0, prev, next)
      close(f, limit, slots, prog, prev, next, step, code,
        C.seen.valid(hit, slots, prog, pc, cs, stack, past, out, prev, next, code, cap, restShape, outShape),
        visited(hit, limit, slots, prog, pc, cs, stack, past, out, prev, next, code, cap, head, rest, done))

def bounded(seed: Bool, +limit: Nat, +src: U32, fit: N.lt(U32.to_nat(src), limit)) -> Source(seed, limit, src):
  match seed:
    case True{}:
      Unit{}
    case False{}:
      fit

def output(st: R.Sc, +limit: Nat) -> Data:
  R.Sc{xs, _, _} = st
  Threads(limit, xs)

def scan.consume(hit: Bool, +limit: Nat, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>,
    +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, head: InRange(limit, cs), tail: Threads(limit, xs)) ->
    output(R.scan.set(hit, pc, cs, xs, m), limit):
  match hit:
    case False{}:
      tail
    case True{}:
      (head, tail)

def scan.hit(any: Bool, +limit: Nat, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>, tail: Threads(limit, xs)) ->
    output(R.scan.hit(any, cs, xs), limit):
  match any:
    case False{}:
      tail
    case True{}:
      Unit{}

def scan.inst(ins: Maybe<&2, R.Inst>, +limit: Nat, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>,
    +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +c: U32, +any: Bool, head: InRange(limit, cs), tail: Threads(limit, xs)) ->
    output(R.scan.inst(ins, Some{Chr{c}}, any, pc, cs, xs, m), limit):
  match ins:
    case Some{R.ISet{neg, items}}:
      scan.consume(Bool.xor(neg, R.items.has(items, c)), limit, pc, cs, xs, m, head, tail)
    case Some{R.IMatch{}}:
      scan.hit(any, limit, cs, xs, tail)
    case None{}:
      tail
    case Some{R.ISave{_}}:
      tail
    case Some{R.IAssert{_}}:
      tail
    case Some{R.IJmp{_}}:
      tail
    case Some{R.ISplit{_, _}}:
      tail

def scan.go(stop: Bool, +limit: Nat, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>,
    +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +prog: R.Trie<R.Inst>, +c: U32, +any: Bool, head: InRange(limit, cs), tail: Threads(limit, xs)) ->
    output(R.scan.go(stop, R.Th{pc, cs}, prog, Some{Chr{c}}, any, xs, m), limit):
  match stop:
    case True{}:
      tail
    case False{}:
      scan.inst(R.trie.at(R.Inst, prog, pc), limit, pc, cs, xs, m, c, any, head, tail)

def scan.step(sc: R.Sc, +limit: Nat, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +prog: R.Trie<R.Inst>, +c: U32, +any: Bool,
    head: InRange(limit, cs), tail: output(sc, limit)) -> output(R.scan.step(sc, R.Th{pc, cs}, prog, Some{Chr{c}}, any), limit):
  R.Sc{xs, m, stop} = sc
  scan.go(stop, limit, pc, cs, xs, m, prog, c, any, head, tail)

def scan(xs: List<&2, R.Th>, +slots: Nat, +limit: Nat, +prog: R.Trie<R.Inst>, +c: U32, +any: Bool,
    +sc: R.Sc, live: Scan.Live(slots, limit, xs), done: output(sc, limit)) ->
    output(R.scan(xs, prog, Some{Chr{c}}, any, sc), limit):
  match xs:
    case Nil{}:
      done
    case Con{R.Th{+pc, +cs}, t}:
      (_, ((_, fit), rest)) = live
      +src = R.sym.src(cs)
      scan(t, slots, limit, prog, c, any, R.scan.step(sc, R.Th{pc, cs}, prog, Some{Chr{c}}, any), rest,
        scan.step(sc, limit, pc, cs, prog, c, any, bounded(U32.is_eq(src, R.seed.id()), limit, src, fit), done))

def append(+limit: Nat, xs: List<&2, R.Th>, +tail: List<&2, R.Th>, head: Threads(limit, xs), rest: Threads(limit, tail)) ->
    Threads(limit, List.append(&2, R.Th, xs, tail)):
  match xs:
    case Nil{}:
      rest
    case Con{R.Th{_, _}, t}:
      (h, p) = head
      (h, append(limit, t, tail, p, rest))

def seed.src(+limit: Nat, +slots: Nat) -> InRange(limit, R.sym.caps(slots, R.seed.id())):
  +src = R.sym.src(R.sym.caps(slots, R.seed.id()))
  %Equal.sym(U32, src, R.seed.id(), Save.origin(Sym.blank(slots), R.seed.id())) : Source(U32.is_eq(_, R.seed.id()), limit, _)
  Unit{}

def seeded(m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +limit: Nat, +slots: Nat, +xs: List<&2, R.Th>, live: Threads(limit, xs)) ->
    Threads(limit, R.seed(m, xs, R.sym.caps(slots, R.seed.id()))):
  match m:
    case None{}:
      append(limit, xs, [R.Th{0, R.sym.caps(slots, R.seed.id())}], live, (seed.src(limit, slots), Unit{}))
    case Some{_}:
      live

def learned.out(+slots: Nat, +limit: Nat, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +xs: List<&2, R.Th>,
    +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, live: Threads(limit, xs), shape: C.Ready(slots, xs), code: C.Code(slots, prog)) ->
    Threads(limit, Learn.closed(fuel, prog, 0, c, m, xs, R.sym.caps(slots, R.seed.id()))):
  +rev = List.reverse(&2, R.Th, xs)
  +st = {R.Cl{R.seed(m, rev, R.sym.caps(slots, R.seed.id())), R.TTip{}, Nil{}} : R.Cl}
  +cx = {Some{Chr{c}} : Maybe<&2, Char>}
  close(fuel, limit, slots, prog, cx, cx, st, code,
    (Learn.seed.valid(m, slots, rev, Learn.reverse.valid(slots, xs, Nil{}, shape, Unit{})), Unit{}),
    (seeded(m, limit, slots, rev, reverse(limit, xs, Nil{}, live, Unit{})), Unit{}))

def ops(lr: R.Lr) -> List<&2, R.Op>:
  R.Lr{_, outs, _, _} = lr
  outs

def Sources(ops: List<&2, R.Op>, +limit: Nat) -> Data:
  match ops:
    case Nil{}:
      Unit
    case Con{R.Op{+src, _, _}, tail}:
      +Sigma<Source(U32.is_eq(src, R.seed.id()), limit, src), _ => Sources(tail, limit)>

def outs(xs: List<&2, R.Th>, +limit: Nat, live: Threads(limit, xs)) -> Sources(R.sym.outs(xs), limit):
  match xs:
    case Nil{}:
      Unit{}
    case Con{R.Th{_, _}, t}:
      (head, rest) = live
      (head, outs(t, limit, rest))

def sym.close(sc: R.Sc, +slots: Nat, +last: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +prior: Bool,
    live: output(sc, U32.to_nat(last)), shape: Scan.Valid(slots, U32.to_nat(last), sc), code: C.Code(slots, prog)) ->
    Sources(ops(R.sym.close(sc, prior, prog, fuel, slots, c)), U32.to_nat(last)):
  R.Sc{+xs, +m, +stop} = sc
  (shape, _) = shape
  +limit = U32.to_nat(last)
  +cx = {Some{Chr{c}} : Maybe<&2, Char>}
  +cap = R.sym.caps(slots, R.seed.id())
  %Equal.sym(R.Vm, R.run.close(R.Sc{xs, m, stop}, prog, fuel, cap, None{}, 0, cx, cx),
      R.Vm{Learn.closed(fuel, prog, 0, c, m, xs, cap), m}, Learn.close.off(fuel, prog, 0, c, m, xs, cap)) :
    Sources(ops(R.sym.lr(R.sym.hit(stop, m), prior || stop, _)), limit)
  outs(Learn.closed(fuel, prog, 0, c, m, xs, cap), limit, learned.out(slots, limit, prog, fuel, c, xs, m, live, shape, code))

# Each actual learned output uses either a real input thread or the seed.
def learn(st: R.Vm, +slots: Nat, +last: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +any: Bool,
    +fit: N.le(Learn.vm.count(st), U32.to_nat(last)), code: C.Code(slots, prog)) ->
    Sources(ops(R.learn(st, c, prog, fuel, slots, any)), U32.to_nat(last)):
  R.Vm{+ths, +prior} = st
  +limit = U32.to_nat(last)
  +syms = R.sym.ths(ths, slots, 0)
  +start = {R.Sc{Nil{}, R.sym.best(prior), False{}} : R.Sc}
  +sc = R.scan(syms, prog, Some{Chr{c}}, any, start)
  sym.close(sc, slots, last, prog, fuel, c, Learn.seen(prior),
    scan(syms, slots, limit, prog, c, any, start, Scan.live(ths, slots, 0, last, Same.span.zero(Same.count(ths), last, fit)), Unit{}),
    Scan.learned.valid(ths, slots, last, prog, c, any, prior, fit), code)
