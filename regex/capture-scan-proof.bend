import Base
import ./regex.bend as R
import ./capture-close-proof.bend as C
import ./capture-saves-proof.bend as Save
import ./capture-shape-proof.bend as Shape
import ./capture-symbols-proof.bend as S
import ./capture-same-proof.bend as Same
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def best(stop: Bool, +env: C.Env, m: Maybe<&2, List<&2, Maybe<&2, U32>>>, prior: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Maybe<&2, List<&2, Maybe<&2, U32>>>:
  match stop:
    case False{}:
      prior
    case True{}:
      match m:
        case None{}:
          None{}
        case Some{cs}:
          Some{C.caps(env, cs)}

def state(+env: C.Env, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, sc: R.Sc) -> R.Sc:
  R.Sc{xs, m, +stop} = sc
  R.Sc{C.threads(env, xs), best(stop, env, m, prior), stop}

def consume(hit: Bool, +env: C.Env, +before: Maybe<&2, List<&2, Maybe<&2, U32>>>, +pc: U32, +cs: List<&2, Maybe<&2, U32>>,
    +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {state(env, before, R.scan.set(hit, pc, cs, xs, m)) == R.scan.set(hit, pc, C.caps(env, cs), C.threads(env, xs), before) : R.Sc}:
  match hit:
    case False{}:
      {==}
    case True{}:
      {==}

def hit(any: Bool, +env: C.Env, +before: Maybe<&2, List<&2, Maybe<&2, U32>>>, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>) ->
    {state(env, before, R.scan.hit(any, cs, xs)) == R.scan.hit(any, C.caps(env, cs), C.threads(env, xs)) : R.Sc}:
  match any:
    case False{}:
      {==}
    case True{}:
      {==}

def instruction(ins: Maybe<&2, R.Inst>, +env: C.Env, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +any: Bool,
    +x: U32, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {state(env, prior, R.scan.inst(ins, Some{Chr{x}}, any, pc, cs, xs, m)) ==
      R.scan.inst(ins, Some{Chr{x}}, any, pc, C.caps(env, cs), C.threads(env, xs), prior) : R.Sc}:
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
      consume(Bool.xor(neg, R.items.has(set, x)), env, prior, pc, cs, xs, m)
    case Some{R.IMatch{}}:
      hit(any, env, prior, cs, xs)

def go(stop: Bool, +env: C.Env, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +any: Bool, +x: U32,
    +prog: R.Trie<R.Inst>, +th: R.Th, +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {state(env, prior, R.scan.go(stop, th, prog, Some{Chr{x}}, any, xs, m)) ==
      R.scan.go(stop, C.thread(env, th), prog, Some{Chr{x}}, any, C.threads(env, xs), best(stop, env, m, prior)) : R.Sc}:
  match stop:
    case True{}:
      {==}
    case False{}:
      R.Th{+pc, cs} = th
      instruction(R.trie.at(R.Inst, prog, pc), env, prior, any, x, pc, cs, xs, m)

def step(+env: C.Env, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +any: Bool, +x: U32,
    +prog: R.Trie<R.Inst>, +th: R.Th, sc: R.Sc) ->
    {state(env, prior, R.scan.step(sc, th, prog, Some{Chr{x}}, any)) ==
      R.scan.step(state(env, prior, sc), C.thread(env, th), prog, Some{Chr{x}}, any) : R.Sc}:
  R.Sc{xs, m, stop} = sc
  go(stop, env, prior, any, x, prog, th, xs, m)

def scan(xs: List<&2, R.Th>, +env: C.Env, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +any: Bool, +x: U32, +prog: R.Trie<R.Inst>, +sc: R.Sc) ->
    {state(env, prior, R.scan(xs, prog, Some{Chr{x}}, any, sc)) ==
      R.scan(C.threads(env, xs), prog, Some{Chr{x}}, any, state(env, prior, sc)) : R.Sc}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +next = R.scan.step(sc, h, prog, Some{Chr{x}}, any)
      %step(env, prior, any, x, prog, h, sc) :
        {state(env, prior, R.scan(t, prog, Some{Chr{x}}, any, next)) == R.scan(C.threads(env, t), prog, Some{Chr{x}}, any, _) : R.Sc}
      scan(t, env, prior, any, x, prog, next)

# A scan may save one pending match from the *original* threads. No
# epsilon saves have run yet, so this winner has an untouched source index.
def Source(+limit: Nat, +cs: List<&2, Maybe<&2, U32>>) -> Data:
  +Sigma<{R.sym.saves(cs, 0) == Nil{} : List<&2, U32>}, _ => N.lt(U32.to_nat(R.sym.src(cs)), limit)>

def Live(+slots: Nat, +limit: Nat, xs: List<&2, R.Th>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{R.Th{_, cs}, tail}:
      +Sigma<Shape.Ready(slots, cs), _ => +Sigma<Source(limit, cs), _ => Live(slots, limit, tail)>>

def Winner(+limit: Nat, stop: Bool, m: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Data:
  match stop m:
    case True{} Some{cs}:
      Source(limit, cs)
    case True{} None{}:
      Empty
    case False{} _:
      Unit

def Valid(+slots: Nat, +limit: Nat, sc: R.Sc) -> Data:
  R.Sc{xs, m, stop} = sc
  +Sigma<C.Ready(slots, xs), _ => Winner(limit, stop, m)>

def consume.valid(hit: Bool, +slots: Nat, +limit: Nat, +pc: U32, +cs: List<&2, Maybe<&2, U32>>,
    +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, head: Shape.Ready(slots, cs), tail: C.Ready(slots, xs)) ->
    Valid(slots, limit, R.scan.set(hit, pc, cs, xs, m)):
  match hit:
    case True{}:
      ((head, tail), Unit{})
    case False{}:
      (tail, Unit{})

def hit.valid(any: Bool, +slots: Nat, +limit: Nat, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>,
    src: Source(limit, cs), tail: C.Ready(slots, xs)) -> Valid(slots, limit, R.scan.hit(any, cs, xs)):
  match any:
    case True{}:
      (Unit{}, src)
    case False{}:
      (tail, src)

def inst.valid(ins: Maybe<&2, R.Inst>, +slots: Nat, +limit: Nat, +x: U32, +any: Bool, +pc: U32, +cs: List<&2, Maybe<&2, U32>>,
    +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, head: Shape.Ready(slots, cs), src: Source(limit, cs), tail: C.Ready(slots, xs)) ->
    Valid(slots, limit, R.scan.inst(ins, Some{Chr{x}}, any, pc, cs, xs, m)):
  match ins:
    case None{}:
      (tail, Unit{})
    case Some{R.IJmp{_}}:
      (tail, Unit{})
    case Some{R.ISplit{_, _}}:
      (tail, Unit{})
    case Some{R.ISave{_}}:
      (tail, Unit{})
    case Some{R.IAssert{_}}:
      (tail, Unit{})
    case Some{R.ISet{neg, set}}:
      consume.valid(Bool.xor(neg, R.items.has(set, x)), slots, limit, pc, cs, xs, m, head, tail)
    case Some{R.IMatch{}}:
      hit.valid(any, slots, limit, cs, xs, src, tail)

def go.valid(stop: Bool, +slots: Nat, +limit: Nat, +x: U32, +any: Bool, +prog: R.Trie<R.Inst>, +pc: U32, +cs: List<&2, Maybe<&2, U32>>,
    +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, head: Shape.Ready(slots, cs), src: Source(limit, cs),
    valid: Valid(slots, limit, R.Sc{xs, m, stop})) -> Valid(slots, limit, R.scan.go(stop, R.Th{pc, cs}, prog, Some{Chr{x}}, any, xs, m)):
  match stop:
    case True{}:
      valid
    case False{}:
      (tail, _) = valid
      inst.valid(R.trie.at(R.Inst, prog, pc), slots, limit, x, any, pc, cs, xs, m, head, src, tail)

def step.valid(+slots: Nat, +limit: Nat, +x: U32, +any: Bool, +prog: R.Trie<R.Inst>, +pc: U32, +cs: List<&2, Maybe<&2, U32>>,
    sc: R.Sc, head: Shape.Ready(slots, cs), src: Source(limit, cs), valid: Valid(slots, limit, sc)) ->
    Valid(slots, limit, R.scan.step(sc, R.Th{pc, cs}, prog, Some{Chr{x}}, any)):
  R.Sc{xs, m, stop} = sc
  go.valid(stop, slots, limit, x, any, prog, pc, cs, xs, m, head, src, valid)

def scan.valid(xs: List<&2, R.Th>, +slots: Nat, +limit: Nat, +x: U32, +any: Bool, +prog: R.Trie<R.Inst>, +sc: R.Sc,
    live: Live(slots, limit, xs), valid: Valid(slots, limit, sc)) -> Valid(slots, limit, R.scan(xs, prog, Some{Chr{x}}, any, sc)):
  match xs:
    case Nil{}:
      valid
    case Con{R.Th{+pc, +cs}, t}:
      (head, (src, tail)) = live
      scan.valid(t, slots, limit, x, any, prog, R.scan.step(sc, R.Th{pc, cs}, prog, Some{Chr{x}}, any), tail,
        step.valid(slots, limit, x, any, prog, pc, cs, sc, head, src, valid))

def source(+slots: Nat, +i: U32, +limit: Nat, fit: N.lt(U32.to_nat(i), limit)) -> Source(limit, R.sym.caps(slots, i)):
  +src = R.sym.src(R.sym.caps(slots, i))
  +e = Equal.sym(U32, src, i, Save.origin(S.blank(slots), i))
  (S.initial.saves(slots, i), (%e : N.lt(U32.to_nat(_), limit); fit))

def live(xs: List<&2, R.Th>, +slots: Nat, +i: U32, +limit: U32, +bound: N.le(Nat.add(U32.to_nat(i), Same.count(xs)), U32.to_nat(limit))) ->
    Live(slots, U32.to_nat(limit), R.sym.ths(xs, slots, i)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{R.Th{_, _}, +t}:
      +n = U32.to_nat(i)
      +m = U32.to_nat(limit)
      +rem = Same.count(t)
      +room = Same.span.head(n, rem, m, bound)
      +step = Packed.add_one_nat(i, N.lt_of_le_of_lt(1n+n, m, L.pow2(32n), N.succ_le_of_lt(n, m, room), L.u32_to_nat_lt(limit)))
      (Shape.fresh(slots, i), (source(slots, i, m, room), live(t, slots, (i + 1 : U32), limit,
        (%Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+n, step) : N.le(Nat.add(_, rem), m); Same.span.next(n, rem, m, bound)))))

def index.nonzero(+i: U32, +inc: U32, e: {U32.to_nat(inc) == 1n+U32.to_nat(i) : Nat}) -> {U32.is_eq(inc, 0) == False{} : Bool}:
  Word.ne.gt(inc, 0, Word.u32.lt(0, inc,
    (%Equal.sym(Nat, U32.to_nat(inc), 1n+U32.to_nat(i), e) : N.lt(0n, _); {==})))

def replay.hit.some(+cs: List<&2, Maybe<&2, U32>>, +ths: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32,
    +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +limit: U32, witness: Source(U32.to_nat(limit), cs)) ->
    {R.replay.best(U32.is_eq(R.sym.hit(True{}, Some{cs}), 0), R.sym.hit(True{}, Some{cs}), ths, init, prior) ==
      best(True{}, C.Env{ths, init, pos}, Some{cs}, prior) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  (saves, fit) = witness
  +i = R.sym.src(cs)
  +k = (i + 1 : U32)
  +bound = N.lt_of_le_of_lt(1n+U32.to_nat(i), U32.to_nat(limit), L.pow2(32n),
    N.succ_le_of_lt(U32.to_nat(i), U32.to_nat(limit), fit), L.u32_to_nat_lt(limit))
  +step = Packed.add_one_nat(i, bound)
  %Equal.sym(Bool, U32.is_eq(k, 0), False{}, index.nonzero(i, k, step)) :
    {R.replay.best(_, k, ths, init, prior) == Some{Shape.caps.put(cs, ths, init, pos)} : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  %Equal.sym(U32, (k - 1 : U32), i, Packed.sub_add_one.of(i, k, 1, step, {==})) :
    {Some{R.caps.of(_, ths, init)} == Some{Shape.caps.put(cs, ths, init, pos)} : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  %Equal.sym(List<&2, U32>, R.sym.saves(cs, 0), Nil{}, saves) :
    {Some{R.caps.of(i, ths, init)} == Some{R.saves.put(_, R.caps.of(i, ths, init), pos)} : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  {==}

def replay.hit(stop: Bool, m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +ths: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>,
    +pos: U32, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +limit: U32, valid: Winner(U32.to_nat(limit), stop, m)) ->
    {R.replay.best(U32.is_eq(R.sym.hit(stop, m), 0), R.sym.hit(stop, m), ths, init, prior) ==
      best(stop, C.Env{ths, init, pos}, m, prior) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match stop m:
    case False{} _:
      {==}
    case True{} Some{cs}:
      replay.hit.some(cs, ths, init, pos, prior, limit, valid)
    case True{} None{}:
      Empty.absurd({prior == None{} : Maybe<&2, List<&2, Maybe<&2, U32>>>}, valid)

def original(+ths: List<&2, R.Th>, +slots: Nat, +last: U32, +lastEq: {last == R.seed.id() : U32},
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, fit: N.le(Same.count(ths), U32.to_nat(last))) ->
    {C.threads(C.Env{ths, init, pos}, R.sym.ths(ths, slots, 0)) == ths : List<&2, R.Th>}:
  +env = {C.Env{ths, init, pos} : C.Env}
  +sym = R.sym.ths(ths, slots, 0)
  Equal.trans(List<&2, R.Th>, C.threads(env, sym), C.replay(env, sym), ths,
    Equal.sym(List<&2, R.Th>, C.replay(env, sym), C.threads(env, sym), C.replay.agrees(env, sym)),
    S.threads(ths, slots, 0, ths, init, pos, last, lastEq, Same.suffix.zero(ths), Same.span.zero(Same.count(ths), last, fit)))

# The exact scan used by learn has the same live successors and winning
# capture as the real scan, before the new-position epsilon closure.
def learned(+ths: List<&2, R.Th>, +slots: Nat, +last: U32, +lastEq: {last == R.seed.id() : U32},
    +prog: R.Trie<R.Inst>, +x: U32, +any: Bool, +init: List<&2, Maybe<&2, U32>>, +pos: U32,
    +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, fit: N.le(Same.count(ths), U32.to_nat(last))) ->
    {state(C.Env{ths, init, pos}, prior,
      R.scan(R.sym.ths(ths, slots, 0), prog, Some{Chr{x}}, any, R.Sc{Nil{}, R.sym.best(prior), False{}})) ==
      R.scan(ths, prog, Some{Chr{x}}, any, R.Sc{Nil{}, prior, False{}}) : R.Sc}:
  +env = {C.Env{ths, init, pos} : C.Env}
  +sym = R.sym.ths(ths, slots, 0)
  +sc = {R.Sc{Nil{}, R.sym.best(prior), False{}} : R.Sc}
  +real = {R.Sc{Nil{}, prior, False{}} : R.Sc}
  +c = {Some{Chr{x}} : Maybe<&2, Char>}
  Equal.trans(R.Sc, state(env, prior, R.scan(sym, prog, c, any, sc)),
    R.scan(C.threads(env, sym), prog, c, any, real), R.scan(ths, prog, c, any, real),
    scan(sym, env, prior, any, x, prog, sc),
    Equal.cong(List<&2, R.Th>, R.Sc, bs => R.scan(bs, prog, c, any, real),
      C.threads(env, sym), ths, original(ths, slots, last, lastEq, init, pos, fit)))

def learned.valid(+ths: List<&2, R.Th>, +slots: Nat, +last: U32, +prog: R.Trie<R.Inst>, +x: U32, +any: Bool,
    +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, fit: N.le(Same.count(ths), U32.to_nat(last))) ->
    Valid(slots, U32.to_nat(last), R.scan(R.sym.ths(ths, slots, 0), prog, Some{Chr{x}}, any, R.Sc{Nil{}, R.sym.best(prior), False{}})):
  scan.valid(R.sym.ths(ths, slots, 0), slots, U32.to_nat(last), x, any, prog, R.Sc{Nil{}, R.sym.best(prior), False{}},
    live(ths, slots, 0, last, Same.span.zero(Same.count(ths), last, fit)), (Unit{}, Unit{}))
