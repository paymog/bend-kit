import Base
import ./regex.bend as R
import ./bit-dfa-context-proof.bend as Dfa
import ./bit-boundary-proof.bend as Boundary
import ./bit-idle-proof.bend as Idle
import ./bit-projection-proof.bend as P
import ./bit-round-proof.bend as Bit
import ./bit-scan-proof.bend as Scan
import ./bit-seed-order-proof.bend as Order
import ./closure-coverage-proof.bend as C
import ./closure-drain-proof.bend as Drain
import ./closure-observe-proof.bend as O
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-first-proof.bend as First
import ./dfa-search-proof.bend as Search
import ./emit-target-proof.bend as Target
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def Table(bits: Nat, +i: Nat, +rs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +cur: U32) -> Data:
  match bits:
    case 0n:
      Unit
    case 1n+n:
      +Sigma<{P.observed(i, cur) == O.observed(R.vm.pcs(rs), prog, O.Consume{i}) : Bool}, _ => Table(n, 1n+i, rs, prog, cur)>

def bit.at(+n: Nat, j: Nat, +i: Nat, +rs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +cur: U32,
    +fit: N.lt(j, 1n+n), table: Table(1n+n, i, rs, prog, cur),
    rest: @k:Nat -> N.lt(k, n) -> Table(n, 1n+i, rs, prog, cur) ->
      {P.observed(Nat.add(1n+i, k), cur) == O.observed(R.vm.pcs(rs), prog, O.Consume{Nat.add(1n+i, k)}) : Bool}) ->
    {P.observed(Nat.add(i, j), cur) == O.observed(R.vm.pcs(rs), prog, O.Consume{Nat.add(i, j)}) : Bool}:
  match j:
    case 0n:
      (head, _) = table
      %Equal.sym(Nat, Nat.add(i, 0n), i, N.add_zero(i)) :
        {P.observed(_, cur) == O.observed(R.vm.pcs(rs), prog, O.Consume{_}) : Bool}
      head
    case 1n+ +k:
      (_, tail) = table
      +old = Nat.add(i, 1n+k)
      +new = Nat.add(1n+i, k)
      %Equal.sym(Nat, old, new, N.add_succ(i, k)) :
        {P.observed(_, cur) == O.observed(R.vm.pcs(rs), prog, O.Consume{_}) : Bool}
      rest(k, fit, tail)

def lookup(n: Nat, +j: Nat, +i: Nat, +rs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +cur: U32, fit: N.lt(j, n), table: Table(n, i, rs, prog, cur)) ->
    {P.observed(Nat.add(i, j), cur) == O.observed(R.vm.pcs(rs), prog, O.Consume{Nat.add(i, j)}) : Bool}:
  match n:
    case 0n:
      Empty.absurd({P.observed(Nat.add(i, j), cur) == O.observed(R.vm.pcs(rs), prog, O.Consume{Nat.add(i, j)}) : Bool}, N.lt_zero(j)(fit))
    case 1n+ +k:
      bit.at(k, j, i, rs, prog, cur, fit, table, f => inside => tail => lookup(k, f, 1n+i, rs, prog, cur, inside, tail))

def layout(+rs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +cur: U32, table: Table(32n, 0n, rs, prog, cur)) -> Scan.MaskOf(rs, prog, cur):
  j => fit => lookup(32n, j, 0n, rs, prog, cur, fit, table)

def dummy() -> Maybe<&2, Char>:
  Some{Chr{0}}

def observation(+xs: List<&2, R.Inst>, +key: R.Sk, +view: Bit.View) -> Bool:
  O.observed(R.vm.pcs(Dfa.ready(xs, key, Scan.next.char(view))), Dfa.program(xs), Scan.query(view))

def current(+xs: List<&2, R.Inst>, +key: R.Sk, +c: U32, tags: Search.TagsWith(2n, Dfa.program(xs))) ->
    {Dfa.ready(xs, key, Some{Chr{c}}) == Dfa.ready(xs, key, dummy()) : List<&2, R.Th>}:
  +prev = R.dk.prev(R.dk.kind(key))
  Search.close.with(Dfa.fuel(xs), False{}, Dfa.program(xs), 0, prev, prev, Some{Chr{c}}, dummy(),
    R.Cl{R.dk.ths(R.dk.pcs(key)), R.TTip{}, Nil{}}, tags, {==}, {==})

def origin.of(re: R.Regex) -> R.Trie<R.Inst> & Nat & Maybe<&2, List<&2, R.Inst>>:
  R.Regex{prog, fuel, _, start, _, _, _, _, _, _, _, _, _} = re
  (prog, (fuel, start))

def Origin(+xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>) -> Data:
  +Sigma<String, pat => +Sigma<R.Regex, re => +Sigma<{R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, _ =>
    {origin.of(re) == (Dfa.program(xs), (Dfa.fuel(xs), start)) : R.Trie<R.Inst> & Nat & Maybe<&2, List<&2, R.Inst>>}>>>

def Missed(origin: R.Trie<R.Inst> & Nat & Maybe<&2, List<&2, R.Inst>>, +c: U32) -> Type:
  (prog, (fuel, start)) = origin
  Idle.Missed(start, prog, fuel, c)

def missed.use(re: R.Regex, +xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +c: U32,
    same: {origin.of(re) == (Dfa.program(xs), (Dfa.fuel(xs), start)) : R.Trie<R.Inst> & Nat & Maybe<&2, List<&2, R.Inst>>},
    cert: Idle.Compiled(Some{re}, c)) -> Idle.Missed(start, Dfa.program(xs), Dfa.fuel(xs), c):
  R.Regex{prog, fuel, _, sets, _, _, _, _, _, _, _, _, _} = re
  %same : Missed(_, c)
  cert

def missed(+xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +c: U32, origin: Origin(xs, start)) ->
    Idle.Missed(start, Dfa.program(xs), Dfa.fuel(xs), c):
  (+pat, (+re, (ok, same))) = origin
  missed.use(re, xs, start, c, same, (%ok : Idle.Compiled(_, c); Idle.compile(pat, c)))

def skip.use(+xs: List<&2, R.Inst>, +view: Bit.View, +cur: U32, +c: U32, +code: C.Code(C.Context{xs, None{}, None{}}),
    +zero: Target.At(Dfa.size(xs), 0), +tags: Search.TagsWith(2n, Dfa.program(xs)), +fit: O.Fit(Scan.query(view)), +silent: {False{} == Idle.hitn(xs) : Bool},
    why: +Sigma<{cur == Idle.atn(xs) : U32}, _ => First.NoScan(Dfa.program(xs), Dfa.fuel(xs), 0, R.dk.prev(1), Some{Chr{c}}, True{}, Nil{})>) ->
    {Bit.see(view, Idle.acc(xs)) == Scan.outcome(xs, view, cur, c, Idle.acc(xs)) : Bool}:
  (eq, none) = why
  %Equal.sym(U32, cur, Idle.atn(xs), eq) : {Bit.see(view, Idle.acc(xs)) == Scan.outcome(xs, view, _, c, Idle.acc(xs)) : Bool}
  Equal.sym(Bool, Scan.outcome(xs, view, Idle.atn(xs), c, Idle.acc(xs)), Bit.see(view, Idle.acc(xs)), Idle.skipped(xs, c, view, code, zero, tags, fit, silent, none))

def go(idle: Bool, +xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +view: Bit.View, +cur: U32, +c: U32,
    code: C.Code(C.Context{xs, None{}, None{}}), zero: Target.At(Dfa.size(xs), 0), tags: Search.TagsWith(2n, Dfa.program(xs)), fit: O.Fit(Scan.query(view)),
    silent: {False{} == Idle.hitn(xs) : Bool}, origin: Origin(xs, start), used: {R.bits.idle(start, cur, Idle.atn(xs), c) == idle : Bool}) ->
    {Bit.see(view, R.bits.go(idle, R.bits.sets(xs, Dfa.fuel(xs), Dfa.program(xs), 0), Idle.atn(xs), Idle.hit1(xs), cur, c)) ==
      Scan.outcome(xs, view, cur, c, Idle.acc(xs)) : Bool}:
  match idle:
    case False{}:
      {==}
    case True{}:
      skip.use(xs, view, cur, c, code, zero, tags, fit, silent, Idle.miss(start, xs, cur, c, missed(xs, start, c, origin), used))

def mask(st: R.Bs) -> U32:
  R.Bs{cur, _, _} = st
  cur

def mask.see(st: R.Bs, +i: Nat) -> {P.observed(i, mask(st)) == Bit.see(Bit.Mask{i}, st) : Bool}:
  match st:
    case R.Bs{_, _, _}:
      {==}

def State(+xs: List<&2, R.Inst>, +key: R.Sk, +st: R.Bs) -> Data:
  +Sigma<Table(32n, 0n, Dfa.ready(xs, key, dummy()), Dfa.program(xs), mask(st)), _ =>
    +Sigma<{Bit.see(Bit.Interior{}, st) == observation(xs, key, Bit.Interior{}) : Bool}, _ =>
      {Bit.see(Bit.End{}, st) == observation(xs, key, Bit.End{}) : Bool}>>

def round(+xs: List<&2, R.Inst>, +key: R.Sk, +c: U32) -> R.Dt:
  R.dfa.go(Dfa.program(xs), Dfa.fuel(xs), key, Some{Chr{c}})

def dest(+xs: List<&2, R.Inst>, +key: R.Sk, +c: U32) -> R.Sk:
  R.dk.key(1, R.dt.pcs(round(xs, key, c)))

def update(+xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +cur: U32, +c: U32) -> R.Bs:
  R.bits.go(R.bits.idle(start, cur, Idle.atn(xs), c), R.bits.sets(xs, Dfa.fuel(xs), Dfa.program(xs), 0), Idle.atn(xs), Idle.hit1(xs), cur, c)

def inside.hit(+xs: List<&2, R.Inst>, +key: R.Sk, +c: U32, tags: Search.TagsWith(2n, Dfa.program(xs))) ->
    {R.dt.hit(round(xs, key, c)) == observation(xs, key, Bit.Interior{}) : Bool}:
  Equal.trans(Bool, R.dt.hit(round(xs, key, c)), O.observed(R.vm.pcs(Dfa.ready(xs, key, Some{Chr{c}})), Dfa.program(xs), O.Accept{}),
    observation(xs, key, Bit.Interior{}), Dfa.hit(xs, key, Some{Chr{c}}),
    Equal.cong(List<&2, R.Th>, Bool, rs => O.observed(R.vm.pcs(rs), Dfa.program(xs), O.Accept{}),
      Dfa.ready(xs, key, Some{Chr{c}}), Dfa.ready(xs, key, dummy()), current(xs, key, c, tags)))

def layout.current(+xs: List<&2, R.Inst>, +key: R.Sk, +cur: U32, +c: U32, tags: Search.TagsWith(2n, Dfa.program(xs)),
    table: Table(32n, 0n, Dfa.ready(xs, key, dummy()), Dfa.program(xs), cur)) ->
    Scan.MaskOf(Dfa.ready(xs, key, Some{Chr{c}}), Dfa.program(xs), cur):
  %Equal.sym(List<&2, R.Th>, Dfa.ready(xs, key, Some{Chr{c}}), Dfa.ready(xs, key, dummy()), current(xs, key, c, tags)) :
    Scan.MaskOf(_, Dfa.program(xs), cur)
  layout(Dfa.ready(xs, key, dummy()), Dfa.program(xs), cur, table)

def Struct(+xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>) -> Data:
  +Sigma<C.Code(C.Context{xs, None{}, None{}}), _ => +Sigma<Target.At(Dfa.size(xs), 0), _ =>
    +Sigma<Search.TagsWith(2n, Dfa.program(xs)), _ => +Sigma<{False{} == Idle.hitn(xs) : Bool}, _ => Origin(xs, start)>>>>

def update.seen(+xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +key: R.Sk, +cur: U32, +c: U32, +view: Bit.View,
    struct: Struct(xs, start), live: Drain.Live(R.dk.ths(R.dk.pcs(key)), Dfa.size(xs)),
    table: Table(32n, 0n, Dfa.ready(xs, key, dummy()), Dfa.program(xs), cur), miss: {observation(xs, key, Bit.Interior{}) == False{} : Bool},
    +fit: O.Fit(Scan.query(view))) ->
    {Bit.see(view, update(xs, start, cur, c)) == observation(xs, dest(xs, key, c), view) : Bool}:
  (+code, (+zero, (+tags, (+silent, origin)))) = struct
  +here : Maybe<&2, Char> = Some{Chr{c}}
  +prog = Dfa.program(xs)
  +source = Scan.outcome(xs, view, cur, c, Idle.acc(xs))
  +hit = R.dt.hit(round(xs, key, c))
  +rs = Dfa.ready(xs, key, here)
  +seen = O.observed(R.vm.pcs(rs), prog, O.Accept{})
  Equal.trans(Bool, Bit.see(view, update(xs, start, cur, c)), source, observation(xs, dest(xs, key, c), view),
    go(R.bits.idle(start, cur, Idle.atn(xs), c), xs, start, view, cur, c, code, zero, tags, fit, silent, origin, {==}),
    Dfa.step(xs, key, view, cur, c, Idle.acc(xs), Scan.next.char(view), code, zero, tags, live, layout.current(xs, key, cur, c, tags, table),
      Equal.trans(Bool, seen, hit, False{}, Equal.sym(Bool, hit, seen, Dfa.hit(xs, key, here)),
        Equal.trans(Bool, hit, observation(xs, key, Bit.Interior{}), False{}, inside.hit(xs, key, c, tags), miss)),
      Idle.accumulator(view, xs, c, silent), fit, {==}))

def next.mask(n: Nat, +i: Nat, +xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +key: R.Sk, +cur: U32, +c: U32,
    +struct: Struct(xs, start), +live: Drain.Live(R.dk.ths(R.dk.pcs(key)), Dfa.size(xs)),
    +table: Table(32n, 0n, Dfa.ready(xs, key, dummy()), Dfa.program(xs), cur), +miss: {observation(xs, key, Bit.Interior{}) == False{} : Bool},
    +fit: N.le(Nat.add(i, n), 32n)) ->
    Table(n, i, Dfa.ready(xs, dest(xs, key, c), dummy()), Dfa.program(xs), mask(update(xs, start, cur, c))):
  match n:
    case 0n:
      Unit{}
    case 1n+ +k:
      +end = Nat.add(i, 1n+k)
      +fits = N.lt_of_lt_of_le(i, end, 32n,
        (%Equal.sym(Nat, end, 1n+Nat.add(i, k), N.add_succ(i, k)) : N.lt(i, _);
          N.lt_of_le_of_lt(i, Nat.add(i, k), 1n+Nat.add(i, k), N.le_add_right(i, k), N.lt_succ_self(Nat.add(i, k)))),
        fit)
      +st = update(xs, start, cur, c)
      (Equal.trans(Bool, P.observed(i, mask(st)), Bit.see(Bit.Mask{i}, st), observation(xs, dest(xs, key, c), Bit.Mask{i}),
        mask.see(st, i), update.seen(xs, start, key, cur, c, Bit.Mask{i}, struct, live, table, miss, fits)),
        next.mask(k, 1n+i, xs, start, key, cur, c, struct, live, table, miss, (%N.add_succ(i, k) : N.le(_, 32n); fit)))

def next.state(+xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +key: R.Sk, +cur: U32, +c: U32,
    +struct: Struct(xs, start), +live: Drain.Live(R.dk.ths(R.dk.pcs(key)), Dfa.size(xs)),
    +table: Table(32n, 0n, Dfa.ready(xs, key, dummy()), Dfa.program(xs), cur), +miss: {observation(xs, key, Bit.Interior{}) == False{} : Bool}) ->
    State(xs, dest(xs, key, c), update(xs, start, cur, c)):
  (next.mask(32n, 0n, xs, start, key, cur, c, struct, live, table, miss, N.le_refl(32n)),
    (update.seen(xs, start, key, cur, c, Bit.Interior{}, struct, live, table, miss, Unit{}),
      update.seen(xs, start, key, cur, c, Bit.End{}, struct, live, table, miss, Unit{})))

def next.budget(+xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +key: R.Sk, +c: U32,
    struct: Struct(xs, start), live: Drain.Live(R.dk.ths(R.dk.pcs(key)), Dfa.size(xs))) ->
    Order.Budget(R.dk.ths(R.dk.pcs(dest(xs, key, c))), Dfa.size(xs)):
  (code, (zero, _)) = struct
  Dfa.next.budget(xs, key, c, code, zero, live)

def tags.of(+xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, struct: Struct(xs, start)) -> Search.TagsWith(2n, Dfa.program(xs)):
  (_, (_, (tags, _))) = struct
  tags

def eof.hit(+xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +key: R.Sk, struct: Struct(xs, start),
    budget: Order.Budget(R.dk.ths(R.dk.pcs(key)), Dfa.size(xs)), fin: {True{} == observation(xs, key, Bit.Interior{}) : Bool}) ->
    {True{} == R.dt.hit(R.dfa.go(Dfa.program(xs), Dfa.fuel(xs), key, None{})) : Bool}:
  (code, (_, (tags, _))) = struct
  +end = R.dt.hit(R.dfa.go(Dfa.program(xs), Dfa.fuel(xs), key, None{}))
  +inside = R.dt.hit(round(xs, key, 0))
  +obs = observation(xs, key, Bit.Interior{})
  Equal.sym(Bool, end, True{}, Boundary.eof(xs, key, 0, code, budget, tags,
    Equal.trans(Bool, inside, obs, True{}, Dfa.hit(xs, key, dummy()), Equal.sym(Bool, True{}, obs, fin))))

def run(s: String, st: R.Bs, +xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +key: R.Sk,
    +struct: Struct(xs, start), +budget: Order.Budget(R.dk.ths(R.dk.pcs(key)), Dfa.size(xs)), state: State(xs, key, st)) ->
    {R.bits.run(s, R.bits.sets(xs, Dfa.fuel(xs), Dfa.program(xs), 0), start, Idle.atn(xs), Idle.hit1(xs), st) ==
      Trace.trace(s, key, Dfa.program(xs), Dfa.fuel(xs), False{}) : Bool}:
  match s st:
    case SNil{} R.Bs{_, True{}, _}:
      (_, (fin, _)) = state
      eof.hit(xs, start, key, struct, budget, fin)
    case SNil{} R.Bs{_, False{}, +end}:
      (_, (_, eq)) = state
      Equal.trans(Bool, end, observation(xs, key, Bit.End{}), R.dt.hit(R.dfa.go(Dfa.program(xs), Dfa.fuel(xs), key, None{})), eq,
        Equal.sym(Bool, R.dt.hit(R.dfa.go(Dfa.program(xs), Dfa.fuel(xs), key, None{})), observation(xs, key, Bit.End{}), Dfa.hit(xs, key, None{})))
    case SCon{Chr{+c}, +t} R.Bs{_, True{}, _}:
      (_, (fin, _)) = state
      +obs = observation(xs, key, Bit.Interior{})
      +trace = Trace.trace(SCon{Chr{c}, t}, key, Dfa.program(xs), Dfa.fuel(xs), False{})
      Equal.sym(Bool, trace, True{}, Trace.hit(t, c, key, Dfa.program(xs), Dfa.fuel(xs), False{},
        Equal.trans(Bool, R.dt.hit(round(xs, key, c)), obs, True{}, inside.hit(xs, key, c, tags.of(xs, start, struct)), Equal.sym(Bool, True{}, obs, fin))))
    case SCon{Chr{+c}, +t} R.Bs{+cur, False{}, _}:
      (+table, (fin, _)) = state
      +obs = observation(xs, key, Bit.Interior{})
      +hit = R.dt.hit(round(xs, key, c))
      +next = dest(xs, key, c)
      +bits = R.bits.sets(xs, Dfa.fuel(xs), Dfa.program(xs), 0)
      +live = Dfa.seed.live(R.dk.ths(R.dk.pcs(key)), Dfa.size(xs), budget)
      +miss = Equal.sym(Bool, False{}, obs, fin)
      %Equal.sym(Bool, hit, False{}, Equal.trans(Bool, hit, obs, False{}, inside.hit(xs, key, c, tags.of(xs, start, struct)), miss)) :
        {R.bits.run(t, bits, start, Idle.atn(xs), Idle.hit1(xs), update(xs, start, cur, c)) == (_ || Trace.trace(t, next, Dfa.program(xs), Dfa.fuel(xs), False{})) : Bool}
      run(t, update(xs, start, cur, c), xs, start, next, struct, next.budget(xs, start, key, c, struct, live),
        next.state(xs, start, key, cur, c, struct, live, table, miss))
