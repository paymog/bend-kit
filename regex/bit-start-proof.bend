import Base
import ./regex.bend as R
import ./bit-boundary-proof.bend as Boundary
import ./bit-dfa-context-proof.bend as Dfa
import ./bit-idle-proof.bend as Idle
import ./bit-projection-proof.bend as P
import ./bit-round-proof.bend as Bit
import ./bit-run-proof.bend as Run
import ./bit-seed-order-proof.bend as Order
import ./closure-coverage-proof.bend as C
import ./closure-observe-proof.bend as O
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-search-proof.bend as Search
import ./emit-target-proof.bend as Target
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def context(+xs: List<&2, R.Inst>, +k: U32, +next: Maybe<&2, Char>) -> C.Context:
  C.Context{xs, R.dk.prev(k), next}

def interior(+xs: List<&2, R.Inst>, +k: U32) -> R.Ew:
  O.row(context(xs, k, Run.dummy()), 0)

def eof(+xs: List<&2, R.Inst>, +k: U32) -> R.Ew:
  O.row(context(xs, k, None{}), 0)

def init(+xs: List<&2, R.Inst>, +k: U32, +fin: Bool) -> R.Bs:
  R.Bs{R.Ew.mask(interior(xs, k)), fin, R.Ew.hit(eof(xs, k))}

def initial.mask(n: Nat, +i: Nat, +xs: List<&2, R.Inst>, +k: U32, +tags: Search.TagsWith(2n, Dfa.program(xs)), +fit: N.le(Nat.add(i, n), 32n)) ->
    Run.Table(n, i, Dfa.ready(xs, R.dk.key(k, Nil{}), Run.dummy()), Dfa.program(xs), R.Ew.mask(interior(xs, k))):
  match n:
    case 0n:
      Unit{}
    case 1n+ +j:
      +end = Nat.add(i, 1n+j)
      +inside = N.lt_of_lt_of_le(i, end, 32n,
        (%Equal.sym(Nat, end, 1n+Nat.add(i, j), N.add_succ(i, j)) : N.lt(i, _);
          N.lt_of_le_of_lt(i, Nat.add(i, j), 1n+Nat.add(i, j), N.le_add_right(i, j), N.lt_succ_self(Nat.add(i, j)))), fit)
      (O.row.agrees(context(xs, k, Run.dummy()), 0, 0, O.Consume{i}, inside, tags),
        initial.mask(j, 1n+i, xs, k, tags, (%N.add_succ(i, j) : N.le(_, 32n); fit)))

def initial(+xs: List<&2, R.Inst>, +k: U32, +fin: Bool, +tags: Search.TagsWith(2n, Dfa.program(xs)),
    old: {fin == R.Ew.hit(interior(xs, k)) : Bool}) -> Run.State(xs, R.dk.key(k, Nil{}), init(xs, k, fin)):
  +key = R.dk.key(k, Nil{})
  +yes = R.Ew.hit(interior(xs, k))
  (initial.mask(32n, 0n, xs, k, tags, N.le_refl(32n)),
    (Equal.trans(Bool, fin, yes, Run.observation(xs, key, Bit.Interior{}), old, O.row.agrees(context(xs, k, Run.dummy()), 0, 0, O.Accept{}, Unit{}, tags)),
      O.row.agrees(context(xs, k, None{}), 0, 0, O.Accept{}, Unit{}, tags)))

def start.done(s: String, +xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +cur: U32, +final: Bool) ->
    {R.bits.run(s, R.bits.sets(xs, Dfa.fuel(xs), Dfa.program(xs), 0), start, Idle.atn(xs), Idle.hit1(xs), R.Bs{cur, True{}, final}) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{_}, _}:
      {==}

def trace.done.use(s: String, +xs: List<&2, R.Inst>, +code: C.Code(C.Context{xs, None{}, None{}}), +zero: Target.At(Dfa.size(xs), 0),
    +tags: Search.TagsWith(2n, Dfa.program(xs)), +yes: {Run.observation(xs, R.dk.key(0, Nil{}), Bit.Interior{}) == True{} : Bool}) ->
    {Trace.trace(s, R.dk.key(0, Nil{}), Dfa.program(xs), Dfa.fuel(xs), False{}) == True{} : Bool}:
  match s:
    case SNil{}:
      +key = R.dk.key(0, Nil{})
      Boundary.eof(xs, key, 0, code, Order.initial.budget(Dfa.size(xs), zero), tags,
        Equal.trans(Bool, R.dt.hit(Run.round(xs, key, 0)), Run.observation(xs, key, Bit.Interior{}), True{}, Dfa.hit(xs, key, Run.dummy()), yes))
    case SCon{Chr{+c}, +tail}:
      +key = R.dk.key(0, Nil{})
      Trace.hit(tail, c, key, Dfa.program(xs), Dfa.fuel(xs), False{},
        Equal.trans(Bool, R.dt.hit(Run.round(xs, key, c)), Run.observation(xs, key, Bit.Interior{}), True{}, Run.inside.hit(xs, key, c, tags), yes))

def trace.done(s: String, +xs: List<&2, R.Inst>, +code: C.Code(C.Context{xs, None{}, None{}}), +zero: Target.At(Dfa.size(xs), 0),
    +tags: Search.TagsWith(2n, Dfa.program(xs)), +yes: {R.Ew.hit(interior(xs, 0)) == True{} : Bool}) ->
    {Trace.trace(s, R.dk.key(0, Nil{}), Dfa.program(xs), Dfa.fuel(xs), False{}) == True{} : Bool}:
  +key = R.dk.key(0, Nil{})
  +seen = Run.observation(xs, key, Bit.Interior{})
  +valid = O.row.agrees(context(xs, 0, Run.dummy()), 0, 0, O.Accept{}, Unit{}, tags)
  +obs = Equal.trans(Bool, seen, R.Ew.hit(interior(xs, 0)), True{}, Equal.sym(Bool, R.Ew.hit(interior(xs, 0)), seen, valid), yes)
  trace.done.use(s, xs, code, zero, tags, obs)

def silent(hit: Bool, +xs: List<&2, R.Inst>, code: C.Code(C.Context{xs, None{}, None{}}), zero: Target.At(Dfa.size(xs), 0),
    tags: Search.TagsWith(2n, Dfa.program(xs)), eq: {Idle.hitn(xs) == hit : Bool}, miss: {R.Ew.hit(interior(xs, 0)) == False{} : Bool}) ->
    {False{} == Idle.hitn(xs) : Bool}:
  match hit:
    case False{}:
      Equal.sym(Bool, Idle.hitn(xs), False{}, eq)
    case True{}:
      Empty.absurd({False{} == Idle.hitn(xs) : Bool},
        B.false_ne_true()(Equal.trans(Bool, False{}, R.Ew.hit(interior(xs, 0)), True{},
          Equal.sym(Bool, R.Ew.hit(interior(xs, 0)), False{}, miss), Boundary.begin(xs, code, zero, tags, eq))))

def bits(+xs: List<&2, R.Inst>) -> R.Bits:
  +w = interior(xs, 0)
  R.Bits{R.bits.sets(xs, Dfa.fuel(xs), Dfa.program(xs), 0), R.Ew.mask(w), R.Ew.hit(w), R.Ew.hit(eof(xs, 0)), Idle.atn(xs), Idle.hit1(xs)}

def begin.case(hit: Bool, +xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +s: String, +code: C.Code(C.Context{xs, None{}, None{}}),
    +zero: Target.At(Dfa.size(xs), 0), +tags: Search.TagsWith(2n, Dfa.program(xs)), origin: Run.Origin(xs, start),
    +ok: {R.Ew.hit(interior(xs, 0)) == hit : Bool}) ->
    {R.bits.run(s, R.bits.sets(xs, Dfa.fuel(xs), Dfa.program(xs), 0), start, Idle.atn(xs), Idle.hit1(xs), init(xs, 0, hit)) ==
      Trace.trace(s, R.dk.key(0, Nil{}), Dfa.program(xs), Dfa.fuel(xs), False{}) : Bool}:
  match hit:
    case True{}:
      +trace = Trace.trace(s, R.dk.key(0, Nil{}), Dfa.program(xs), Dfa.fuel(xs), False{})
      +out = R.bits.run(s, R.bits.sets(xs, Dfa.fuel(xs), Dfa.program(xs), 0), start, Idle.atn(xs), Idle.hit1(xs), init(xs, 0, True{}))
      Equal.trans(Bool, out, True{}, trace, start.done(s, xs, start, R.Ew.mask(interior(xs, 0)), R.Ew.hit(eof(xs, 0))),
        Equal.sym(Bool, trace, True{}, trace.done(s, xs, code, zero, tags, ok)))
    case False{}:
      +key = R.dk.key(0, Nil{})
      +no = silent(Idle.hitn(xs), xs, code, zero, tags, {==}, ok)
      Run.run(s, init(xs, 0, False{}), xs, start, key, (code, (zero, (tags, (no, origin)))), Order.initial.budget(Dfa.size(xs), zero),
        initial(xs, 0, False{}, tags, Equal.sym(Bool, R.Ew.hit(interior(xs, 0)), False{}, ok)))

def begin(+xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +s: String, code: C.Code(C.Context{xs, None{}, None{}}),
    zero: Target.At(Dfa.size(xs), 0), tags: Search.TagsWith(2n, Dfa.program(xs)), origin: Run.Origin(xs, start)) ->
    {R.bits.is_match(bits(xs), start, 0, s) == Trace.trace(s, R.dk.key(0, Nil{}), Dfa.program(xs), Dfa.fuel(xs), False{}) : Bool}:
  begin.case(R.Ew.hit(interior(xs, 0)), xs, start, s, code, zero, tags, origin, {==})

def restart(+xs: List<&2, R.Inst>, +start: Maybe<&2, List<&2, R.Inst>>, +p: U32, +s: String, +code: C.Code(C.Context{xs, None{}, None{}}),
    +zero: Target.At(Dfa.size(xs), 0), +tags: Search.TagsWith(2n, Dfa.program(xs)), +quiet: {False{} == Idle.hitn(xs) : Bool},
    origin: Run.Origin(xs, start), p_nonzero: {U32.is_eq(p, 0) == False{} : Bool}) ->
    {R.bits.is_match(bits(xs), start, p, s) == Trace.trace(s, R.dk.key(1, Nil{}), Dfa.program(xs), Dfa.fuel(xs), False{}) : Bool}:
  +w = interior(xs, 0)
  +rows = R.bits.sets(xs, Dfa.fuel(xs), Dfa.program(xs), 0)
  +want = Trace.trace(s, R.dk.key(1, Nil{}), Dfa.program(xs), Dfa.fuel(xs), False{})
  %Equal.sym(Bool, U32.is_eq(p, 0), False{}, p_nonzero) :
    {R.bits.run(s, rows, start, Idle.atn(xs), Idle.hit1(xs), R.Bs{Bool.pick(U32, _, R.Ew.mask(w), Idle.atn(xs)),
      Bool.pick(Bool, _, R.Ew.hit(w), False{}), Bool.pick(Bool, _, R.Ew.hit(eof(xs, 0)), Idle.hit1(xs))}) == want : Bool}
  Run.run(s, Idle.acc(xs), xs, start, R.dk.key(1, Nil{}), (code, (zero, (tags, (quiet, origin)))), Order.initial.budget(Dfa.size(xs), zero),
    initial(xs, 1, False{}, tags, quiet))
