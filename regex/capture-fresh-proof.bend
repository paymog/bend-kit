import Base
import ./regex.bend as R
import ./capture-close-proof.bend as Close
import ./capture-learn-proof.bend as Learn
import ./capture-origin-proof.bend as Origin
import ./capture-same-proof.bend as Same
import ./capture-scan-proof.bend as Scan
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def empty() -> R.Sc:
  R.Sc{Nil{}, None{}, False{}}

def EmptyScan(sc: R.Sc) -> Data:
  match sc:
    case R.Sc{Nil{}, None{}, False{}}:
      Unit
    case _:
      Empty

def stopped(sc: R.Sc) -> Bool:
  R.Sc{_, _, stop} = sc
  stop

def nonempty(sc: R.Sc) -> Bool:
  match sc:
    case R.Sc{Nil{}, _, _}:
      False{}
    case R.Sc{Con{_, _}, _, _}:
      True{}

def empty.projected(+env: Close.Env, prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, sc: R.Sc,
    pending: Learn.Pending(Learn.seen(prior), sc), eq: {Scan.state(env, prior, sc) == empty() : R.Sc}) -> {sc == empty() : R.Sc}:
  match prior sc:
    case None{} R.Sc{Nil{}, None{}, False{}}:
      {==}
    case None{} R.Sc{Nil{}, Some{+caps}, False{}}:
      Empty.absurd({R.Sc{Nil{}, Some{caps}, False{}} == empty() : R.Sc}, B.true_ne_false()(pending))
    case None{} R.Sc{Nil{}, +m, True{}}:
      Empty.absurd({R.Sc{Nil{}, m, True{}} == empty() : R.Sc},
        B.true_ne_false()(Equal.cong(R.Sc, Bool, stopped, Scan.state(env, None{}, R.Sc{Nil{}, m, True{}}), empty(), eq)))
    case Some{+prior} R.Sc{Nil{}, +m, False{}}:
      Empty.absurd({R.Sc{Nil{}, m, False{}} == empty() : R.Sc},
        (%Equal.sym(R.Sc, Scan.state(env, Some{prior}, R.Sc{Nil{}, m, False{}}), empty(), eq) : EmptyScan(_); Unit{}))
    case Some{+prior} R.Sc{Nil{}, +m, True{}}:
      Empty.absurd({R.Sc{Nil{}, m, True{}} == empty() : R.Sc},
        B.true_ne_false()(Equal.cong(R.Sc, Bool, stopped, Scan.state(env, Some{prior}, R.Sc{Nil{}, m, True{}}), empty(), eq)))
    case +prior R.Sc{Con{R.Th{+pc, +cs}, +rest}, +m, +stop}:
      +sc0 = {R.Sc{R.Th{pc, cs} <> rest, m, stop} : R.Sc}
      Empty.absurd({sc0 == empty() : R.Sc},
        B.true_ne_false()(Equal.cong(R.Sc, Bool, nonempty, Scan.state(env, prior, sc0), empty(), eq)))

def seen.empty(+env: Close.Env, prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, sc: R.Sc,
    +pending: Learn.Pending(Learn.seen(prior), sc), eq: {Scan.state(env, prior, sc) == empty() : R.Sc}) -> {Learn.seen(prior) == False{} : Bool}:
  match prior:
    case None{}:
      {==}
    case Some{+caps}:
      exact = empty.projected(env, Some{caps}, sc, pending, eq)
      bad : {False{} == True{} : Bool} = (%exact : Learn.Pending(True{}, _); pending)
      Empty.absurd({True{} == False{} : Bool}, B.false_ne_true()(bad))

def origin.seed(is_seed: Bool, +src: U32, valid: Origin.Source(is_seed, 0n, src)) -> {is_seed == True{} : Bool}:
  match is_seed:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, N.lt_zero(U32.to_nat(src))(valid))

def all.seed(ops: List<&2, R.Op>, live: Origin.Sources(ops, 0n)) -> {R.sym.fresh(ops) == True{} : Bool}:
  match ops:
    case Nil{}:
      {==}
    case Con{R.Op{+src, +pc, +saves}, +tail}:
      (head, rest) = live
      %Equal.sym(Bool, U32.is_eq(src, R.seed.id()), True{}, origin.seed(U32.is_eq(src, R.seed.id()), src, head)) :
        {(_ && R.sym.fresh(tail)) == True{} : Bool}
      all.seed(tail, rest)

def flag(lr: R.Lr) -> Bool:
  R.Lr{_, _, _, fresh} = lr
  fresh

def close.empty(+slots: Nat, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, code: Close.Code(slots, prog)) ->
    {flag(R.sym.close(empty(), False{}, prog, fuel, slots, c)) == True{} : Bool}:
  +cap = R.sym.caps(slots, R.seed.id())
  +cx = {Some{Chr{c}} : Maybe<&2, Char>}
  +out = Learn.closed(fuel, prog, 0, c, None{}, Nil{}, cap)
  %Equal.sym(R.Vm, R.run.close(empty(), prog, fuel, cap, None{}, 0, cx, cx), R.Vm{out, None{}},
    Learn.close.off(fuel, prog, 0, c, None{}, Nil{}, cap)) : {flag(R.sym.lr(0, False{}, _)) == True{} : Bool}
  all.seed(R.sym.outs(out), Origin.outs(out, 0n, Origin.learned.out(slots, 0n, prog, fuel, c, Nil{}, None{}, Unit{}, Unit{}, code)))

# If the real scan has no successors or winning capture, the learned closure
# starts from only the fresh seed. No cached operation can name a live source.
def learned.empty(+xs: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +last: U32,
    last.eq: {last == R.seed.id() : U32}, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +any: Bool, +pos: U32,
    +init: List<&2, Maybe<&2, U32>>, fit: N.le(Same.count(xs), U32.to_nat(last)), code: Close.Code(slots, prog),
    e: {R.scan(xs, prog, Some{Chr{c}}, any, R.Sc{Nil{}, prior, False{}}) == empty() : R.Sc}) ->
    {flag(R.learn(R.Vm{xs, prior}, c, prog, fuel, slots, any)) == True{} : Bool}:
  +env = {Close.Env{xs, init, pos} : Close.Env}
  +st = {R.Sc{Nil{}, R.sym.best(prior), False{}} : R.Sc}
  +sym = R.sym.ths(xs, slots, 0)
  +sc = R.scan(sym, prog, Some{Chr{c}}, any, st)
  +observed = Equal.trans(R.Sc, Scan.state(env, prior, sc), R.scan(xs, prog, Some{Chr{c}}, any, R.Sc{Nil{}, prior, False{}}), empty(),
    Scan.learned(xs, slots, last, last.eq, prog, c, any, init, pos, prior, fit), e)
  +pending = Learn.pending.scan(sym, Learn.seen(prior), st, prog, c, any, Learn.pending.initial(prior))
  %Equal.sym(R.Sc, sc, empty(), empty.projected(env, prior, sc, pending, observed)) :
    {flag(R.sym.close(_, Learn.seen(prior), prog, fuel, slots, c)) == True{} : Bool}
  %Equal.sym(Bool, Learn.seen(prior), False{}, seen.empty(env, prior, sc, pending, observed)) :
    {flag(R.sym.close(empty(), _, prog, fuel, slots, c)) == True{} : Bool}
  close.empty(slots, prog, fuel, c, code)

def items(sc: R.Sc) -> List<&2, R.Th>:
  R.Sc{xs, _, _} = sc
  xs

def best(sc: R.Sc) -> Maybe<&2, List<&2, Maybe<&2, U32>>>:
  R.Sc{_, m, _} = sc
  m

def Active(+sc: R.Sc, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>) -> Data:
  {R.seed.skip(items(sc), best(sc), start, next) == False{} : Bool}

def EmptySkip(+sc: R.Sc, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>) -> Data:
  +Sigma<{sc == empty() : R.Sc}, _ => {R.seed.skip(Nil{}, None{}, start, next) == True{} : Bool}>

def classify.empty(skip: Bool, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>,
    exact: {R.seed.skip(Nil{}, None{}, start, next) == skip : Bool}) ->
    Active(empty(), start, next) | EmptySkip(empty(), start, next):
  match skip:
    case False{}:
      Inl{exact}
    case True{}:
      Inr{({==}, exact)}

def or.true(b: Bool) -> {(b || True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def classify(sc: R.Sc, +prior: Bool, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>, pending: Learn.Pending(prior, sc)) ->
    Active(sc, start, next) | EmptySkip(sc, start, next):
  match sc:
    case R.Sc{Nil{}, None{}, False{}}:
      classify.empty(R.seed.skip(Nil{}, None{}, start, next), start, next, {==})
    case R.Sc{Nil{}, None{}, True{}}:
      +bad = or.true(prior)
      Empty.absurd(Active(R.Sc{Nil{}, None{}, True{}}, start, next) | EmptySkip(R.Sc{Nil{}, None{}, True{}}, start, next),
        B.false_ne_true()((%bad : {False{} == _ : Bool}; pending)))
    case R.Sc{Nil{}, Some{_}, _}:
      Inl{{==}}
    case R.Sc{Con{_, _}, _, _}:
      Inl{{==}}

def pending.real(prior: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Learn.Pending(Learn.seen(prior), R.Sc{Nil{}, prior, False{}}):
  match prior:
    case None{}:
      {==}
    case Some{_}:
      {==}
