import Base
import ./regex.bend as R
import ./capture-dfa-advance-proof.bend as Advance
import ./capture-dfa-reset-proof.bend as Reset
import ./capture-dfa-skip-proof.bend as Replay
import ./dfa-search-proof.bend as Search
import ./dfa-byte-loop-proof.bend as Loop
import ./dfa-byte-skip-proof.bend as Skip
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-idle-proof.bend as Idle
import ./dfa-learn-proof.bend as Learn
import ./dfa-idle-proof.bend as Rows
import ../lemmas/array.bend as T

# The saved index carries a scalar position *and* its exact capture answer.
def previous(origin: Loop.Restart) -> Maybe<&2, Char>:
  match origin:
    case Loop.Begin{}:
      None{}
    case Loop.After{+last}:
      Some{Chr{last}}

def Saved(+src: Input.Source, +e: Skip.Engine, +p: U32, +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer()) -> Data:
  +Sigma<Skip.Place, at => +Sigma<Loop.Restart, origin =>
    +Sigma<Loop.StartAt(origin, src, e, at), _ => +Sigma<{Skip.index(at) == p : U32}, _ =>
      {Replay.fresh(e, at, previous(origin), init) == want : Advance.Answer()}>>>>

def begin(+src: Input.Source, +e: Skip.Engine, +init: List<&2, Maybe<&2, U32>>) ->
    Saved(src, e, 0, init, Replay.fresh(e, Skip.Place{Input.source.whole(src), 0, 0, 0}, None{}, init)):
  (Skip.Place{Input.source.whole(src), 0, 0, 0}, (Loop.Begin{}, ({==}, ({==}, {==}))))

def after(+src: Input.Source, +e: Skip.Engine, +s: String, +q: U32, +j: U32, +c: U32, +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer(),
    at: Idle.Position(Input.source.whole(src), s, q, j, c),
    answer: {Replay.fresh(e, Skip.Place{s, q, j, R.dk.of(Skip.word.boundaries(e), c)}, Some{Chr{c}}, init) == want : Advance.Answer()}) ->
    Saved(src, e, j, init, want):
  (Skip.Place{s, q, j, R.dk.of(Skip.word.boundaries(e), c)}, (Loop.After{c}, ((at, {==}), ({==}, answer))))

def finish.reject(+sc: R.Sc, +dt: R.Dt, step: Reset.Advanced(sc, dt)) ->
    {R.run.end(sc) == None{} : Advance.Answer()}:
  (+out, (eq, _)) = step
  Equal.cong(R.Sc, Advance.Answer(), R.run.end, sc, R.Sc{out, None{}, False{}}, eq)

def reject.eof(e: Advance.Engine, +q: U32, +prev: Maybe<&2, Char>, +xs: List<&2, R.Th>, +k: U32,
    tags: Search.ContextTags(Advance.Engine.wb(e), Advance.Engine.prog(e)),
    ctx: Search.SameContext(Advance.Engine.wb(e), R.dk.prev(k), prev),
    no: {R.dt.hit(R.dfa.go(Advance.Engine.prog(e), Advance.Engine.fuel(e), R.dk.key(k, R.vm.pcs(xs)), None{})) == False{} : Bool}) ->
    {Advance.answer(e, Advance.At{SNil{}, q, prev, xs}) == None{} : Advance.Answer()}:
  Advance.Engine{+prog, +fuel, +wb, +init} = e
  +ts = Search.closed(prog, fuel, q, prev, None{}, xs, init)
  +sc = Reset.ordered(prog, None{}, ts)
  +dt = R.dfa.go(prog, fuel, R.dk.key(k, R.vm.pcs(xs)), None{})
  finish.reject(sc, dt, Reset.round(prog, fuel, wb, k, q, prev, None{}, xs, init, tags, ctx, no))


# The capture answer at the current scalar boundary refines the actual row.
def Live(+e: Skip.Engine, pos: Skip.Place, +row: R.Sk, +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer()) -> Data:
  Skip.Place{+s, +q, _, +k} = pos
  +eng = Replay.engine(e, init)
  +Sigma<Maybe<&2, Char>, prev => +Sigma<List<&2, R.Th>, ts =>
    +Sigma<Search.SameContext(Skip.word.boundaries(e), R.dk.prev(k), prev), _ =>
      +Sigma<{row == R.dk.key(k, R.vm.pcs(ts)) : R.Sk}, _ =>
        {Advance.answer(eng, Advance.At{s, q, prev, ts}) == want : Advance.Answer()}>>>>

def live.begin(+src: Input.Source, +e: Skip.Engine, +init: List<&2, Maybe<&2, U32>>) ->
    Live(e, Skip.Place{Input.source.whole(src), 0, 0, 0}, R.dk.key(0, Nil{}), init,
      Replay.fresh(e, Skip.Place{Input.source.whole(src), 0, 0, 0}, None{}, init)):
  (None{}, (Nil{}, (Reset.refl(Skip.word.boundaries(e), None{}), ({==}, {==}))))

def destination(+e: Skip.Engine, +s: String, +q: U32, +j: U32, +c: U32) -> Skip.Place:
  Skip.Place{s, (q + 1 : U32), j, R.dk.of(Skip.word.boundaries(e), c)}

def live.pack(+e: Skip.Engine, +s: String, +q: U32, +j: U32, +c: U32, +prev: Maybe<&2, Char>, +xs: List<&2, R.Th>,
    +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer(), +dt: R.Dt, +row: R.Sk,
    key: {row == Learn.target(dt, Skip.word.boundaries(e), c) : R.Sk},
    still: {Advance.answer(Replay.engine(e, init), Advance.At{SCon{Chr{c}, s}, q, prev, xs}) == want : Advance.Answer()},
    advance: Advance.Advance(Replay.engine(e, init), s, q, prev, c, xs, dt)) ->
    Live(e, destination(e, s, q, j, c), row, init, want):
  Skip.Engine{+prog, +fuel, +wb, _, _} = e
  (+ts, (projection, same)) = advance
  +eng = {Advance.Engine{prog, fuel, wb, init} : Advance.Engine}
  +k = R.dk.of(wb, c)
  +old = Advance.answer(eng, Advance.At{SCon{Chr{c}, s}, q, prev, xs})
  +next = Advance.answer(eng, Advance.At{s, (q + 1 : U32), Some{Chr{c}}, ts})
  (Some{Chr{c}}, (ts, (Replay.prev.after(wb, c),
    (Equal.trans(R.Sk, row, Learn.target(dt, wb, c), R.dk.key(k, R.vm.pcs(ts)), key, projection),
      Equal.trans(Advance.Answer(), next, old, want, Equal.sym(Advance.Answer(), old, next, same), still)))))

def live.next(e: Skip.Engine, +s: String, +q: U32, +i: U32, +j: U32, +c: U32, +k: U32, +row: R.Sk, +dest: R.Sk,
    +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer(), +dt: R.Dt, tags: Replay.Tags(e),
    key: {dest == Learn.target(dt, Skip.word.boundaries(e), c) : R.Sk},
    edge: {R.dfa.go(Advance.Engine.prog(Replay.engine(e, init)), Advance.Engine.fuel(Replay.engine(e, init)), row, Some{Chr{c}}) == dt : R.Dt},
    no: {R.dt.hit(dt) == False{} : Bool}, live: Live(e, Skip.Place{SCon{Chr{c}, s}, q, i, k}, row, init, want)) ->
    Live(e, destination(e, s, q, j, c), dest, init, want):
  Skip.Engine{+prog, +fuel, +wb, +m, +sets} = e
  (+prev, (+ts, (context, (project, still)))) = live
  +env = {Skip.Engine{prog, fuel, wb, m, sets} : Skip.Engine}
  +eng = {Advance.Engine{prog, fuel, wb, init} : Advance.Engine}
  live.pack(env, s, q, j, c, prev, ts, init, want, dt, dest, key, still, Advance.step(eng, s, q, prev, c, ts, k, tags, context, dt,
    (%project : {R.dfa.go(prog, fuel, _, Some{Chr{c}}) == dt : R.Dt}; edge), no))

def live.eof(e: Skip.Engine, +q: U32, +i: U32, +k: U32, +row: R.Sk, +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer(),
    tags: Replay.Tags(e), no: {R.dt.hit(R.dfa.go(Advance.Engine.prog(Replay.engine(e, init)), Advance.Engine.fuel(Replay.engine(e, init)), row, None{})) ==
      False{} : Bool}, live: Live(e, Skip.Place{SNil{}, q, i, k}, row, init, want)) -> {None{} == want : Advance.Answer()}:
  Skip.Engine{+prog, +fuel, +wb, _, _} = e
  (+prev, (+ts, (context, (project, still)))) = live
  +eng = {Advance.Engine{prog, fuel, wb, init} : Advance.Engine}
  +old = Advance.answer(eng, Advance.At{SNil{}, q, prev, ts})
  eq = reject.eof(eng, q, prev, ts, k, tags, context,
    (%project : {R.dt.hit(R.dfa.go(prog, fuel, _, None{})) == False{} : Bool}; no))
  Equal.trans(Advance.Answer(), None{}, old, want, Equal.sym(Advance.Answer(), old, None{}, eq), still)

# Saving only on the idle-row branch keeps the answer at the actual new
# byte index. The warm and learned branches supply the same exact edge proof.
def keep(flag: Bool, e: Skip.Engine, +src: Input.Source, +s: String, +q: U32, +i: U32, +j: U32, +c: U32, +k: U32, +p: U32,
    +row: R.Sk, +states: T.Tree<R.Sk>, +dst: U32, +dt: R.Dt, +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer(),
    small: {U32.is_le(dst, 2) == flag : Bool}, rows: Rows.Rows(states),
    exact: {T.read(R.Sk, states, dst) == Learn.target(dt, Skip.word.boundaries(e), c) : R.Sk},
    tags: Replay.Tags(e), +edge: {R.dfa.go(Advance.Engine.prog(Replay.engine(e, init)), Advance.Engine.fuel(Replay.engine(e, init)), row, Some{Chr{c}}) == dt : R.Dt},
    no: {R.dt.hit(dt) == False{} : Bool}, at: Idle.Position(Input.source.whole(src), s, (q + 1 : U32), j, c),
    live: Live(e, Skip.Place{SCon{Chr{c}, s}, q, i, k}, row, init, want), saved: Saved(src, e, p, init, want)) ->
    Saved(src, e, Bool.pick(U32, flag, j, p), init, want):
  match flag:
    case False{}:
      saved
    case True{}:
      Skip.Engine{+prog, +fuel, +wb, +m, +sets} = e
      (+prev, (+ts, (context, (project, still)))) = live
      +env = {Skip.Engine{prog, fuel, wb, m, sets} : Skip.Engine}
      +eng = {Advance.Engine{prog, fuel, wb, init} : Advance.Engine}
      +old = Advance.answer(eng, Advance.At{SCon{Chr{c}, s}, q, prev, ts})
      +new = Advance.answer(eng, Advance.At{s, (q + 1 : U32), Some{Chr{c}}, Nil{}})
      moved = Advance.save.choose(eng, s, q, prev, c, ts, k, tags, context, states, dst, dt, rows, small, exact,
        (%project : {R.dfa.go(prog, fuel, _, Some{Chr{c}}) == dt : R.Dt}; edge), no)
      after(src, env, s, (q + 1 : U32), j, c, init, want, at,
        Equal.trans(Advance.Answer(), new, old, want, Equal.sym(Advance.Answer(), old, new, moved), still))

def idle.live(+e: Skip.Engine, pos: Skip.Place, +row: R.Sk, +prev: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>,
    +want: Advance.Answer(), ctx: Search.SameContext(Skip.word.boundaries(e), R.dk.prev(Replay.at.kind(pos)), prev),
    key: {row == R.dk.key(Replay.at.kind(pos), Nil{}) : R.Sk},
    answer: {Replay.fresh(e, pos, prev, init) == want : Advance.Answer()}) ->
    Live(e, pos, row, init, want):
  Skip.Place{_, _, _, _} = pos
  (prev, (Nil{}, (ctx, (key, answer))))

def pcs.empty(xs: List<&2, R.Th>, eq: {R.vm.pcs(xs) == Nil{} : List<&2, U32>}) ->
    {xs == Nil{} : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+pc, _}, +ts}:
      Empty.absurd({xs == Nil{} : List<&2, R.Th>}, Reset.nil.clash(pc, R.vm.pcs(ts), eq))

def idle.answer(+e: Skip.Engine, pos: Skip.Place, +row: R.Sk, +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer(),
    idle: {row == R.dk.key(Replay.at.kind(pos), Nil{}) : R.Sk}, live: Live(e, pos, row, init, want)) ->
    +Sigma<Maybe<&2, Char>, prev => +Sigma<Search.SameContext(Skip.word.boundaries(e), R.dk.prev(Replay.at.kind(pos)), prev), _ =>
      {Replay.fresh(e, pos, prev, init) == want : Advance.Answer()}>>:
  Skip.Place{+s, +q, +i, +k} = pos
  (+prev, (+ts, (ctx, (key, eq)))) = live
  +eng = Replay.engine(e, init)
  +pos0 = {Skip.Place{s, q, i, k} : Skip.Place}
  +ordered = R.dk.key(k, R.vm.pcs(ts))
  +empty = R.dk.key(k, Nil{})
  +pcs = Equal.cong(R.Sk, List<&2, U32>, R.dk.pcs, ordered, empty,
    Equal.trans(R.Sk, ordered, row, empty, Equal.sym(R.Sk, row, ordered, key), idle))
  (prev, (ctx,
    Equal.trans(Advance.Answer(), Replay.fresh(e, pos0, prev, init), Advance.answer(eng, Advance.At{s, q, prev, ts}), want,
      Equal.cong(List<&2, R.Th>, Advance.Answer(), xs => Advance.answer(eng, Advance.At{s, q, prev, xs}), Nil{}, ts,
        Equal.sym(List<&2, R.Th>, ts, Nil{}, pcs.empty(ts, pcs))), eq)))

def idle.resume(+src: Input.Source, +e: Skip.Engine, +a: Skip.Place, b: Skip.Place, +row: R.Sk, +last: U32,
    +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer(), +tags: Replay.Tags(e),
    key: {row == R.dk.key(Replay.at.kind(b), Nil{}) : R.Sk},
    +witness: Skip.Witness(Skip.Crossed{last}, src, e, a, b),
    old: +Sigma<Maybe<&2, Char>, prev => +Sigma<Search.SameContext(Skip.word.boundaries(e), R.dk.prev(Replay.at.kind(a)), prev), _ =>
      {Replay.fresh(e, a, prev, init) == want : Advance.Answer()}>>) ->
    +Sigma<Live(e, b, row, init, want), _ => Saved(src, e, Skip.index(b), init, want)>:
  Skip.Place{+s, +q, +i, +k} = b
  (+strict, (+at, (+kind, +path))) = witness
  (+prev, (+ctx, +answer)) = old
  +dst = {Skip.Place{s, q, i, k} : Skip.Place}
  +start = Replay.fresh(e, a, prev, init)
  +end = Replay.fresh(e, dst, Some{Chr{last}}, init)
  +same = Replay.crossed(src, e, a, dst, prev, last, init, tags, ctx, (strict, (at, (kind, path))))
  +answer2 = Equal.trans(Advance.Answer(), end, start, want, Equal.sym(Advance.Answer(), start, end, same), answer)
  shape : Search.SameContext(Skip.word.boundaries(e), R.dk.prev(k), Some{Chr{last}}) = (
    %Equal.sym(U32, k, R.dk.of(Skip.word.boundaries(e), last), kind) :
      Search.SameContext(Skip.word.boundaries(e), R.dk.prev(_), Some{Chr{last}})
    Replay.prev.after(Skip.word.boundaries(e), last))
  (idle.live(e, dst, row, Some{Chr{last}}, init, want, shape, key, answer2),
    after(src, e, s, q, i, last, init, want, at, answer2))

def Verdict(got: R.Dr, +src: Input.Source, +e: Skip.Engine, +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer()) -> Data:
  match got:
    case R.DNo{}:
      {None{} == want : Advance.Answer()}
    case R.DHit{+p}:
      Saved(src, e, p, init, want)
    case R.DFull{+p}:
      Saved(src, e, p, init, want)

def Output(+src: Input.Source, +e: Skip.Engine, +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer(), -r: Array<U32> & R.Dr) -> Type:
  &got:R.Dr -> {r == (Skip.buffer(src), got) : Array<U32> & R.Dr} & Verdict(got, src, e, init, want)

def reject.when(hit: Bool, +want: Advance.Answer()) -> Data:
  match hit:
    case False{}:
      {None{} == want : Advance.Answer()}
    case True{}:
      Unit

def finish(hit: Bool, +src: Input.Source, +e: Skip.Engine, +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer(), +p: U32,
    no: reject.when(hit, want), saved: Saved(src, e, p, init, want)) ->
    Output(src, e, init, want, (Skip.buffer(src), R.dr.end(hit, p))):
  match hit:
    case False{}:
      (R.DNo{}, ({==}, no))
    case True{}:
      (R.DHit{p}, ({==}, saved))

def eof.which(hit: Bool, +e: Skip.Engine, +q: U32, +i: U32, +k: U32, +row: R.Sk, +init: List<&2, Maybe<&2, U32>>, +want: Advance.Answer(),
    seen: {R.dt.hit(R.dfa.go(Advance.Engine.prog(Replay.engine(e, init)), Advance.Engine.fuel(Replay.engine(e, init)), row, None{})) ==
      hit : Bool}, tags: Replay.Tags(e), live: Live(e, Skip.Place{SNil{}, q, i, k}, row, init, want)) -> reject.when(hit, want):
  match hit:
    case False{}:
      live.eof(e, q, i, k, row, init, want, tags, seen, live)
    case True{}:
      Unit{}
