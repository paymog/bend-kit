import Base
import ./dfa-search-proof.bend as Search
import ./capture-dfa-reset-proof.bend as Reset
import ./regex.bend as R
import ./dfa-byte-skip-proof.bend as Skip
import ./dfa-byte-loop-proof.bend as Loop
import ./dfa-learn-proof.bend as Learn
import ./dfa-idle-proof.bend as Rows
import ./capture-dfa-advance-proof.bend as Advance
import ./capture-dfa-skip-proof.bend as Replay
import ./capture-dfa-saved-proof.bend as Caps
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-idle-proof.bend as Idle
import ../lemmas/array.bend as T
import ./dfa-byte-resume-proof.bend as Resume

# The physical fuel proof runs once for both consumers. Boolean-only callers
# carry Unit in these fields; capture callers keep their ordered Pike state.
type Watch<-e: Skip.Engine> is Data:
  BoolOnly{}
  Captures{init: List<&2, Maybe<&2, U32>>, want: Advance.Answer(), tags: Replay.Tags(e)}

def Current(+e: Skip.Engine, w: Watch<e>, +pos: Skip.Place, +row: R.Sk) -> Data:
  match w:
    case BoolOnly{}:
      Unit
    case Captures{init, want, _}:
      Caps.Live(e, pos, row, init, want)

def Saved(+src: Input.Source, +e: Skip.Engine, w: Watch<e>, +p: U32) -> Data:
  match w:
    case BoolOnly{}:
      Unit
    case Captures{init, want, _}:
      Caps.Saved(src, e, p, init, want)

def Verdict(+src: Input.Source, +e: Skip.Engine, w: Watch<e>, +got: R.Dr) -> Data:
  match w:
    case BoolOnly{}:
      Unit
    case Captures{init, want, _}:
      Caps.Verdict(got, src, e, init, want)

def DataAt(+src: Input.Source, +e: Skip.Engine, +w: Watch<e>, +pos: Skip.Place, +row: R.Sk, +p: U32) -> Data:
  +Sigma<Current(e, w, pos, row), _ => Saved(src, e, w, p)>

def on.full(+src: Input.Source, +e: Skip.Engine, w: Watch<e>, +p: U32, keep: Saved(src, e, w, p)) -> Verdict(src, e, w, R.DFull{p}):
  match w:
    case BoolOnly{}:
      keep
    case Captures{_, _, _}:
      keep

def on.hit(+src: Input.Source, +e: Skip.Engine, w: Watch<e>, +p: U32, keep: Saved(src, e, w, p)) -> Verdict(src, e, w, R.DHit{p}):
  match w:
    case BoolOnly{}:
      keep
    case Captures{_, _, _}:
      keep

def on.eof(hit: Bool, +src: Input.Source, e: Skip.Engine, w: Watch<e>, +q: U32, +i: U32, +k: U32, +row: R.Sk, +p: U32,
    seen: {R.dt.hit(R.dfa.go(Advance.Engine.prog(Replay.engine(e, Nil{})), Advance.Engine.fuel(Replay.engine(e, Nil{})), row, None{})) == hit : Bool},
    check: DataAt(src, e, w, Skip.Place{SNil{}, q, i, k}, row, p)) -> Verdict(src, e, w, R.dr.end(hit, p)):
  match hit e w:
    case _ Skip.Engine{_, _, _, _, _} BoolOnly{}:
      Unit{}
    case True{} Skip.Engine{_, _, _, _, _} Captures{_, _, _}:
      (_, keep) = check
      keep
    case False{} Skip.Engine{+prog, +fuel, +wb, +m, +sets} Captures{init, want, tags}:
      (live, _) = check
      Caps.live.eof(Skip.Engine{prog, fuel, wb, m, sets}, q, i, k, row, init, want, tags, seen, live)

def on.edge(+src: Input.Source, e: Skip.Engine, w: Watch<e>, +s: String, +q: U32, +i: U32, +j: U32, +c: U32, +k: U32, +p: U32,
    +row: R.Sk, +states: T.Tree<R.Sk>, +dst: U32, +dt: R.Dt, rows: Rows.Rows(states),
    +key: {T.read(R.Sk, states, dst) == Learn.target(dt, Skip.word.boundaries(e), c) : R.Sk},
    +edge: {R.dfa.go(Advance.Engine.prog(Replay.engine(e, Nil{})), Advance.Engine.fuel(Replay.engine(e, Nil{})), row, Some{Chr{c}}) == dt : R.Dt},
    +no: {R.dt.hit(dt) == False{} : Bool}, at: Idle.Position(Input.source.whole(src), s, (q + 1 : U32), j, c),
    check: DataAt(src, e, w, Skip.Place{SCon{Chr{c}, s}, q, i, k}, row, p)) ->
    DataAt(src, e, w, Caps.destination(e, s, q, j, c), T.read(R.Sk, states, dst), Bool.pick(U32, U32.is_le(dst, 2), j, p)):
  match e w:
    case Skip.Engine{_, _, _, _, _} BoolOnly{}:
      (Unit{}, Unit{})
    case Skip.Engine{+prog, +fuel, +wb, +m, +sets} Captures{+init, +want, +tags}:
      (+live, keep) = check
      +env = {Skip.Engine{prog, fuel, wb, m, sets} : Skip.Engine}
      (Caps.live.next(env, s, q, i, j, c, k, row, T.read(R.Sk, states, dst), init, want, dt, tags, key, edge, no, live),
        Caps.keep(U32.is_le(dst, 2), env, src, s, q, i, j, c, k, p, row, states, dst, dt, init, want, {==}, rows, key, tags,
          edge, no, at, live, keep))

def on.skip(m: Skip.Motion, +src: Input.Source, +e: Skip.Engine, w: Watch<e>, +a: Skip.Place, +b: Skip.Place, +p: U32,
    +rows: T.Tree<R.Sk>, +oldKey: {T.read(R.Sk, rows, Skip.kind(a)) == R.dk.key(Skip.kind(a), Nil{}) : R.Sk},
    newKey: {T.read(R.Sk, rows, Skip.kind(b)) == R.dk.key(Skip.kind(b), Nil{}) : R.Sk},
    how: Skip.Witness(m, src, e, a, b), check: DataAt(src, e, w, a, T.read(R.Sk, rows, Skip.kind(a)), p)) ->
    DataAt(src, e, w, b, T.read(R.Sk, rows, Skip.kind(b)), Resume.restart(m, b, p)):
  match m w:
    case Skip.Still{} _:
      %how : DataAt(src, e, w, _, T.read(R.Sk, rows, Skip.kind(_)), p)
      check
    case Skip.Crossed{_} BoolOnly{}:
      (Unit{}, Unit{})
    case Skip.Crossed{+last} Captures{+init, +want, +tags}:
      (curr, _) = check
      Caps.idle.resume(src, e, a, b, T.read(R.Sk, rows, Skip.kind(b)), last, init, want, tags, newKey, how,
        Caps.idle.answer(e, a, T.read(R.Sk, rows, Skip.kind(a)), init, want, oldKey, curr))

def initial.watch(+e: Skip.Engine, +pos: Skip.Place, +origin: Loop.Restart, +init: List<&2, Maybe<&2, U32>>, +tags: Replay.Tags(e)) -> Watch<e>:
  Captures{init, Replay.fresh(e, pos, Caps.previous(origin), init), tags}

def initial.after(+src: Input.Source, +e: Skip.Engine, pos: Skip.Place, +last: U32,
    at: Loop.StartAt(Loop.After{last}, src, e, pos)) ->
    Search.SameContext(Skip.word.boundaries(e), R.dk.prev(Skip.kind(pos)), Some{Chr{last}}):
  Skip.Place{_, _, _, +k} = pos
  (_, eq) = at
  %Equal.sym(U32, k, R.dk.of(Skip.word.boundaries(e), last), eq) :
    Search.SameContext(Skip.word.boundaries(e), R.dk.prev(_), Some{Chr{last}})
  Replay.prev.after(Skip.word.boundaries(e), last)

def initial.context(origin: Loop.Restart, +src: Input.Source, +e: Skip.Engine, +pos: Skip.Place, at: Loop.StartAt(origin, src, e, pos)) ->
    Search.SameContext(Skip.word.boundaries(e), R.dk.prev(Skip.kind(pos)), Caps.previous(origin)):
  match origin:
    case Loop.Begin{}:
      %Equal.sym(Skip.Place, pos, Skip.Place{Input.source.whole(src), 0, 0, 0}, at) :
        Search.SameContext(Skip.word.boundaries(e), R.dk.prev(Skip.kind(_)), None{})
      Reset.refl(Skip.word.boundaries(e), None{})
    case Loop.After{+last}:
      initial.after(src, e, pos, last, at)

def initial.data(+src: Input.Source, +e: Skip.Engine, +pos: Skip.Place, +origin: Loop.Restart, +row: R.Sk,
    +init: List<&2, Maybe<&2, U32>>, +tags: Replay.Tags(e), +at: Loop.StartAt(origin, src, e, pos),
    key: {row == R.dk.key(Skip.kind(pos), Nil{}) : R.Sk}) ->
    DataAt(src, e, initial.watch(e, pos, origin, init, tags), pos, row, Skip.index(pos)):
  +prev = Caps.previous(origin)
  +want = Replay.fresh(e, pos, prev, init)
  (Caps.idle.live(e, pos, row, prev, init, want, initial.context(origin, src, e, pos, at), key, {==}),
    (pos, (origin, (at, ({==}, {==})))))
