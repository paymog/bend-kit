import Base
import ./regex.bend as R
import ./dfa-search-proof.bend as Search
import ./capture-dfa-advance-proof.bend as A
import ./capture-dfa-reset-proof.bend as Reset
import ./capture-dfa-saved-proof.bend as Caps
import ./capture-dfa-skip-proof.bend as Capture
import ./capture-str-skip-proof.bend as SkipCaps
import ./capture-dfa-monitor-proof.bend as Monitor
import ./dfa-byte-skip-proof.bend as B
import ./dfa-cursor-proof.bend as Cursor
import ./dfa-idle-proof.bend as Rows
import ./dfa-learn-proof.bend as Learn
import ./dfa-restart-proof.bend as Restart
import ./dfa-skip-proof.bend as Skip
import ./dfa-skip-round-proof.bend as Round
import ./dfa-skip-cursor-proof.bend as Shift
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Saved(+src: Cursor.Cursor, +e: B.Engine, w: Monitor.Watch<e>, +p: U32) -> Data:
  match w:
    case Monitor.BoolOnly{}:
      Unit
    case Monitor.Captures{init, want, _}:
      {SkipCaps.at(e, Cursor.at(U32.to_nat(p), src, B.word.boundaries(e)), p, init) == want : A.Answer()}

def DataAt(+src: Cursor.Cursor, +e: B.Engine, +w: Monitor.Watch<e>, +s: String, +i: U32, +row: R.Sk, +p: U32) -> Data:
  +Sigma<Monitor.Current(e, w, B.Place{s, i, 0, R.dk.kind(row)}, row), _ => Saved(src, e, w, p)>

def Verdict(+src: Cursor.Cursor, +e: B.Engine, w: Monitor.Watch<e>, +d: R.Dr) -> Data:
  match w:
    case Monitor.BoolOnly{}:
      Unit
    case Monitor.Captures{+init, +want, +tags}:
      match d:
        case R.DNo{}:
          {None{} == want : A.Answer()}
        case R.DHit{p}:
          Saved(src, e, Monitor.Captures{init, want, tags}, p)
        case R.DFull{p}:
          Saved(src, e, Monitor.Captures{init, want, tags}, p)

def on.full(+src: Cursor.Cursor, +e: B.Engine, w: Monitor.Watch<e>, +p: U32, sat: Saved(src, e, w, p)) -> Verdict(src, e, w, R.DFull{p}):
  match w:
    case Monitor.BoolOnly{}:
      sat
    case Monitor.Captures{_, _, _}:
      sat

def on.hit(+src: Cursor.Cursor, +e: B.Engine, w: Monitor.Watch<e>, +p: U32, sat: Saved(src, e, w, p)) -> Verdict(src, e, w, R.DHit{p}):
  match w:
    case Monitor.BoolOnly{}:
      sat
    case Monitor.Captures{_, _, _}:
      sat

def on.eof(hit: Bool, +src: Cursor.Cursor, e: B.Engine, w: Monitor.Watch<e>, +i: U32, +row: R.Sk, +p: U32,
    edge: {R.dt.hit(R.dfa.go(A.Engine.prog(Capture.engine(e, Nil{})), A.Engine.fuel(Capture.engine(e, Nil{})), row, None{})) == hit : Bool},
    data: DataAt(src, e, w, SNil{}, i, row, p)) -> Verdict(src, e, w, R.dr.end(hit, p)):
  match hit e w:
    case _ B.Engine{_, _, _, _, _} Monitor.BoolOnly{}:
      Unit{}
    case True{} B.Engine{_, _, _, _, _} Monitor.Captures{_, _, _}:
      (_, keep) = data
      keep
    case False{} B.Engine{+prog, +fuel, +wb, +m, +sets} Monitor.Captures{init, want, tags}:
      (live, _) = data
      Caps.live.eof(B.Engine{prog, fuel, wb, m, sets}, i, 0, R.dk.kind(row), row, init, want, tags, edge, live)

def idle.at(e: B.Engine, +s: String, +i: U32, +k: U32, +init: List<&2, Maybe<&2, U32>>, +want: A.Answer(),
    tags: Capture.Tags(e), eq: +Sigma<Maybe<&2, Char>, prev => +Sigma<Search.SameContext(B.word.boundaries(e), R.dk.prev(k), prev), _ =>
      {Capture.fresh(e, B.Place{s, i, 0, k}, prev, init) == want : A.Answer()}>>) ->
    {SkipCaps.answer(e, s, i, k, init) == want : A.Answer()}:
  (+prev, (ctx, got)) = eq
  +pos = {B.Place{s, i, 0, k} : B.Place}
  Equal.trans(A.Answer(), Capture.answer(e, pos, init), Capture.fresh(e, pos, prev, init), want, Capture.at.context(e, pos, prev, init, tags, ctx), got)
def idle.value(+e: B.Engine, +s: String, +i: U32, +row: R.Sk, +init: List<&2, Maybe<&2, U32>>, +want: A.Answer(),
    tags: Capture.Tags(e), key: {row == R.dk.key(R.dk.kind(row), Nil{}) : R.Sk},
    live: Caps.Live(e, B.Place{s, i, 0, R.dk.kind(row)}, row, init, want)) ->
    {SkipCaps.answer(e, s, i, R.dk.kind(row), init) == want : A.Answer()}:
  +k = R.dk.kind(row)
  idle.at(e, s, i, k, init, want, tags, Caps.idle.answer(e, B.Place{s, i, 0, k}, row, init, want, key, live))

def moved(+src: Cursor.Cursor, +e: B.Engine, +init: List<&2, Maybe<&2, U32>>, +want: A.Answer(), +p: U32,
    +cur: Cursor.Cursor, at: {Cursor.at(U32.to_nat(p), src, B.word.boundaries(e)) == cur : Cursor.Cursor},
    answer: {SkipCaps.at(e, cur, p, init) == want : A.Answer()}) ->
    {SkipCaps.at(e, Cursor.at(U32.to_nat(p), src, B.word.boundaries(e)), p, init) == want : A.Answer()}:
  %Equal.sym(Cursor.Cursor, Cursor.at(U32.to_nat(p), src, B.word.boundaries(e)), cur, at) :
    {SkipCaps.at(e, _, p, init) == want : A.Answer()}
  answer

def save.edge(flag: Bool, +src: Cursor.Cursor, +e: B.Engine, +s: String, +i: U32, +p: U32, +a: T.Tree<R.Sk>, +dst: U32,
    +init: List<&2, Maybe<&2, U32>>, +want: A.Answer(), +tags: Capture.Tags(e), on: {U32.is_le(dst, 2) == flag : Bool},
    rows: Rows.Rows(a), at: {Cursor.at(U32.to_nat(i), src, B.word.boundaries(e)) == Cursor.At{s, R.dk.kind(T.read(R.Sk, a, dst))} : Cursor.Cursor},
    live: Caps.Live(e, B.Place{s, i, 0, R.dk.kind(T.read(R.Sk, a, dst))}, T.read(R.Sk, a, dst), init, want),
    old: Saved(src, e, Monitor.Captures{init, want, tags}, p)) ->
    Saved(src, e, Monitor.Captures{init, want, tags}, Bool.pick(U32, flag, i, p)):
  match flag:
    case False{}:
      old
    case True{}:
      +row = T.read(R.Sk, a, dst)
      +id = R.dk.kind(row)
      +base = {R.dk.key(dst, Nil{}) : R.Sk}
      +key = Rows.read(dst, a, rows, Restart.small(dst, on))
      empty : {row == R.dk.key(id, Nil{}) : R.Sk} =
        %Equal.sym(R.Sk, row, base, key) : {row == R.dk.key(R.dk.kind(_), Nil{}) : R.Sk}
        key
      moved(src, e, init, want, i, Cursor.At{s, id}, at, idle.value(e, s, i, row, init, want, tags, empty, live))

def edge.live(e: B.Engine, +s: String, +i: U32, +c: U32, +row: R.Sk, +a: T.Tree<R.Sk>, +dst: U32, +dt: R.Dt,
    +init: List<&2, Maybe<&2, U32>>, +want: A.Answer(), tags: Capture.Tags(e),
    +key: {T.read(R.Sk, a, dst) == Learn.target(dt, B.word.boundaries(e), c) : R.Sk},
    edge: {R.dfa.go(A.Engine.prog(Capture.engine(e, Nil{})), A.Engine.fuel(Capture.engine(e, Nil{})), row, Some{Chr{c}}) == dt : R.Dt},
    no: {R.dt.hit(dt) == False{} : Bool},
    live: Caps.Live(e, B.Place{SCon{Chr{c}, s}, i, 0, R.dk.kind(row)}, row, init, want)) ->
    Caps.Live(e, B.Place{s, (i + 1 : U32), 0, R.dk.kind(T.read(R.Sk, a, dst))}, T.read(R.Sk, a, dst), init, want):
  B.Engine{+prog, +fuel, +wb, +m, +sets} = e
  +eng = {B.Engine{prog, fuel, wb, m, sets} : B.Engine}
  +k = R.dk.kind(T.read(R.Sk, a, dst))
  %Equal.sym(U32, k, R.dk.of(wb, c), Restart.edge.kind(a, dst, dt, wb, c, key)) :
    Caps.Live(eng, B.Place{s, (i + 1 : U32), 0, _}, T.read(R.Sk, a, dst), init, want)
  Caps.live.next(eng, s, i, 0, 0, c, R.dk.kind(row), row, T.read(R.Sk, a, dst), init, want, dt, tags, key, edge, no, live)

def on.edge(+src: Cursor.Cursor, +e: B.Engine, w: Monitor.Watch<e>, +s: String, +i: U32, +p: U32, +c: U32,
    +row: R.Sk, +a: T.Tree<R.Sk>, +dst: U32, +dt: R.Dt, rows: Rows.Rows(a),
    key: {T.read(R.Sk, a, dst) == Learn.target(dt, B.word.boundaries(e), c) : R.Sk},
    edge: {R.dfa.go(A.Engine.prog(Capture.engine(e, Nil{})), A.Engine.fuel(Capture.engine(e, Nil{})), row, Some{Chr{c}}) == dt : R.Dt},
    no: {R.dt.hit(dt) == False{} : Bool},
    at: {Cursor.at(U32.to_nat((i + 1 : U32)), src, B.word.boundaries(e)) == Cursor.At{s, R.dk.kind(T.read(R.Sk, a, dst))} : Cursor.Cursor},
    data: DataAt(src, e, w, SCon{Chr{c}, s}, i, row, p)) ->
    DataAt(src, e, w, s, (i + 1 : U32), T.read(R.Sk, a, dst), Bool.pick(U32, U32.is_le(dst, 2), (i + 1 : U32), p)):
  match w:
    case Monitor.BoolOnly{}:
      (Unit{}, Unit{})
    case Monitor.Captures{+init, +want, +tags}:
      (live, saved) = data
      +next = edge.live(e, s, i, c, row, a, dst, dt, init, want, tags, key, edge, no, live)
      (next, save.edge(U32.is_le(dst, 2), src, e, s, (i + 1 : U32), p, a, dst, init, want, tags, {==}, rows, at, next, saved))

def save.skip(moved: Bool, +src: Cursor.Cursor, +e: B.Engine, +w: Monitor.Watch<e>, +i: U32, +p: U32,
    new: Saved(src, e, w, i), old: Saved(src, e, w, p)) -> Saved(src, e, w, Bool.pick(U32, moved, i, p)):
  match moved:
    case True{}:
      new
    case False{}:
      old

def fresh.at(+e: B.Engine, +pos: Cursor.Cursor, +s: String, +i: U32, +row: R.Sk, +init: List<&2, Maybe<&2, U32>>, +want: A.Answer(),
    eq: {pos == Cursor.At{s, R.dk.kind(row)} : Cursor.Cursor}, answer: {SkipCaps.at(e, pos, i, init) == want : A.Answer()}) ->
    {SkipCaps.answer(e, s, i, R.dk.kind(row), init) == want : A.Answer()}:
  %eq : {SkipCaps.at(e, _, i, init) == want : A.Answer()}
  answer

def on.skip(+src: Cursor.Cursor, e: B.Engine, w: Monitor.Watch<e>, +pass: R.Pass, +s: String, +tail: String, +i: U32, +p: U32, +q: U32,
    +row: R.Sk, +next: R.Sk, +limit: Nat, le: N.le(limit, L.pow2(32n)), fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit),
    oldKey: {row == R.dk.key(R.dk.kind(row), Nil{}) : R.Sk}, newKey: {next == R.dk.key(R.dk.kind(next), Nil{}) : R.Sk},
    shape: {Shift.Dest(pass, s, R.dk.kind(row), B.word.boundaries(e)) == Cursor.At{tail, R.dk.kind(next)} : Cursor.Cursor},
    at: {Cursor.at(U32.to_nat((i + R.Pass.n(pass) : U32)), src, B.word.boundaries(e)) == Shift.Dest(pass, s, R.dk.kind(row), B.word.boundaries(e)) : Cursor.Cursor},
    scan: Skip.Scan(pass, s, 0, q, R.dk.kind(row), A.Engine.prog(Capture.engine(e, Nil{})), A.Engine.fuel(Capture.engine(e, Nil{})), B.word.boundaries(e)),
    data: DataAt(src, e, w, s, i, row, p)) ->
    DataAt(src, e, w, tail, (i + R.Pass.n(pass) : U32), next, Bool.pick(U32, U32.is_ne(R.Pass.n(pass), 0), (i + R.Pass.n(pass) : U32), p)):
  match e w:
    case B.Engine{_, _, _, _, _} Monitor.BoolOnly{}:
      (Unit{}, Unit{})
    case B.Engine{+prog, +fuel, +wb, +m, +sets} Monitor.Captures{+init, +want, +tags}:
      (live, saved) = data
      +eng = {B.Engine{prog, fuel, wb, m, sets} : B.Engine}
      +k = R.dk.kind(row)
      +n = R.dk.kind(next)
      +j = (i + R.Pass.n(pass) : U32)
      +before = SkipCaps.answer(eng, s, i, k, init)
      +pos = Shift.Dest(pass, s, k, wb)
      +after = SkipCaps.at(eng, pos, j, init)
      move : {before == after : A.Answer()} = SkipCaps.relocate(pass, s, q, i, k, eng, init, limit, le, fit, tags, scan)
      +same = idle.value(eng, s, i, row, init, want, tags, oldKey, live)
      +value = Equal.trans(A.Answer(), after, before, want, Equal.sym(A.Answer(), before, after, move), same)
      (Caps.idle.live(eng, B.Place{tail, j, 0, n}, next, R.dk.prev(n), init, want,
        Reset.refl(wb, R.dk.prev(n)), newKey, fresh.at(eng, pos, tail, j, next, init, want, shape, value)),
        save.skip(U32.is_ne(R.Pass.n(pass), 0), src, eng, Monitor.Captures{init, want, tags}, j, p,
          moved(src, eng, init, want, j, pos, at, value), saved))

def initial(+src: Cursor.Cursor, +e: B.Engine, +s: String, +i: U32, +row: R.Sk, +init: List<&2, Maybe<&2, U32>>, +tags: Capture.Tags(e),
    key: {row == R.dk.key(R.dk.kind(row), Nil{}) : R.Sk},
    at: {Cursor.at(U32.to_nat(i), src, B.word.boundaries(e)) == Cursor.At{s, R.dk.kind(row)} : Cursor.Cursor}) ->
    DataAt(src, e, Monitor.Captures{init, SkipCaps.answer(e, s, i, R.dk.kind(row), init), tags}, s, i, row, i):
  +k = R.dk.kind(row)
  +want = SkipCaps.answer(e, s, i, k, init)
  (Caps.idle.live(e, B.Place{s, i, 0, k}, row, R.dk.prev(k), init, want, Reset.refl(B.word.boundaries(e), R.dk.prev(k)), key, {==}),
    moved(src, e, init, want, i, Cursor.At{s, k}, at, {==}))

def skip.rows(+src: Cursor.Cursor, +e: B.Engine, +w: Monitor.Watch<e>, +pass: R.Pass, +s: String, +i: U32, +p: U32, +q: U32, +id: U32,
    +row: R.Sk, +next: R.Sk, +limit: Nat, le: N.le(limit, L.pow2(32n)), fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit),
    old: {row == R.dk.key(id, Nil{}) : R.Sk}, new: {next == R.dk.key(Round.row(pass, id, B.word.boundaries(e)), Nil{}) : R.Sk},
    at: {Cursor.at(U32.to_nat((i + R.Pass.n(pass) : U32)), src, B.word.boundaries(e)) == Shift.Dest(pass, s, id, B.word.boundaries(e)) : Cursor.Cursor},
    scan: Skip.Scan(pass, s, 0, q, id, A.Engine.prog(Capture.engine(e, Nil{})), A.Engine.fuel(Capture.engine(e, Nil{})), B.word.boundaries(e)),
    data: DataAt(src, e, w, s, i, row, p)) ->
    DataAt(src, e, w, R.str.drop(U32.to_nat(R.Pass.n(pass)), s), (i + R.Pass.n(pass) : U32), next, Round.restart(pass, i, p)):
  +oldrow = {R.dk.key(id, Nil{}) : R.Sk}
  +newrow = {R.dk.key(Round.row(pass, id, B.word.boundaries(e)), Nil{}) : R.Sk}
  +j = (i + R.Pass.n(pass) : U32)
  +s2 = R.str.drop(U32.to_nat(R.Pass.n(pass)), s)
  %Equal.sym(R.Sk, next, newrow, new) : DataAt(src, e, w, s2, j, _, Round.restart(pass, i, p))
  on.skip(src, e, w, pass, s, s2, i, p, q, oldrow, newrow, limit, le, fit, {==}, {==}, {==}, at, scan,
    (%old : DataAt(src, e, w, s, i, _, p); data))
