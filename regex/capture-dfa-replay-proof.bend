import Base
import ./regex.bend as R
import ./capture-dfa-advance-proof.bend as Advance
import ./capture-dfa-saved-proof.bend as Saved
import ./capture-dfa-skip-proof.bend as Replay
import ./capture-byte-go-proof.bend as Go
import ./capture-code-proof.bend as Code
import ./capture-loop-compiled-proof.bend as Compile
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-idle-proof.bend as Idle
import ./dfa-byte-loop-proof.bend as Loop
import ./dfa-byte-skip-proof.bend as Skip
import ./dfa-byte-start-proof.bend as Start
import ./dfa-byte-advance-proof.bend as Cursor
import ./dfa-byte-read-proof.bend as Byte
import ./dfa-byte-idle-round-proof.bend as Shift
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./capture-proof.bend as Cap
import ../encoding/utf8-spec.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The matcher and the DFA use the same compiled program and closure fuel.
def engine(re: R.Regex, +m: R.Asc, +sets: List<&2, R.Inst>) -> Skip.Engine:
  R.Regex{prog, fuel, _, _, _, _, _, plain, _, _, _, _, _} = re
  Skip.Engine{prog, fuel, Bool.not(plain), m, sets}

def suffix.valid(pre: String, +s: String, valid: S.scalars(String.append(pre, s))) -> S.scalars(s):
  match pre:
    case SNil{}:
      valid
    case SCon{Chr{_}, +t}:
      (_, rest) = valid
      suffix.valid(t, s, rest)

def at.valid(+src: Input.Source, +s: String, +q: U32, +i: U32, +last: U32,
    +all: S.scalars(Input.source.whole(src)), at: Idle.Position(Input.source.whole(src), s, q, i, last)) -> S.scalars(s):
  (+pre, (split, _)) = at
  +before = String.append(pre, SCon{Chr{last}, SNil{}})
  suffix.valid(before, s, (%split : S.scalars(_); all))

def begin.answer(+src: Input.Source, re: R.Regex, +m: R.Asc, +sets: List<&2, R.Inst>, +init: List<&2, Maybe<&2, U32>>) ->
    {Go.canonical(src, re, init, False{}) == Input.output(Input.source.whole(src),
      Replay.fresh(engine(re, m, sets), Skip.Place{Input.source.whole(src), 0, 0, 0}, None{}, init)) : Input.Answer()}:
  Input.Source{_, _, _} = src
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def after.answer(+src: Input.Source, re: R.Regex, +m: R.Asc, +sets: List<&2, R.Inst>, +init: List<&2, Maybe<&2, U32>>,
    +s: String, +q: U32, +i: U32, +k: U32, +c: U32) ->
    {Go.suffix(src, re, init, False{}, s, q, c) == Input.output(Input.source.whole(src),
      Replay.fresh(engine(re, m, sets), Skip.Place{s, q, i, k}, Some{Chr{c}}, init)) : Input.Answer()}:
  R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
  {==}

def begin.go(+src: Input.Source, +re: R.Regex, +m: R.Asc, +sets: List<&2, R.Inst>, +pat: String, +init: List<&2, Maybe<&2, U32>>,
    +lim: Nat, limit: {lim == L.pow2(31n) : Nat}, size: N.lt(Compile.cfuel(re), lim), code: Code.Code(re),
    compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, valid: S.scalars(Input.source.whole(src)), bounds: Input.Bound(src)) ->
    {Go.go(src, re, 0, init, False{}) == Input.output(Input.source.whole(src),
      Replay.fresh(engine(re, m, sets), Skip.Place{Input.source.whole(src), 0, 0, 0}, None{}, init)) : Input.Answer()}:
  -out = Go.canonical(src, re, init, False{})
  -go = Go.actual(Go.use(src, re), src, re, 0, init, False{})
  -want = Input.output(Input.source.whole(src), Replay.fresh(engine(re, m, sets), Skip.Place{Input.source.whole(src), 0, 0, 0}, None{}, init))
  Equal.trans(Input.Answer(), Go.go(src, re, 0, init, False{}), go, want, Go.choice(src, re, 0, init, False{}),
    Equal.trans(Input.Answer(), go, out, want, Go.begin(src, re, pat, init, False{}, lim, limit, size, code, compiled, valid, bounds),
      begin.answer(src, re, m, sets, init)))

def after.go(+src: Input.Source, +re: R.Regex, +m: R.Asc, +sets: List<&2, R.Inst>, +pat: String, +init: List<&2, Maybe<&2, U32>>,
    +s: String, +q: U32, +i: U32, +k: U32, +c: U32,
    +lim: Nat, limit: {lim == L.pow2(31n) : Nat}, size: N.lt(Compile.cfuel(re), lim), code: Code.Code(re),
    compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, valid: S.scalars(Input.source.whole(src)), bounds: Input.Bound(src),
    +at: Idle.Position(Input.source.whole(src), s, q, i, c)) ->
    {Go.go(src, re, i, init, False{}) == Input.output(Input.source.whole(src),
      Replay.fresh(engine(re, m, sets), Skip.Place{s, q, i, k}, Some{Chr{c}}, init)) : Input.Answer()}:
  -out = Go.suffix(src, re, init, False{}, s, q, c)
  -go = Go.actual(Go.use(src, re), src, re, i, init, False{})
  -want = Input.output(Input.source.whole(src), Replay.fresh(engine(re, m, sets), Skip.Place{s, q, i, k}, Some{Chr{c}}, init))
  Equal.trans(Input.Answer(), Go.go(src, re, i, init, False{}), go, want, Go.choice(src, re, i, init, False{}),
    Equal.trans(Input.Answer(), go, out, want, Go.after(src, re, pat, init, False{}, s, q, i, c, lim, limit, size, code, compiled,
      at.valid(src, s, q, i, c, valid, at), bounds, at), after.answer(src, re, m, sets, init, s, q, i, k, c)))

def Ready(+src: Input.Source, +re: R.Regex, +pat: String, +lim: Nat) -> Data:
  +Sigma<{lim == L.pow2(31n) : Nat}, _ => +Sigma<N.lt(Compile.cfuel(re), lim), _ => +Sigma<Code.Code(re), _ =>
    +Sigma<{R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, _ => +Sigma<S.scalars(Input.source.whole(src)), _ => Input.Bound(src)>>>>>

def got.origin(origin: Loop.Restart, +src: Input.Source, +re: R.Regex, +m: R.Asc, +sets: List<&2, R.Inst>, +pat: String,
    +init: List<&2, Maybe<&2, U32>>, +lim: Nat, pos: Skip.Place,
    at: Loop.StartAt(origin, src, engine(re, m, sets), pos), ready: Ready(src, re, pat, lim)) ->
    {Go.go(src, re, Skip.index(pos), init, False{}) == Input.output(Input.source.whole(src),
      Replay.fresh(engine(re, m, sets), pos, Saved.previous(origin), init)) : Input.Answer()}:
  match origin:
    case Loop.Begin{}:
      (limit, (size, (code, (compiled, (valid, bounds))))) = ready
      %Equal.sym(Skip.Place, pos, Skip.Place{Input.source.whole(src), 0, 0, 0}, at) :
        {Go.go(src, re, Skip.index(_), init, False{}) == Input.output(Input.source.whole(src),
          Replay.fresh(engine(re, m, sets), _, None{}, init)) : Input.Answer()}
      begin.go(src, re, m, sets, pat, init, lim, limit, size, code, compiled, valid, bounds)
    case Loop.After{+last}:
      Skip.Place{+s, +q, +i, +k} = pos
      (prior, _) = at
      (limit, (size, (code, (compiled, (valid, bounds))))) = ready
      after.go(src, re, m, sets, pat, init, s, q, i, k, last, lim, limit, size, code, compiled, valid, bounds, prior)

def restart(+src: Input.Source, +re: R.Regex, +m: R.Asc, +sets: List<&2, R.Inst>, +pat: String,
    +init: List<&2, Maybe<&2, U32>>, +lim: Nat, +p: U32, +want: Advance.Answer(),
    saved: Saved.Saved(src, engine(re, m, sets), p, init, want), ready: Ready(src, re, pat, lim)) ->
    {Go.go(src, re, p, init, False{}) == Input.output(Input.source.whole(src), want) : Input.Answer()}:
  (+pos, (+origin, (at, (index, eq)))) = saved
  +text = Input.source.whole(src)
  +out = Replay.fresh(engine(re, m, sets), pos, Saved.previous(origin), init)
  %index : {Go.go(src, re, _, init, False{}) == Input.output(text, want) : Input.Answer()}
  Equal.trans(Input.Answer(), Go.go(src, re, Skip.index(pos), init, False{}), Input.output(text, out), Input.output(text, want),
    got.origin(origin, src, re, m, sets, pat, init, lim, pos, at, ready),
    Equal.cong(Advance.Answer(), Input.Answer(), x => Input.output(text, x), out, want, eq))

def dispatch(+src: Input.Source, re: R.Regex, +init: List<&2, Maybe<&2, U32>>, r: Array<U32> & R.Dr) -> Input.Answer():
  R.Regex{prog, fuel, slots, start, _, _, asc, plain, _, _, _, _, _} = re
  R.exec.bytes.dr(r, Input.source.len(src), plain, prog, fuel, Cap.offsets(Input.source.whole(src), init), start, asc, False{}, slots)

def verdict(d: R.Dr, +src: Input.Source, re: R.Regex, +m: R.Asc, +sets: List<&2, R.Inst>, +pat: String,
    +init: List<&2, Maybe<&2, U32>>, +lim: Nat, +want: Advance.Answer(),
    proof: Saved.Verdict(d, src, engine(re, m, sets), init, want), ready: Ready(src, re, pat, lim)) ->
    {dispatch(src, re, init, (Skip.buffer(src), d)) == Input.output(Input.source.whole(src), want) : Input.Answer()}:
  match d re:
    case R.DNo{} R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      Equal.cong(Advance.Answer(), Input.Answer(), x => Input.output(Input.source.whole(src), x), None{}, want, proof)
    case R.DHit{+p} R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +plain, +must, +rev, +need, +needb, +gate}:
      restart(src, R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, rev, need, needb, gate}, m, sets, pat, init, lim, p, want, proof, ready)
    case R.DFull{+p} R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +plain, +must, +rev, +need, +needb, +gate}:
      restart(src, R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, rev, need, needb, gate}, m, sets, pat, init, lim, p, want, proof, ready)

def run(+src: Input.Source, +re: R.Regex, +m: R.Asc, +sets: List<&2, R.Inst>, +pat: String,
    +init: List<&2, Maybe<&2, U32>>, +lim: Nat, +want: Advance.Answer(), -r: Array<U32> & R.Dr,
    dfa: Saved.Output(src, engine(re, m, sets), init, want, r), ready: Ready(src, re, pat, lim)) ->
    {dispatch(src, re, init, r) == Input.output(Input.source.whole(src), want) : Input.Answer()}:
  (d, (eq, checked)) = dfa
  %Equal.sym(Array<U32> & R.Dr, r, (Skip.buffer(src), d), eq) :
    {dispatch(src, re, init, _) == Input.output(Input.source.whole(src), want) : Input.Answer()}
  verdict(d, src, re, m, sets, pat, init, lim, want, checked, ready)

def from.actual(+src: Input.Source, re: R.Regex, +pos: Skip.Place, +init: List<&2, Maybe<&2, U32>>) -> Bytes.Bytes & Advance.Answer():
  R.Regex{prog, fuel, slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  R.exec.bytes.from(Bytes.Bytes{Input.source.len(src), Skip.buffer(src)}, Skip.index(pos), plain, prog, fuel,
    Cap.offsets(Input.source.whole(src), init), start, asc, lead, False{}, slots)

def from.want(+src: Input.Source, re: R.Regex, +pos: Skip.Place, +origin: Loop.Restart, +init: List<&2, Maybe<&2, U32>>) -> Bytes.Bytes & Advance.Answer():
  R.Regex{+prog, +fuel, _, _, +lead, _, +asc, +plain, _, _, _, _, _} = re
  +e = Shift.scan.env(Start.env(src, pos, prog, fuel, Bool.not(plain), asc, lead))
  R.exec.bytes.fin(Input.source.len(src), Input.output(Input.source.whole(src), Replay.fresh(e, pos, Saved.previous(origin), init)))

def from.env(+src: Input.Source, re: R.Regex, +pos: Skip.Place) -> Byte.Env:
  R.Regex{prog, fuel, _, _, lead, _, asc, plain, _, _, _, _, _} = re
  Start.env(src, pos, prog, fuel, Bool.not(plain), asc, lead)

# Connect the physical DFA and its saved replay to the shipped byte entry at
# an arbitrary aligned boundary. Literal dispatch decides which boundary to use.
def from(+src: Input.Source, re: R.Regex, +pos: Skip.Place, +origin: Loop.Restart, +pat: String, +init: List<&2, Maybe<&2, U32>>,
    +lim31: Nat, +lim32: Nat, top: {lim32 == L.pow2(32n) : Nat}, +bounds: Input.Bound(src),
    tags: Replay.Tags(Shift.scan.env(from.env(src, re, pos))),
    at: Loop.StartAt(origin, src, Shift.scan.env(from.env(src, re, pos)), pos),
    ok: Cursor.PlaceOK(src, from.env(src, re, pos), pos), ready: Ready(src, re, pat, lim31)) ->
    {from.actual(src, re, pos, init) == from.want(src, re, pos, origin, init) : Bytes.Bytes & Advance.Answer()}:
  R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +plain, +must, +rev, +need, +needb, +gate} = re
  +r = {R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, rev, need, needb, gate} : R.Regex}
  +e = Shift.scan.env(Start.env(src, pos, prog, fuel, Bool.not(plain), asc, lead))
  +want = Replay.fresh(e, pos, Saved.previous(origin), init)
  -d = Start.run(src, pos, prog, fuel, Bool.not(plain), asc, lead)
  -out = Input.output(Input.source.whole(src), want)
  Equal.cong(Input.Answer(), Bytes.Bytes & Advance.Answer(), x => R.exec.bytes.fin(Input.source.len(src), x),
    dispatch(src, r, init, d), out,
    run(src, r, R.asc.or(asc), R.lead.sets(lead), pat, init, lim31, want, d,
      Start.initial.captures(src, pos, prog, fuel, Bool.not(plain), asc, lead, origin, init, lim32, top, bounds, tags, at, ok), ready))
