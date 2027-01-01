import Base
import ./regex.bend as R
import ./capture-dfa-advance-proof.bend as A
import ./capture-dfa-skip-proof.bend as Capture
import ./capture-dfa-reset-proof.bend as Reset
import ./capture-str-skip-proof.bend as Skip
import ./dfa-byte-skip-proof.bend as B
import ./dfa-cursor-proof.bend as Cursor
import ./dfa-search-proof.bend as Search
import ./dfa-skip-cursor-proof.bend as Shift
import ./pike-skip-proof.bend as Pike
import ./capture-str-monitor-proof.bend as Caps
import ./capture-dfa-monitor-proof.bend as Monitor
import ./capture-byte-entry-proof.bend as ByteEntry
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-lead-proof.bend as Lead
import ./dfa-plain-trace-proof.bend as Plain
import ./dfa-str-loop-proof.bend as Loop
import ./dfa-str-start-proof.bend as Start
import ./pike-restart-proof.bend as Restart
import ./dfa-skip-proof.bend as Guard
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def context(+wb: Bool, prev: Maybe<&2, Char>) -> Search.SameContext(wb, R.dk.prev(Cursor.prev.kind(wb, prev)), prev):
  match prev:
    case None{}:
      Reset.refl(wb, None{})
    case Some{Chr{c}}:
      Capture.prev.after(wb, c)

def at.parts(e: B.Engine, cur: Cursor.Cursor, +p: U32, +init: List<&2, Maybe<&2, U32>>) ->
    {Skip.at(e, cur, p, init) == Skip.answer(e, Cursor.suffix(cur), p, Cursor.kind(cur), init) : A.Answer()}:
  Cursor.At{_, _} = cur
  {==}

def finish(+s: String, +p: U32, +e: B.Engine, +init: List<&2, Maybe<&2, U32>>) -> A.Answer():
  Skip.at(e, Cursor.at(U32.to_nat(p), Cursor.At{s, 0}, B.word.boundaries(e)), p, init)

def exact(+s: String, +p: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    fit: N.lt(String.length(s), L.pow2(32n)), bound: N.le(U32.to_nat(p), String.length(s))) ->
    {R.exec.pike(s, p, U32.from_nat(String.length(s)), prog, fuel, init, None{}, None{}, None{}, False{}) ==
      A.answer(A.Engine{prog, fuel, False{}, init}, A.At{R.str.drop(U32.to_nat(p), s), p, R.str.prev.if(U32.is_eq(p, 0), p, s), Nil{}}) : A.Answer()}:
  +t = R.str.drop(U32.to_nat(p), s)
  +n = String.length(t)
  +remaining = U32.to_nat((U32.from_nat(String.length(s)) - p : U32))
  +prev = R.str.prev.if(U32.is_eq(p, 0), p, s)
  +vm = R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, fuel, init, None{}, p, prev, String.get(t, 0n))
  +goal = A.answer(A.Engine{prog, fuel, False{}, init}, A.At{t, p, prev, Nil{}})
  %Equal.sym(Nat, remaining, n, Shift.replay.length(s, p, fit, bound)) :
    {R.run(Nat.add(_, 1n), t, prog, fuel, init, None{}, None{}, None{}, False{}, p, vm) == goal : A.Answer()}
  %Equal.sym(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), N.add_succ(n, 0n)) :
    {R.run(_, t, prog, fuel, init, None{}, None{}, None{}, False{}, p, vm) == goal : A.Answer()}
  %Equal.sym(Nat, Nat.add(n, 0n), n, N.add_zero(n)) :
    {R.run(1n+_, t, prog, fuel, init, None{}, None{}, None{}, False{}, p, vm) == goal : A.Answer()}
  {==}

def plain(+s: String, +p: U32, e: B.Engine, +init: List<&2, Maybe<&2, U32>>,
    fit: N.lt(String.length(s), L.pow2(32n)), +bound: N.le(U32.to_nat(p), String.length(s)), tags: Capture.Tags(e)) ->
    {finish(s, p, e, init) == R.exec.pike(s, p, U32.from_nat(String.length(s)), A.Engine.prog(Capture.engine(e, init)),
      A.Engine.fuel(Capture.engine(e, init)), init, None{}, None{}, None{}, False{}) : A.Answer()}:
  B.Engine{+prog, +fuel, +wb, +m, +sets} = e
  +k = U32.to_nat(p)
  +c = Cursor.at(k, Cursor.At{s, 0}, wb)
  +t = R.str.drop(k, s)
  +prev = R.str.prev.if(U32.is_eq(p, 0), p, s)
  +kind = Cursor.prev.kind(wb, prev)
  +eng = {B.Engine{prog, fuel, wb, m, sets} : B.Engine}
  +target = R.exec.pike(s, p, U32.from_nat(String.length(s)), prog, fuel, init, None{}, None{}, None{}, False{})
  %Equal.sym(A.Answer(), Skip.at(eng, c, p, init), Skip.answer(eng, Cursor.suffix(c), p, Cursor.kind(c), init), at.parts(eng, c, p, init)) :
    {_ == target : A.Answer()}
  %Equal.sym(String, Cursor.suffix(c), t, Cursor.drop(k, s, 0, wb)) :
    {Skip.answer(eng, _, p, Cursor.kind(c), init) == target : A.Answer()}
  %Equal.sym(U32, Cursor.kind(c), kind, Cursor.previous.word(s, p, wb, bound)) :
    {Skip.answer(eng, t, p, _, init) == target : A.Answer()}
  +from = A.answer(A.Engine{prog, fuel, wb, init}, A.At{t, p, R.dk.prev(kind), Nil{}})
  +to = A.answer(A.Engine{prog, fuel, wb, init}, A.At{t, p, prev, Nil{}})
  Equal.trans(A.Answer(), from, to, target,
    Capture.normalize(prog, fuel, wb, init, t, p, R.dk.prev(kind), prev, Nil{}, tags, context(wb, prev)),
    Equal.sym(A.Answer(), target, to, exact(s, p, prog, fuel, init, fit, bound)))

def engine(re: R.Regex) -> B.Engine:
  R.Regex{prog, fuel, _, _, lead, _, asc, plain, _, _, _, _, _} = re
  B.Engine{prog, fuel, Bool.not(plain), R.asc.or(asc), R.lead.sets(lead)}

def replay(re: R.Regex, +s: String, +p: U32, +init: List<&2, Maybe<&2, U32>>, +useSkips: Bool) -> A.Answer():
  R.Regex{prog, fuel, _, start, lead, _, asc, _, _, _, _, _, _} = re
  R.exec.pike(s, p, U32.from_nat(String.length(s)), prog, fuel, init,
    Bool.pick(Maybe<&2, List<&2, R.Inst>>, useSkips, start, None{}),
    Bool.pick(Maybe<&2, List<&2, R.Inst>>, useSkips, lead, None{}),
    Bool.pick(Maybe<&2, R.Asc>, useSkips, asc, None{}), False{})

def plain.actual(re: R.Regex, +s: String, +p: U32, +init: List<&2, Maybe<&2, U32>>,
    fit: N.lt(String.length(s), L.pow2(32n)), bound: N.le(U32.to_nat(p), String.length(s)), tags: Capture.Tags(engine(re))) ->
    {finish(s, p, engine(re), init) == replay(re, s, p, init, False{}) : A.Answer()}:
  R.Regex{prog, fuel, _, _, lead, _, asc, ok, _, _, _, _, _} = re
  plain(s, p, B.Engine{prog, fuel, Bool.not(ok), R.asc.or(asc), R.lead.sets(lead)}, init, fit, bound, tags)

def Saved(+s: String, +p: U32, +e: B.Engine, +init: List<&2, Maybe<&2, U32>>, +want: A.Answer()) -> Data:
  +Sigma<N.le(U32.to_nat(p), String.length(s)), _ => {finish(s, p, e, init) == want : A.Answer()}>

def Verdict(d: R.Dr, +s: String, +e: B.Engine, +init: List<&2, Maybe<&2, U32>>, +want: A.Answer()) -> Data:
  match d:
    case R.DNo{}:
      {None{} == want : A.Answer()}
    case R.DHit{p}:
      Saved(s, p, e, init, want)
    case R.DFull{p}:
      Saved(s, p, e, init, want)

def replay.compiled(+pat: String, re: R.Regex, +s: String, +p: U32, +init: List<&2, Maybe<&2, U32>>,
    +limit: Nat, +lim: {limit == L.pow2(32n) : Nat}, +fit: N.lt(String.length(s), limit), +want: A.Answer(),
    tags: Capture.Tags(engine(re)), made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    saved: Saved(s, p, engine(re), init, want)) -> {replay(re, s, p, init, True{}) == want : A.Answer()}:
  R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +ok, +must, +rev, +need, +needb, +gate} = re
  (+bound, got) = saved
  +r = {R.Regex{prog, fuel, slots, start, lead, bits, asc, ok, must, rev, need, needb, gate} : R.Regex}
  +raw = replay(r, s, p, init, False{})
  +model = finish(s, p, engine(r), init)
  +actual = replay(r, s, p, init, True{})
  same : {model == raw : A.Answer()} = plain.actual(r, s, p, init, (%lim : N.lt(String.length(s), _); fit), bound, tags)
  redo : {actual == raw : A.Answer()} = Pike.exec(pat, r, s, p, init, False{}, limit, lim, fit, bound, made)
  Equal.trans(A.Answer(), actual, raw, want, redo,
    Equal.trans(A.Answer(), raw, model, want, Equal.sym(A.Answer(), model, raw, same), got))

def dispatch(d: R.Dr, re: R.Regex, +s: String, +init: List<&2, Maybe<&2, U32>>) -> A.Answer():
  R.Regex{prog, fuel, _, start, lead, _, asc, _, _, _, _, _, _} = re
  R.exec.dr(d, False{}, s, U32.from_nat(String.length(s)), prog, fuel, init, start, lead, asc)

def dispatch.compiled(d: R.Dr, +pat: String, re: R.Regex, +s: String, +init: List<&2, Maybe<&2, U32>>,
    +limit: Nat, lim: {limit == L.pow2(32n) : Nat}, fit: N.lt(String.length(s), limit), +want: A.Answer(),
    tags: Capture.Tags(engine(re)), made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    saved: Verdict(d, s, engine(re), init, want)) -> {dispatch(d, re, s, init) == want : A.Answer()}:
  match d re:
    case R.DNo{} R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      saved
    case R.DHit{+p} R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +ok, +must, +rev, +need, +needb, +gate}:
      replay.compiled(pat, R.Regex{prog, fuel, slots, start, lead, bits, asc, ok, must, rev, need, needb, gate}, s, p, init,
        limit, lim, fit, want, tags, made, saved)
    case R.DFull{+p} R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +ok, +must, +rev, +need, +needb, +gate}:
      replay.compiled(pat, R.Regex{prog, fuel, slots, start, lead, bits, asc, ok, must, rev, need, needb, gate}, s, p, init,
        limit, lim, fit, want, tags, made, saved)

def observed(d: R.Dr, +s: String, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +depth: Nat, +cap: U32, +limit: Nat,
    +init: List<&2, Maybe<&2, U32>>, +answer: A.Answer(), +ok: Bool, +tags: Capture.Tags(B.Engine{prog, fuel, wb, R.asc.or(asc), R.lead.sets(lead)}),
    proof: Loop.Checked(d, Loop.Env{Cursor.At{s, 0}, prog, fuel, wb, lead, asc, depth, cap, limit}, ok, Monitor.Captures{init, answer, tags})) ->
    Verdict(d, s, B.Engine{prog, fuel, wb, R.asc.or(asc), R.lead.sets(lead)}, init, answer):
  match d:
    case R.DNo{}:
      (_, got) = proof
      got
    case R.DHit{_}:
      ((_, (_, bound)), got) = proof
      (bound, got)
    case R.DFull{_}:
      ((_, bound), got) = proof
      (bound, got)

def wb(re: R.Regex) -> Bool:
  R.Regex{_, _, _, _, _, _, _, plain, _, _, _, _, _} = re
  Bool.not(plain)

def exec.at(re: R.Regex, +p: U32, +s: String) -> A.Answer():
  R.Regex{prog, fuel, slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  R.exec.at(p, R.str.drop(U32.to_nat(p), s), s, False{}, prog, fuel, slots, start, lead, asc, plain)

def init(re: R.Regex) -> List<&2, Maybe<&2, U32>>:
  R.Regex{_, _, slots, _, _, _, _, _, _, _, _, _, _} = re
  List.replicate(Maybe<&2, U32>, slots, None{})

def at.compiled(+pat: String, re: R.Regex, +p: U32, +s: String, +limit: Nat,
    +lim: {limit == L.pow2(32n) : Nat}, +fit: N.lt(String.length(s), limit), +bound: N.le(U32.to_nat(p), String.length(s)),
    +made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    +at: {Cursor.at(U32.to_nat(p), Cursor.At{s, 0}, wb(re)) == Cursor.At{R.str.drop(U32.to_nat(p), s), Restart.id(p)} : Cursor.Cursor}) ->
    {exec.at(re, p, s) == finish(s, p, engine(re), init(re)) : A.Answer()}:
  R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +plain, +must, +rev, +need, +needb, +gate} = re
  +r = {R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, rev, need, needb, gate} : R.Regex}
  +wb = Bool.not(plain)
  +e = engine(r)
  +t = R.str.drop(U32.to_nat(p), s)
  +id = Restart.id(p)
  +len = Restart.remaining(s, p)
  +f = Restart.steps(len)
  +d = Start.cached(f, t, p, id, len, prog, fuel, wb, lead, asc)
  +in = init(r)
  +ok = Trace.trace(t, R.dk.key(id, Nil{}), prog, fuel, wb)
  +goal = Skip.answer(e, t, p, id, in)
  +count = Shift.drop.length(U32.to_nat(p), s, bound)
  +tags : Capture.Tags(e) = ByteEntry.context(plain, prog, (%made : Plain.CompiledTags(_); Plain.compile.tags(pat)))
  safe : Guard.SafeLead(lead, asc, t, id, prog, fuel, wb) = (%made : Lead.Compiled(_, t, id, wb); Lead.compile(pat, t, id, wb))
  check : Loop.Checked(d, Loop.Env{Cursor.At{s, 0}, prog, fuel, wb, lead, asc, R.dk.depth(len), R.dk.cap(len), limit}, ok, Monitor.Captures{in, goal, tags}) =
    Start.initial.watch(f, t, p, id, len, Cursor.At{s, 0}, prog, fuel, wb, lead, asc, limit, lim, Restart.small(U32.is_eq(p, 0)),
    (%Equal.sym(Nat, Nat.add(String.length(t), U32.to_nat(p)), String.length(s), count) : N.lt(_, limit); fit), at, count, safe,
    Monitor.Captures{in, goal, tags}, Caps.initial(Cursor.At{s, 0}, e, t, p, R.dk.key(id, Nil{}), in, tags, {==}, at))
  %Equal.sym(Cursor.Cursor, Cursor.at(U32.to_nat(p), Cursor.At{s, 0}, wb), Cursor.At{t, id}, at) :
    {exec.at(r, p, s) == Skip.at(e, _, p, in) : A.Answer()}
  dispatch.compiled(d, pat, r, s, in, limit, lim, fit, goal, tags, made,
    observed(d, s, prog, fuel, wb, lead, asc, R.dk.depth(len), R.dk.cap(len), limit, in, goal, ok, tags, check))
