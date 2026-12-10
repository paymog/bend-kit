import Base
import ./regex.bend as R
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-cursor-proof.bend as Cursor
import ./dfa-lead-proof.bend as Lead
import ./dfa-plain-trace-proof.bend as Replay
import ./dfa-search-proof.bend as Search
import ./dfa-skip-cursor-proof.bend as Shift
import ./dfa-skip-proof.bend as Skip
import ./dfa-str-loop-proof.bend as Loop
import ./dfa-str-start-proof.bend as Start
import ./pike-dispatch-proof.bend as Pike
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def id(+p: U32) -> U32:
  Bool.pick(U32, U32.is_eq(p, 0), 0, 1)

def tail(n: Nat, +s: String) -> {Cursor.at(n, Cursor.At{s, 1}, False{}) == Cursor.At{R.str.drop(n, s), 1} : Cursor.Cursor}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      match s:
        case SNil{}:
          Cursor.empty(j, 1, False{})
        case SCon{Chr{_}, t}:
          tail(j, t)

def at.index(n: Nat, +s: String, bound: N.le(n, String.length(s))) ->
    {Cursor.at(n, Cursor.At{s, 0}, False{}) == Cursor.At{R.str.drop(n, s), Bool.pick(U32, Nat.is_eq(n, 0n), 0, 1)} : Cursor.Cursor}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      match s:
        case SNil{}:
          Empty.absurd({Cursor.at(j, Cursor.At{SNil{}, 0}, False{}) == Cursor.At{SNil{}, 1} : Cursor.Cursor}, N.internal_false_ne_true(bound))
        case SCon{Chr{_}, t}:
          tail(j, t)

def cursor(+p: U32, +s: String, bound: N.le(U32.to_nat(p), String.length(s))) ->
    {Cursor.at(U32.to_nat(p), Cursor.At{s, 0}, False{}) == Cursor.At{R.str.drop(U32.to_nat(p), s), id(p)} : Cursor.Cursor}:
  %Equal.sym(Bool, U32.is_eq(p, 0), Nat.is_eq(U32.to_nat(p), 0n), L.u32_is_eq_nat(p, 0)) :
    {Cursor.at(U32.to_nat(p), Cursor.At{s, 0}, False{}) == Cursor.At{R.str.drop(U32.to_nat(p), s), Bool.pick(U32, _, 0, 1)} : Cursor.Cursor}
  at.index(U32.to_nat(p), s, bound)

def small(zero: Bool) -> N.lt(U32.to_nat(Bool.pick(U32, zero, 0, 1)), 3n):
  match zero:
    case True{}:
      {==}
    case False{}:
      {==}

def remaining(+s: String, +p: U32) -> U32:
  (U32.from_nat(String.length(s)) - p : U32)

def steps(+len: U32) -> Nat:
  Nat.add(Nat.mul(3n, U32.to_nat(len)), 8n)

def reframe(d: R.Dr, +s: String, +prog: R.Trie<R.Inst>, +fuel: Nat, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +a: U32, +b: U32, +limit: Nat, +want: Bool,
    verdict: Loop.Verdict(d, Loop.Env{Cursor.At{s, 0}, prog, fuel, False{}, lead, asc, R.dk.depth(a), R.dk.cap(a), limit}, want)) ->
    Loop.Verdict(d, Loop.Env{Cursor.At{s, 0}, prog, fuel, False{}, lead, asc, R.dk.depth(b), R.dk.cap(b), limit}, want):
  match d:
    case R.DNo{}:
      verdict
    case R.DHit{_}:
      verdict
    case R.DFull{_}:
      verdict

def Verdict(re: R.Regex, +p: U32, +s: String, +limit: Nat) -> Data:
  R.Regex{+prog, +fuel, _, _, +lead, _, +asc, ok, _, _, _, _, _} = re
  +len = remaining(s, p)
  +r = R.str.drop(U32.to_nat(p), s)
  +wb = Bool.not(ok)
  +want = Trace.trace(r, R.dk.key(id(p), Nil{}), prog, fuel, wb)
  Loop.Verdict(Start.cached(steps(len), r, p, id(p), len, prog, fuel, wb, lead, asc),
    Loop.Env{Cursor.At{s, 0}, prog, fuel, wb, lead, asc, R.dk.depth(Replay.rest(s)), R.dk.cap(Replay.rest(s)), limit}, want)

def cached.body(+p: U32, +s: String, +prog: R.Trie<R.Inst>, +fuel: Nat, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +limit: Nat,
    fit: N.lt(String.length(s), limit), lim: {limit == L.pow2(32n) : Nat}, +bound: N.le(U32.to_nat(p), String.length(s)),
    lead_safe: Skip.SafeLead(lead, asc, R.str.drop(U32.to_nat(p), s), id(p), prog, fuel, False{})) ->
    Loop.Verdict(Start.cached(steps(remaining(s, p)), R.str.drop(U32.to_nat(p), s), p, id(p), remaining(s, p), prog, fuel, False{}, lead, asc),
      Loop.Env{Cursor.At{s, 0}, prog, fuel, False{}, lead, asc, R.dk.depth(Replay.rest(s)), R.dk.cap(Replay.rest(s)), limit},
      Trace.trace(R.str.drop(U32.to_nat(p), s), R.dk.key(id(p), Nil{}), prog, fuel, False{})):
  +r = R.str.drop(U32.to_nat(p), s)
  +len = remaining(s, p)
  +want = Trace.trace(r, R.dk.key(id(p), Nil{}), prog, fuel, False{})
  +d = Start.cached(steps(len), r, p, id(p), len, prog, fuel, False{}, lead, asc)
  +count = Shift.drop.length(U32.to_nat(p), s, bound)
  reframe(d, s, prog, fuel, lead, asc, len, Replay.rest(s), limit, want,
    Start.initial(steps(len), r, p, id(p), len, Cursor.At{s, 0}, prog, fuel, False{}, lead, asc, limit, lim, small(U32.is_eq(p, 0)),
      (%Equal.sym(Nat, Nat.add(String.length(r), U32.to_nat(p)), String.length(s), count) : N.lt(_, limit); fit),
      cursor(p, s, bound), count, lead_safe))

def cached(+pat: String, +re: R.Regex, +p: U32, +s: String, +limit: Nat, fit: N.lt(String.length(s), limit), lim: {limit == L.pow2(32n) : Nat},
    bound: N.le(U32.to_nat(p), String.length(s)), +proved: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, plain: {Replay.plain(re) == True{} : Bool}) ->
    Verdict(re, p, s, limit):
  R.Regex{+prog, +fuel, _, _, +lead, _, +asc, +ok, _, _, _, _, _} = re
  +len = remaining(s, p)
  +r = R.str.drop(U32.to_nat(p), s)
  %Equal.sym(Bool, ok, True{}, plain) : Loop.Verdict(Start.cached(steps(len), r, p, id(p), len, prog, fuel, Bool.not(_), lead, asc),
    Loop.Env{Cursor.At{s, 0}, prog, fuel, Bool.not(_), lead, asc, R.dk.depth(Replay.rest(s)), R.dk.cap(Replay.rest(s)), limit},
    Trace.trace(r, R.dk.key(id(p), Nil{}), prog, fuel, Bool.not(_)))
  cached.body(p, s, prog, fuel, lead, asc, limit, fit, lim, bound, (%proved : Lead.Compiled(_, r, id(p), False{}); Lead.compile(pat, r, id(p), False{})))

def answer(+d: R.Dr, +re: R.Regex, +pat: String, +s: String, +limit: Nat, +want: Bool,
    +fit: N.lt(String.length(s), limit), +lim: {limit == L.pow2(32n) : Nat},
    +proved: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, +verdict: Pike.Verdict(re, d, s, limit, want)) ->
    {Pike.dispatch(re, d, s, Nil{}, True{}) == want : Bool}:
  R.Regex{+prog, +fuel, _, _, +lead, _, +asc, +ok, _, _, _, _, _} = re
  Equal.trans(Bool, Pike.dispatch(re, d, s, Nil{}, True{}), Pike.dispatch(re, d, s, Nil{}, False{}), want,
    Pike.dispatch.agrees(d, re, pat, s, Nil{}, limit, want, fit, lim, proved, verdict),
    Replay.replay.dispatch(d, s, ok, prog, fuel, Nil{}, lead, asc, limit, want, (%lim : N.lt(String.length(s), _); fit),
      (%proved : Replay.CompiledTags(_); Replay.compile.tags(pat)), verdict))

def AnswerAt(re: R.Regex, +p: U32, +r: String, +s: String) -> Data:
  R.Regex{+prog, +fuel, slots, start, lead, _, asc, +ok, _, _, _, _, _} = re
  {Search.accepted(R.exec.at(p, r, s, True{}, prog, fuel, slots, start, lead, asc, ok)) ==
    Trace.trace(r, R.dk.key(id(p), Nil{}), prog, fuel, Bool.not(ok)) : Bool}

def Answer(+re: R.Regex, +p: U32, +s: String) -> Data:
  AnswerAt(re, p, R.str.drop(U32.to_nat(p), s), s)

def aligned(+re: R.Regex, +p: U32, +r: String, +s: String, +t: String, exact: {r == t : String},
    proof: AnswerAt(re, p, t, s)) -> AnswerAt(re, p, r, s):
  %Equal.sym(String, r, t, exact) : AnswerAt(re, p, _, s)
  proof

# The real cached entry and its Pike replay preserve the verdict at any
# representable restart for a compiled program without word boundaries.
def at(+pat: String, +re: R.Regex, +p: U32, +s: String, +limit: Nat, +fit: N.lt(String.length(s), limit), +lim: {limit == L.pow2(32n) : Nat},
    bound: N.le(U32.to_nat(p), String.length(s)), +proved: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, plain: {Replay.plain(re) == True{} : Bool}) ->
    Answer(re, p, s):
  R.Regex{+prog, +fuel, _, _, +lead, _, +asc, +ok, _, _, _, _, _} = re
  +len = remaining(s, p)
  +r = R.str.drop(U32.to_nat(p), s)
  +wb = Bool.not(ok)
  +d = Start.cached(steps(len), r, p, id(p), len, prog, fuel, wb, lead, asc)
  +want = Trace.trace(r, R.dk.key(id(p), Nil{}), prog, fuel, wb)
  answer(d, re, pat, s, limit, want, fit, lim, proved, cached(pat, re, p, s, limit, fit, lim, bound, proved, plain))
