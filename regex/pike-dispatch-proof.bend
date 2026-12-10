import Base
import ./regex.bend as R
import ./pike-skip-proof.bend as Pike
import ./dfa-plain-trace-proof.bend as Replay
import ./dfa-search-proof.bend as Search
import ./dfa-str-start-proof.bend as Start
import ./dfa-str-loop-proof.bend as Loop
import ./dfa-cursor-proof.bend as Cursor
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Verdict(re: R.Regex, +d: R.Dr, +s: String, +limit: Nat, +want: Bool) -> Data:
  R.Regex{prog, fuel, _, _, lead, _, asc, ok, _, _, _, _, _} = re
  +rest = Replay.rest(s)
  Loop.Verdict(d, Loop.Env{Cursor.At{s, 0}, prog, fuel, Bool.not(ok), lead, asc, R.dk.depth(rest), R.dk.cap(rest), limit}, want)

def dispatch(+re: R.Regex, +d: R.Dr, +s: String, +init: List<&2, Maybe<&2, U32>>, +useSkips: Bool) -> Bool:
  R.Regex{prog, fuel, _, start, lead, _, asc, _, _, _, _, _, _} = re
  +total = U32.from_nat(String.length(s))
  Search.accepted(R.exec.dr(d, True{}, s, total, prog, fuel, init,
    Bool.pick(Maybe<&2, List<&2, R.Inst>>, useSkips, start, None{}), Bool.pick(Maybe<&2, List<&2, R.Inst>>, useSkips, lead, None{}),
    Bool.pick(Maybe<&2, R.Asc>, useSkips, asc, None{})))

def dispatch.agrees(d: R.Dr, +re: R.Regex, +pat: String, +s: String, +init: List<&2, Maybe<&2, U32>>, +limit: Nat, +want: Bool,
    fit: N.lt(String.length(s), limit), lim: {limit == L.pow2(32n) : Nat}, proved: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    verdict: Verdict(re, d, s, limit, want)) ->
    {dispatch(re, d, s, init, True{}) == dispatch(re, d, s, init, False{}) : Bool}:
  match d:
    case R.DNo{}:
      R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
      {==}
    case R.DHit{_}:
      R.Regex{_, _, _, _, _, _, _, _, _, _, _, _, _} = re
      {==}
    case R.DFull{+p}:
      R.Regex{+prog, +fuel, _, +start, +lead, _, +asc, _, _, _, _, _, _} = re
      (_, bound) = verdict
      +total = U32.from_nat(String.length(s))
      Equal.cong(Maybe<&2, List<&2, Maybe<&2, U32>>>, Bool, Search.accepted,
        R.exec.pike(s, p, total, prog, fuel, init, start, lead, asc, True{}),
        R.exec.pike(s, p, total, prog, fuel, init, None{}, None{}, None{}, True{}),
        Pike.exec(pat, re, s, p, init, True{}, limit, lim, fit, bound, proved))

def AtZero(re: R.Regex, +s: String) -> Data:
  R.Regex{+prog, +fuel, slots, start, lead, _, asc, ok, _, _, _, _, _} = re
  {Search.accepted(R.exec.at(0, s, s, True{}, prog, fuel, slots, start, lead, asc, ok)) ==
    Search.accepted(R.exec.pike(s, 0, U32.from_nat(String.length(s)), prog, fuel, Nil{}, None{}, None{}, None{}, True{})) : Bool}

def at.zero(+pat: String, +re: R.Regex, +s: String, +limit: Nat, +fit: N.lt(String.length(s), limit), +lim: {limit == L.pow2(32n) : Nat},
    +proved: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) -> AtZero(re, s):
  R.Regex{+prog, +fuel, _, _, +lead, _, +asc, +ok, _, _, _, _, _} = re
  +total = U32.from_nat(String.length(s))
  +wb = Bool.not(ok)
  +rest = Replay.rest(s)
  +d = Start.cached(Replay.steps(s), s, 0, 0, rest, prog, fuel, wb, lead, asc)
  +want = Search.accepted(R.exec.pike(s, 0, total, prog, fuel, Nil{}, None{}, None{}, None{}, True{}))
  +verdict : Verdict(re, d, s, limit, want) = (
    %proved : Replay.InitialPike(_, s, Nil{}, limit)
    Replay.pike(pat, s, Nil{}, limit, lim, fit))
  Equal.trans(Bool, dispatch(re, d, s, Nil{}, True{}), dispatch(re, d, s, Nil{}, False{}), want,
    dispatch.agrees(d, re, pat, s, Nil{}, limit, want, fit, lim, proved, verdict),
    Replay.replay.dispatch(d, s, ok, prog, fuel, Nil{}, lead, asc, limit, want, (%lim : N.lt(String.length(s), _); fit),
      (%proved : Replay.CompiledTags(_); Replay.compile.tags(pat)), verdict))
