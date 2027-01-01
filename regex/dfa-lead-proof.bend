import Base
import ./regex.bend as R
import ./lead-sets-proof.bend as Sets
import ./dfa-first-proof.bend as First
import ./dfa-skip-proof.bend as Skip
import ./dfa-str-start-proof.bend as Start
import ./dfa-str-loop-proof.bend as Loop
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-cursor-proof.bend as Cursor
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def guard(hit: Bool, +c: U32, +sets: List<&2, R.Inst>, +prog: R.Trie<R.Inst>, +fuel: Nat, +kind: U32,
    eq: {R.lead.has(c, R.sets.asc(sets, R.Asc{0, 0, 0, 0}), sets) == hit : Bool},
    no: First.NoStart(Some{sets}, prog, fuel, kind, c)) ->
    Skip.Guard(hit, R.dfa.go(prog, fuel, R.dk.key(kind, Nil{}), Some{Chr{c}})):
  match hit:
    case True{}:
      Unit{}
    case False{}:
      no(Equal.trans(Bool, R.starts(sets, c), R.lead.has(c, R.sets.asc(sets, R.Asc{0, 0, 0, 0}), sets), False{},
        Equal.sym(Bool, R.lead.has(c, R.sets.asc(sets, R.Asc{0, 0, 0, 0}), sets), R.starts(sets, c), Sets.membership(c, sets)), eq))

def prepend(lead: Maybe<&2, List<&2, R.Inst>>, +s: String, +kind: U32, +c: U32, +wb: Bool, +prog: R.Trie<R.Inst>, +fuel: Nat,
    no: First.NoStart(lead, prog, fuel, kind, c), tail: Skip.SafeLead(lead, R.asc(lead), s, R.dk.of(wb, c), prog, fuel, wb)) ->
    Skip.SafeLead(lead, R.asc(lead), SCon{Chr{c}, s}, kind, prog, fuel, wb):
  match lead:
    case None{}:
      Unit{}
    case Some{+sets}:
      +hit = R.lead.has(c, R.sets.asc(sets, R.Asc{0, 0, 0, 0}), sets)
      (guard(hit, c, sets, prog, fuel, kind, {==}, no), tail)

def Built(r: R.Regex, +s: String, +kind: U32, +wb: Bool) -> Data:
  R.Regex{prog, fuel, _, _, +lead, _, _, _, _, _, _, _, _} = r
  Skip.SafeLead(lead, R.asc(lead), s, kind, prog, fuel, wb)

def empty(r: R.Regex, +kind: U32, +wb: Bool) -> Built(r, SNil{}, kind, wb):
  match r:
    case R.Regex{_, _, _, _, lead, _, _, _, _, _, _, _, _}:
      match lead:
        case None{}:
          Unit{}
        case Some{_}:
          Unit{}

def extend(r: R.Regex, +s: String, +kind: U32, +c: U32, +wb: Bool,
    no: First.BuiltSafe(r, kind, c), tail: Built(r, s, R.dk.of(wb, c), wb)) -> Built(r, SCon{Chr{c}, s}, kind, wb):
  match r:
    case R.Regex{prog, fuel, _, _, lead, _, _, _, _, _, _, _, _}:
      prepend(lead, s, kind, c, wb, prog, fuel, no, tail)

def build(+s: String, +node: R.Node, +groups: U32, +kind: U32, +wb: Bool) -> Built(R.build(node, groups), s, kind, wb):
  match s:
    case SNil{}:
      empty(R.build(node, groups), kind, wb)
    case SCon{Chr{+x}, +t}:
      extend(R.build(node, groups), t, kind, x, wb, First.build(node, groups, kind, x), build(t, node, groups, R.dk.of(wb, x), wb))

def Compiled(r: Maybe<&2, R.Regex>, +s: String, +kind: U32, +wb: Bool) -> Data:
  match r:
    case None{}:
      Unit
    case Some{R.Regex{prog, fuel, _, _, lead, _, asc, _, _, _, _, _, _}}:
      Skip.SafeLead(lead, asc, s, kind, prog, fuel, wb)

def compile.fin(ps: R.Ps, +s: String, +kind: U32, +wb: Bool) -> Compiled(R.compile.fin(ps), s, kind, wb):
  match ps:
    case R.PsFail{}:
      Unit{}
    case R.Ps{n, _, stack, alts, cur}:
      match stack:
        case Nil{}:
          build(s, R.alt.go(alts, R.seq(cur)), n, kind, wb)
        case Con{_, _}:
          Unit{}

def compile.parse(ts: Maybe<&2, List<&2, R.Tok>>, +s: String, +kind: U32, +wb: Bool) -> Compiled(R.compile.parse(ts), s, kind, wb):
  match ts:
    case None{}:
      Unit{}
    case Some{toks}:
      compile.fin(R.parse(toks, R.Ps{1, False{}, Nil{}, Nil{}, Nil{}}), s, kind, wb)

# No hypothesis on lead membership is needed for a compiled pattern.
def compile(pat: String, +s: String, +kind: U32, +wb: Bool) -> Compiled(R.compile(pat), s, kind, wb):
  compile.parse(R.lex.tokens(pat), s, kind, wb)

def SearchResult(r: Maybe<&2, R.Regex>, +f: Nat, +s: String, +i: U32, +id: U32, +len: U32, +whole: Cursor.Cursor,
    +wb: Bool, +limit: Nat) -> Data:
  match r:
    case None{}:
      Unit
    case Some{R.Regex{+prog, +fuel, _, _, +lead, _, +asc, _, _, _, _, _, _}}:
      Loop.Verdict(Start.cached(f, s, i, id, len, prog, fuel, wb, lead, asc),
        Loop.Env{whole, prog, fuel, wb, lead, asc, R.dk.depth(len), R.dk.cap(len), limit},
        Trace.trace(s, R.dk.key(id, Nil{}), prog, fuel, wb))

def cached(r: Maybe<&2, R.Regex>, +f: Nat, +s: String, +i: U32, +id: U32, +len: U32, +whole: Cursor.Cursor,
    +wb: Bool, +limit: Nat, lim: {limit == L.pow2(32n) : Nat}, small: N.lt(U32.to_nat(id), 3n),
    fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit),
    at: {Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{s, id} : Cursor.Cursor}, count: Loop.Counted(s, i, whole),
    safe: Compiled(r, s, id, wb)) ->
    SearchResult(r, f, s, i, id, len, whole, wb, limit):
  match r:
    case None{}:
      Unit{}
    case Some{R.Regex{prog, fuel, _, _, lead, _, asc, _, _, _, _, _, _}}:
      Start.initial(f, s, i, id, len, whole, prog, fuel, wb, lead, asc, limit, lim, small, fit, at, count, safe)

# The initialized cached search for a compiled pattern needs only cursor and size bounds.
def search(+pat: String, +f: Nat, +s: String, +i: U32, +id: U32, +len: U32, +whole: Cursor.Cursor, +wb: Bool,
    +limit: Nat, lim: {limit == L.pow2(32n) : Nat}, small: N.lt(U32.to_nat(id), 3n),
    fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit),
    at: {Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{s, id} : Cursor.Cursor}, count: Loop.Counted(s, i, whole)) ->
    SearchResult(R.compile(pat), f, s, i, id, len, whole, wb, limit):
  cached(R.compile(pat), f, s, i, id, len, whole, wb, limit, lim, small, fit, at, count, compile(pat, s, id, wb))
