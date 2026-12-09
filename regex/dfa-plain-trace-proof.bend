import Base
import ./regex.bend as R
import ./dfa-search-proof.bend as Search
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-learn-proof.bend as Learn
import ./dfa-lead-proof.bend as Lead
import ./dfa-str-start-proof.bend as Start
import ./dfa-str-loop-proof.bend as Loop
import ./dfa-cursor-proof.bend as Cursor
import ./dfa-skip-proof.bend as Skip
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def both.left(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def both.right(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Empty.absurd({b == True{} : Bool}, N.internal_false_ne_true(h))

def list.tags(xs: List<&2, R.Inst>, +plain: {R.bits.plain(xs) == True{} : Bool}) -> Search.ListTagsWith(2n, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{R.IAssert{+k}, +t}:
      +a = U32.is_lt(k, 2)
      +b = R.bits.plain(t)
      ((%L.u32_is_lt_nat(k, 2) : {_ == True{} : Bool}; both.left(a, b, plain)), list.tags(t, both.right(a, b, plain)))
    case Con{R.ISet{_, _}, t}:
      (Unit{}, list.tags(t, plain))
    case Con{R.ISplit{_, _}, t}:
      (Unit{}, list.tags(t, plain))
    case Con{R.IJmp{_}, t}:
      (Unit{}, list.tags(t, plain))
    case Con{R.ISave{_}, t}:
      (Unit{}, list.tags(t, plain))
    case Con{R.IMatch{}, t}:
      (Unit{}, list.tags(t, plain))

def insts(+node: R.Node) -> List<&2, R.Inst>:
  R.ISave{0} <> R.emit(node, 1, [R.ISave{1}, R.IMatch{}])

def plain(re: R.Regex) -> Bool:
  R.Regex{_, _, _, _, _, _, _, ok, _, _, _, _, _} = re
  ok

def build(+node: R.Node, +n: U32, h: {plain(R.build(node, n)) == True{} : Bool}) -> Search.TagsWith(2n, Search.program(R.build(node, n))):
  Search.from.tags(insts(node), 2n, 0, R.TTip{}, Unit{}, list.tags(insts(node), h))

def step(+pcs: List<&2, U32>, +p: U32, +q: U32, +c: Maybe<&2, Char>, +prog: R.Trie<R.Inst>, +fuel: Nat,
    tags: Search.TagsWith(2n, prog), eq: Search.SameContext(False{}, R.dk.prev(p), R.dk.prev(q))) ->
    {R.dfa.go(prog, fuel, R.dk.key(p, pcs), c) == R.dfa.go(prog, fuel, R.dk.key(q, pcs), c) : R.Dt}:
  +st : R.Cl = R.Cl{R.dk.ths(pcs), R.TTip{}, Nil{}}
  +out : R.Sc = R.Sc{Nil{}, None{}, False{}}
  Equal.cong(List<&2, R.Th>, R.Dt, xs => R.dt.of(R.scan(xs, prog, c, True{}, out)),
    R.close(fuel, prog, 0, R.dk.prev(p), c, st), R.close(fuel, prog, 0, R.dk.prev(q), c, st),
    Search.close.with(fuel, False{}, prog, 0, R.dk.prev(p), R.dk.prev(q), c, st, tags, eq))

def prior(word: Bool) -> Search.SameContext(False{}, R.dk.prev(1), R.dk.prev(Bool.pick(U32, word, 2, 1))):
  match word:
    case True{}:
      {==}
    case False{}:
      {==}

def trace(+s: String, +pcs: List<&2, U32>, +p: U32, +q: U32, +prog: R.Trie<R.Inst>, +fuel: Nat,
    +tags: Search.TagsWith(2n, prog), eq: Search.SameContext(False{}, R.dk.prev(p), R.dk.prev(q))) ->
    {Trace.trace(s, R.dk.key(p, pcs), prog, fuel, False{}) == Search.trace(s, R.dk.key(q, pcs), prog, fuel) : Bool}:
  match s:
    case SNil{}:
      Equal.cong(R.Dt, Bool, R.dt.hit, R.dfa.go(prog, fuel, R.dk.key(p, pcs), None{}), R.dfa.go(prog, fuel, R.dk.key(q, pcs), None{}),
        step(pcs, p, q, None{}, prog, fuel, tags, eq))
    case SCon{Chr{+x}, +t}:
      +a = R.dfa.go(prog, fuel, R.dk.key(p, pcs), Some{Chr{x}})
      +b = R.dfa.go(prog, fuel, R.dk.key(q, pcs), Some{Chr{x}})
      +k = R.dk.of(True{}, x)
      %Equal.sym(R.Dt, a, b, step(pcs, p, q, Some{Chr{x}}, prog, fuel, tags, eq)) :
        {R.dt.hit(_) || Trace.trace(t, Learn.target(_, False{}, x), prog, fuel, False{}) ==
          R.dt.hit(b) || Search.trace(t, R.dk.key(k, R.dt.pcs(b)), prog, fuel) : Bool}
      %trace(t, R.dt.pcs(b), 1, k, prog, fuel, tags, prior(R.is_word(x))) :
        {R.dt.hit(b) || Trace.trace(t, Learn.target(b, False{}, x), prog, fuel, False{}) == R.dt.hit(b) || _ : Bool}
      {==}

def PlainTags(re: R.Regex) -> Type:
  {plain(re) == True{} : Bool} -> Search.TagsWith(2n, Search.program(re))

def choose(ok: Bool, +s: String, +id: U32, +pcs: List<&2, U32>, +prog: R.Trie<R.Inst>, +fuel: Nat,
    certify: {ok == True{} : Bool} -> Search.TagsWith(2n, prog)) ->
    {Trace.trace(s, R.dk.key(id, pcs), prog, fuel, Bool.not(ok)) == Search.trace(s, R.dk.key(id, pcs), prog, fuel) : Bool}:
  match ok:
    case False{}:
      Trace.with.boundaries(s, R.dk.key(id, pcs), prog, fuel)
    case True{}:
      trace(s, pcs, id, id, prog, fuel, certify({==}), {==})

def Agreement(r: Maybe<&2, R.Regex>, +s: String, +id: U32, +pcs: List<&2, U32>) -> Data:
  match r:
    case None{}:
      Unit
    case Some{R.Regex{+prog, +fuel, _, _, _, _, _, ok, _, _, _, _, _}}:
      {Trace.trace(s, R.dk.key(id, pcs), prog, fuel, Bool.not(ok)) == Search.trace(s, R.dk.key(id, pcs), prog, fuel) : Bool}

def use(r: R.Regex, +s: String, +id: U32, +pcs: List<&2, U32>, certify: PlainTags(r)) -> Agreement(Some{r}, s, id, pcs):
  match r:
    case R.Regex{prog, fuel, _, _, _, _, _, ok, _, _, _, _, _}:
      choose(ok, s, id, pcs, prog, fuel, certify)

def compile.fin(ps: R.Ps, +s: String, +id: U32, +pcs: List<&2, U32>) -> Agreement(R.compile.fin(ps), s, id, pcs):
  match ps:
    case R.PsFail{}:
      Unit{}
    case R.Ps{+n, _, stack, alts, cur}:
      match stack:
        case Nil{}:
          +ast = R.alt.go(alts, R.seq(cur))
          use(R.build(ast, n), s, id, pcs, proof => build(ast, n, proof))
        case Con{_, _}:
          Unit{}

def compile.parse(ts: Maybe<&2, List<&2, R.Tok>>, +s: String, +id: U32, +pcs: List<&2, U32>) ->
    Agreement(R.compile.parse(ts), s, id, pcs):
  match ts:
    case None{}:
      Unit{}
    case Some{toks}:
      compile.fin(R.parse(toks, R.Ps{1, False{}, Nil{}, Nil{}, Nil{}}), s, id, pcs)

# The word-boundary flag chosen by the compiler never changes the trace answer.
def compile(pat: String, +s: String, +id: U32, +pcs: List<&2, U32>) -> Agreement(R.compile(pat), s, id, pcs):
  compile.parse(R.lex.tokens(pat), s, id, pcs)

def rest(s: String) -> U32:
  U32.sub(U32.from_nat(String.length(s)), 0)

def steps(s: String) -> Nat:
  Nat.add(Nat.mul(3n, U32.to_nat(rest(s))), 8n)

def Initial(r: Maybe<&2, R.Regex>, +s: String, +limit: Nat) -> Data:
  match r:
    case None{}:
      Unit
    case Some{R.Regex{+prog, +fuel, _, _, +lead, _, +asc, ok, _, _, _, _, _}}:
      +wb = Bool.not(ok)
      +len = rest(s)
      +env : Loop.Env = Loop.Env{Cursor.At{s, 0}, prog, fuel, wb, lead, asc, R.dk.depth(len), R.dk.cap(len), limit}
      Loop.Verdict(Start.cached(steps(s), s, 0, 0, len, prog, fuel, wb, lead, asc), env, Search.trace(s, R.dk.key(0, Nil{}), prog, fuel))

def expected.word(r: Maybe<&2, R.Regex>) -> Bool:
  match r:
    case None{}:
      False{}
    case Some{re}:
      Bool.not(plain(re))

def initial.use(r: Maybe<&2, R.Regex>, +s: String, +limit: Nat, lim: {limit == L.pow2(32n) : Nat},
    fit: N.lt(String.length(s), limit), +mode: Bool, eq: {expected.word(r) == mode : Bool}, safety: Lead.Compiled(r, s, 0, mode),
    same: Agreement(r, s, 0, Nil{})) -> Initial(r, s, limit):
  match r:
    case None{}:
      Unit{}
    case Some{R.Regex{+prog, +fuel, _, _, +lead, _, +asc, +ok, _, _, _, _, _}}:
      +wb = Bool.not(ok)
      +len = rest(s)
      +env : Loop.Env = Loop.Env{Cursor.At{s, 0}, prog, fuel, wb, lead, asc, R.dk.depth(len), R.dk.cap(len), limit}
      +d = Start.cached(steps(s), s, 0, 0, len, prog, fuel, wb, lead, asc)
      %same : Loop.Verdict(d, env, _)
      Start.initial(steps(s), s, 0, 0, len, Cursor.At{s, 0}, prog, fuel, wb, lead, asc, limit, lim, {==},
        (%Equal.sym(Nat, Nat.add(String.length(s), 0n), String.length(s), N.add_zero(String.length(s))) : N.lt(_, limit); fit), {==},
        (%Equal.sym(Bool, wb, mode, eq) : Skip.SafeLead(lead, asc, s, 0, prog, fuel, _); safety))

# The DFA round used by exec.at at offset zero agrees with the canonical trace,
# including the result used if the cache hands the search back to Pike.
def initial(+pat: String, +s: String, +limit: Nat, lim: {limit == L.pow2(32n) : Nat}, fit: N.lt(String.length(s), limit)) ->
    Initial(R.compile(pat), s, limit):
  +r = R.compile(pat)
  +mode = expected.word(r)
  initial.use(r, s, limit, lim, fit, mode, {==}, Lead.compile(pat, s, 0, mode), compile(pat, s, 0, Nil{}))

def InitialPike(r: Maybe<&2, R.Regex>, +s: String, +init: List<&2, Maybe<&2, U32>>, +limit: Nat) -> Data:
  match r:
    case None{}:
      Unit
    case Some{R.Regex{+prog, +fuel, _, _, +lead, _, +asc, ok, _, _, _, _, _}}:
      +wb = Bool.not(ok)
      +len = rest(s)
      +env : Loop.Env = Loop.Env{Cursor.At{s, 0}, prog, fuel, wb, lead, asc, R.dk.depth(len), R.dk.cap(len), limit}
      +pike = R.exec.pike(s, 0, U32.from_nat(String.length(s)), prog, fuel, init, None{}, None{}, None{}, True{})
      Loop.Verdict(Start.cached(steps(s), s, 0, 0, len, prog, fuel, wb, lead, asc), env, Search.accepted(pike))

def pike.use(r: Maybe<&2, R.Regex>, +s: String, +init: List<&2, Maybe<&2, U32>>, +limit: Nat,
    fit: N.lt(String.length(s), L.pow2(32n)), answer: Initial(r, s, limit)) -> InitialPike(r, s, init, limit):
  match r:
    case None{}:
      Unit{}
    case Some{R.Regex{+prog, +fuel, _, _, +lead, _, +asc, ok, _, _, _, _, _}}:
      +wb = Bool.not(ok)
      +len = rest(s)
      +env : Loop.Env = Loop.Env{Cursor.At{s, 0}, prog, fuel, wb, lead, asc, R.dk.depth(len), R.dk.cap(len), limit}
      %Search.trace.pike(s, prog, fuel, init, fit) : Loop.Verdict(Start.cached(steps(s), s, 0, 0, len, prog, fuel, wb, lead, asc), env, _)
      answer

def pike(+pat: String, +s: String, +init: List<&2, Maybe<&2, U32>>, +limit: Nat, +lim: {limit == L.pow2(32n) : Nat},
    +fit: N.lt(String.length(s), limit)) -> InitialPike(R.compile(pat), s, init, limit):
  pike.use(R.compile(pat), s, init, limit, (%lim : N.lt(String.length(s), _); fit), initial(pat, s, limit, lim, fit))
