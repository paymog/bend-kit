import Base
import ./regex.bend as R
import ./backtrack-model.bend as Model
import ./pike-backtrack-closure-proof.bend as B
import ./pike-priority-scan-proof.bend as O
import ./pike-scan-mask-proof.bend as Scan
import ./pike-liveness-chain-proof.bend as Chain
import ./pike-liveness-proof.bend as Live
import ./pike-replay-proof.bend as Replay
import ./pike-closure-project-proof.bend as Project
import ./pike-closure-mask-run-proof.bend as Run
import ./closure-coverage-proof.bend as C
import ./closure-budget-proof.bend as Budget
import ./closure-union-proof.bend as U
import ./closure-drain-proof.bend as Drain
import ./closure-range-proof.bend as Range
import ./scan-successor-proof.bend as Bounds
import ./emit-target-proof.bend as Target
import ./emit-width-proof.bend as W

# Character consumption is the only step that moves to the next suffix mask.
def after(s: String, +xs: List<&2, R.Inst>, +code: C.Bounded<xs>) -> R.Trie<Unit>:
  match s:
    case SNil{}:
      R.TTip{}
    case SCon{+h, t}:
      Replay.head(Chain.masks(t, xs, Some{h}, code))

def location(+s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>) -> Live.Where:
  Live.Where{C.Context{xs, prev, String.get(s, 0n)}, after(s, xs, code)}

def env(+s: String, +xs: List<&2, R.Inst>, pos: U32, prev: Maybe<&2, Char>) -> B.Env:
  B.At{s, Project.fuel(xs), Run.prog(xs), pos, prev}

def frontier(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, seeds: List<&2, R.Th>) -> List<&2, R.Th>:
  Replay.frontier(xs, pos, prev, String.get(s, 0n), seeds)

def success(a: Model.Answer()) -> Bool:
  Maybe.is_some(&2, List<&2, Maybe<&2, U32>>, a)

def priority(a: Model.Answer(), +b: Model.Answer()) ->
    {success(O.prefer(a, b)) == Bool.or(success(a), success(b)) : Bool}:
  match a:
    case None{}:
      {==}
    case Some{_}:
      {==}

def bool.or(+a: Model.Answer(), +b: Model.Answer(), +on: Bool, +off: Bool, ea: {success(a) == on : Bool}, eb: {success(b) == off : Bool}) ->
    {success(O.prefer(a, b)) == Bool.or(on, off) : Bool}:
  %ea : {success(O.prefer(a, b)) == Bool.or(_, off) : Bool}
  %eb : {success(O.prefer(a, b)) == Bool.or(success(a), _) : Bool}
  priority(a, b)

def asserted(hit: Bool, +t: Model.Answer(), +bit: Bool, eq: {success(t) == bit : Bool}) ->
    {success(Bool.pick(Model.Answer(), hit, t, None{})) == Bool.and(hit, bit) : Bool}:
  match hit:
    case False{}:
      {==}
    case True{}:
      eq

def terminal(op: Maybe<&2, R.Inst>, +s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    +code: C.Bounded<xs>, edges: Target.Lookup(op, U32.to_nat(p), W.length(xs)),
    step: @+valid:Target.At(W.length(xs), (p + 1 : U32)) -> {success(B.next(env(s, xs, pos, prev), R.Th{(p + 1 : U32), caps})) ==
      Budget.marked(after(s, xs, code), (p + 1 : U32)) : Bool}) ->
    {success(O.terminal(B.Env, B.next, env(s, xs, pos, prev), op, p, caps, String.get(s, 0n))) ==
      Scan.matters(op, String.get(s, 0n), p, after(s, xs, code)) : Bool}:
  match op s:
    case Some{R.IMatch{}} _:
      {==}
    case Some{R.ISet{_, _}} SNil{}:
      {==}
    case Some{R.ISet{+neg, +items}} SCon{Chr{+x}, +t}:
      +text : String = SCon{Chr{x}, t}
      asserted(Bool.xor(neg, R.items.has(items, x)), B.next(env(text, xs, pos, prev), R.Th{(p + 1 : U32), caps}),
        Budget.marked(after(text, xs, code), (p + 1 : U32)), step(Range.inc.bounded(p, W.length(xs), C.bounded.room(xs, code), edges)))
    case None{} _:
      {==}
    case Some{R.IJmp{_}} _:
      {==}
    case Some{R.ISplit{_, _}} _:
      {==}
    case Some{R.ISave{_}} _:
      {==}
    case Some{R.IAssert{_}} _:
      {==}

def evaluated(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, seeds: List<&2, R.Th>) -> Model.Answer():
  Model.run(s, Project.fuel(xs), Project.fuel(xs), Run.prog(xs), pos, prev, seeds, R.TTip{})

def terminal.list(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, ts: List<&2, R.Th>) -> Model.Answer():
  O.interpret(B.Env, B.next, env(s, xs, pos, prev), ts, Run.prog(xs), String.get(s, 0n), None{})

def found(+s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +ts: List<&2, R.Th>, +code: C.Bounded<xs>) -> Bool:
  Live.any(R.vm.pcs(ts), location(s, xs, prev, code))

def Claim(k: Nat, +s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +ts: List<&2, R.Th>, +code: C.Bounded<xs>) -> Data:
  match k:
    case 0n:
      {success(terminal.list(s, xs, pos, prev, ts)) == found(s, xs, prev, ts, code) : Bool}
    case 1n+_:
      {success(evaluated(s, xs, pos, prev, ts)) == found(s, xs, prev, frontier(s, xs, pos, prev, ts), code) : Bool}

def lift(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +ts: List<&2, R.Th>, +code: C.Bounded<xs>,
    exact: Claim(0n, s, xs, pos, prev, frontier(s, xs, pos, prev, ts), code)) -> Claim(1n, s, xs, pos, prev, ts, code):
  %B.agrees(s, Project.fuel(xs), Run.prog(xs), pos, prev, ts) :
    {success(_) == found(s, xs, prev, frontier(s, xs, pos, prev, ts), code) : Bool}
  exact

def here(s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>) ->
    {Replay.head(Chain.masks(s, xs, prev, code)) == Live.mask(Live.Stage{xs, prev, String.get(s, 0n), after(s, xs, code), code}) : R.Trie<Unit>}:
  match s:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

def singleton(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    +code: C.Bounded<xs>, inrange: Target.At(W.length(xs), p), exact: Claim(1n, s, xs, pos, prev, [R.Th{p, caps}], code)) ->
    {success(Model.anchored(s, Project.fuel(xs), Run.prog(xs), pos, prev, R.Th{p, caps})) == Budget.marked(Replay.head(Chain.masks(s, xs, prev, code)), p) : Bool}:
  +location = location(s, xs, prev, code)
  +stage : Live.Stage = Live.Stage{xs, prev, String.get(s, 0n), after(s, xs, code), code}
  +cut = frontier(s, xs, pos, prev, [R.Th{p, caps}])
  +mask = Replay.head(Chain.masks(s, xs, prev, code))
  +hit = Live.accepts(location, p)
  Equal.trans(Bool, success(evaluated(s, xs, pos, prev, [R.Th{p, caps}])), found(s, xs, prev, cut, code), Budget.marked(mask, p), exact,
    Equal.trans(Bool, found(s, xs, prev, cut, code), hit, Budget.marked(mask, p),
      Equal.cong(List<&2, U32>, Bool, ps => Live.any(ps, location), R.vm.pcs(cut), Live.terminals(location, p),
        Equal.sym(List<&2, U32>, Live.terminals(location, p), R.vm.pcs(cut), U.runtime(xs, pos, prev, String.get(s, 0n), [R.Th{p, caps}]))),
      Equal.trans(Bool, hit, Budget.marked(Live.mask(stage), p), Budget.marked(mask, p),
        Equal.sym(Bool, Budget.marked(Live.mask(stage), p), hit, Live.exact(stage, p, inrange)),
        Equal.cong(R.Trie<Unit>, Bool, m => Budget.marked(m, p), Live.mask(stage), mask, Equal.sym(R.Trie<Unit>, mask, Live.mask(stage), here(s, xs, prev, code))))))

def cert(s: String, k: Nat, +ts: List<&2, R.Th>, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>,
    valid: Drain.Live(ts, W.length(xs))) -> Claim(k, s, xs, pos, prev, ts, code):
  match s k ts:
    case +s 1n +ts:
      lift(s, xs, pos, prev, ts, code, cert(s, 0n, frontier(s, xs, pos, prev, ts), xs, pos, prev, code,
        Bounds.closure.bounded(Project.fuel(xs), xs, pos, prev, String.get(s, 0n), Project.start(ts), code, valid, Unit{})))
    case +s 2n+more +ts:
      cert(s, 1n+more, ts, xs, pos, prev, code, valid)
    case _ 0n Nil{}:
      {==}
    case SNil{} 0n Con{R.Th{+p, +caps}, +rest}:
      (+bound, tail) = valid
      +op = R.trie.at(R.Inst, Run.prog(xs), p)
      +e = env(SNil{}, xs, pos, prev)
      bool.or(O.terminal(B.Env, B.next, e, op, p, caps, None{}), terminal.list(SNil{}, xs, pos, prev, rest),
        Live.qualifying(location(SNil{}, xs, prev, code), p), found(SNil{}, xs, prev, rest, code),
        terminal(op, SNil{}, xs, pos, prev, p, caps, code, C.bounded.lookup(xs, p, code, bound), _ => {==}),
        cert(SNil{}, 0n, rest, xs, pos, prev, code, tail))
    case SCon{+h, +t} 0n Con{R.Th{+p, +caps}, +rest}:
      (+bound, tail) = valid
      +s : String = SCon{h, t}
      +op = R.trie.at(R.Inst, Run.prog(xs), p)
      +e = env(s, xs, pos, prev)
      +q = (p + 1 : U32)
      +at = (pos + 1 : U32)
      bool.or(O.terminal(B.Env, B.next, e, op, p, caps, Some{h}), terminal.list(s, xs, pos, prev, rest),
        Live.qualifying(location(s, xs, prev, code), p), found(s, xs, prev, rest, code),
        terminal(op, s, xs, pos, prev, p, caps, code, C.bounded.lookup(xs, p, code, bound),
          +inrange => singleton(t, xs, at, Some{h}, q, caps, code, inrange, cert(t, 1n, [R.Th{q, caps}], xs, at, Some{h}, code, (inrange, Unit{})))),
        cert(s, 0n, rest, xs, pos, prev, code, tail))
