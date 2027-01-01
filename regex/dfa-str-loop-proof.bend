import Base
import ./regex.bend as R
import ./dfa-advance-proof.bend as Advance
import ./capture-str-monitor-proof.bend as Caps
import ./capture-dfa-monitor-proof.bend as Monitor
import ./dfa-byte-skip-proof.bend as B
import ./dfa-cache-proof.bend as CacheProof
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-column-proof.bend as Col
import ./dfa-cursor-proof.bend as Cursor
import ./dfa-idle-proof.bend as Idle
import ./dfa-learn-proof.bend as Learn
import ./dfa-learn-refine-proof.bend as LearnRefine
import ./dfa-learn-round-proof.bend as LearnRound
import ./dfa-read-refine-proof.bend as ReadRefine
import ./dfa-read-round-proof.bend as ReadRound
import ./dfa-restart-proof.bend as Restart
import ./dfa-skip-cursor-proof.bend as Shift
import ./dfa-skip-proof.bend as Skip
import ./dfa-skip-round-proof.bend as SkipRound
import ./dfa-loop-state-proof.bend as State
import ./dfa-table-certificate.bend as Cert
import ./dfa-table-proof.bend as Table
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Env is Data:
  Env{whole: Cursor.Cursor, prog: R.Trie<R.Inst>, fuel: Nat, wb: Bool, lead: Maybe<&2, List<&2, R.Inst>>, asc: Maybe<&2, R.Asc>, depth: Nat, cap: U32, limit: Nat}

def source(e: Env) -> Cursor.Cursor:
  Env{whole, _, _, _, _, _, _, _, _} = e
  whole

def engine(e: Env) -> B.Engine:
  Env{_, prog, fuel, wb, lead, asc, _, _, _} = e
  B.Engine{prog, fuel, wb, R.asc.or(asc), R.lead.sets(lead)}

type Cache is Data:
  Cache{log: Cert.History, states: T.Tree<R.Sk>, table: T.Tree<U32>, keys: R.Trie<List<&2, R.Ix>>, size: U32}

type Round is Data:
  Read{}
  SkipIdle{}
  LearnChar{}

def input(mode: Round, +s: String, +q: U32) -> String:
  match mode:
    case Read{}:
      s
    case SkipIdle{}:
      s
    case LearnChar{}:
      SCon{Chr{q}, s}

def mode.of(mode: Round) -> R.Ds:
  match mode:
    case Read{}:
      R.DsRead{}
    case SkipIdle{}:
      R.DsSkip{}
    case LearnChar{}:
      R.DsLearn{}

def address(mode: Round, +s: String, +id: U32) -> U32:
  match mode:
    case Read{}:
      Col.offset(id, R.str.head(s))
    case SkipIdle{}:
      Col.offset(id, R.str.head(s))
    case LearnChar{}:
      0

def run(+f: Nat, +mode: Round, +s: String, +i: U32, +id: U32, +q: U32, +p: U32, c: Cache, e: Env) -> R.Dr:
  Cache{log, a, tab, keys, n} = c
  Env{whole, prog, fuel, wb, +lead, +asc, d, cap, limit} = e
  R.dfas(f, mode.of(mode), R.Dz0{}, s, Array.get(U32, T.reify(U32, tab), address(mode, s, id)), T.reify(R.Sk, a), keys, n, i, id, q, p,
    prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap)

def IdleWhen(mode: Round, +id: U32) -> Data:
  match mode:
    case Read{}:
      Unit
    case SkipIdle{}:
      N.lt(U32.to_nat(id), 3n)
    case LearnChar{}:
      Unit

def Fixed(e: Env) -> Data:
  Env{whole, prog, fuel, wb, lead, asc, +d, +cap, +limit} = e
  +Sigma<{limit == L.pow2(32n) : Nat}, _ =>
  +Sigma<N.lt(d, 32n), _ => +Sigma<N.lt(Nat.add(d, 7n), 32n), _ =>
  +Sigma<N.le(U32.to_nat(cap), L.pow2(d)), _ => N.lt(Nat.add(U32.to_nat(cap), 2n), limit)>>>>

def Counted(+text: String, +i: U32, whole: Cursor.Cursor) -> Data:
  {Nat.add(String.length(text), U32.to_nat(i)) == String.length(Cursor.suffix(whole)) : Nat}

def AtMost(p: U32, whole: Cursor.Cursor) -> Data:
  N.le(U32.to_nat(p), String.length(Cursor.suffix(whole)))

def counted.bound(+text: String, +i: U32, +whole: Cursor.Cursor, count: Counted(text, i, whole)) -> AtMost(i, whole):
  +n = U32.to_nat(i)
  +len = String.length(text)
  %count : N.le(n, _)
  N.le_add_left(n, len)

def choose.bound(moved: Bool, +i: U32, +p: U32, +whole: Cursor.Cursor, now: AtMost(i, whole), old: AtMost(p, whole)) ->
    AtMost(Bool.pick(U32, moved, i, p), whole):
  match moved:
    case True{}:
      now
    case False{}:
      old

def SavedProof(+p: U32, e: Env, +want: Bool) -> Data:
  Env{+whole, prog, fuel, wb, _, _, _, _, _} = e
  +Sigma<{Cursor.resume(Cursor.at(U32.to_nat(p), whole, wb), prog, fuel, wb) == want : Bool}, _ => AtMost(p, whole)>

def GoodAt(+mode: Round, +text: String, +i: U32, +id: U32, +p: U32, c: Cache, +e: Env, +want: Bool) -> Data:
  Cache{log, +a, tab, keys, +n} = c
  Env{+whole, +prog, +fuel, +wb, lead, asc, d, cap, limit} = e
  +kind = R.dk.kind(T.read(R.Sk, a, id))
  +Sigma<State.Ready(log, a, tab, d, n, cap, keys, prog, fuel, wb), _ =>
  +Sigma<N.lt(U32.to_nat(id), U32.to_nat(n)), _ => +Sigma<IdleWhen(mode, id), _ =>
  +Sigma<N.lt(Nat.add(String.length(text), U32.to_nat(i)), limit), _ =>
  +Sigma<{Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{text, kind} : Cursor.Cursor}, _ =>
  +Sigma<Skip.SafeLead(lead, asc, text, kind, prog, fuel, wb), _ =>
  +Sigma<SavedProof(p, e, want), _ =>
  +Sigma<{Trace.trace(text, T.read(R.Sk, a, id), prog, fuel, wb) == want : Bool}, _ =>
    Counted(text, i, whole)>>>>>>>>

def Good(+mode: Round, +s: String, +i: U32, +id: U32, +q: U32, +p: U32, c: Cache, e: Env, +want: Bool) -> Data:
  GoodAt(mode, input(mode, s, q), i, id, p, c, e, want)

def Watching(+e: Env) -> Data:
  Monitor.Watch<engine(e)>

def Check(+e: Env, +w: Watching(e), +c: Cache, +s: String, +i: U32, +id: U32, +p: U32) -> Data:
  Cache{_, a, _, _, _} = c
  Caps.DataAt(source(e), engine(e), w, s, i, T.read(R.Sk, a, id), p)

def Saved(+p: U32, e: Env) -> Bool:
  Env{whole, prog, fuel, +wb, lead, asc, d, cap, limit} = e
  Cursor.resume(Cursor.at(U32.to_nat(p), whole, wb), prog, fuel, wb)

# A hit certifies both acceptance and the fallback answer at its restart index.
def Verdict(r: R.Dr, +e: Env, +want: Bool) -> Data:
  match r:
    case R.DNo{}:
      {False{} == want : Bool}
    case R.DHit{p}:
      +Sigma<{True{} == want : Bool}, _ => SavedProof(p, e, want)>
    case R.DFull{p}:
      SavedProof(p, e, want)

def Checked(+r: R.Dr, +e: Env, +want: Bool, +w: Watching(e)) -> Data:
  +Sigma<Verdict(r, e, want), _ => Caps.Verdict(source(e), engine(e), w, r)>

def Goal(+f: Nat, +e: Env, +w: Watching(e)) -> Type:
  @+mode:Round -> @+s:String -> @+i:U32 -> @+id:U32 -> @+q:U32 -> @+p:U32 -> @+c:Cache -> @+want:Bool ->
    Good(mode, s, i, id, q, p, c, e, want) -> Check(e, w, c, input(mode, s, q), i, id, p) ->
      Checked(run(f, mode, s, i, id, q, p, c, e), e, want, w)

def hit(f: Nat, +p: U32, +e: Env, +want: Bool, +w: Watching(e), yes: {True{} == want : Bool}, saved: SavedProof(p, e, want),
    keep: Caps.Saved(source(e), engine(e), w, p)) -> Checked(ReadRound.hit.result(f, p), e, want, w):
  match f:
    case 0n:
      (saved, Caps.on.full(source(e), engine(e), w, p, keep))
    case 1n+_:
      ((yes, saved), Caps.on.hit(source(e), engine(e), w, p, keep))

def end(flag: Bool, +p: U32, +e: Env, +want: Bool, exact: {flag == want : Bool}, saved: SavedProof(p, e, want)) ->
    Verdict(R.dr.end(flag, p), e, want):
  match flag:
    case False{}:
      exact
    case True{}:
      (exact, saved)

def cache.rows(+log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +keys: R.Trie<List<&2, R.Ix>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    state: State.Ready(log, a, tab, d, n, cap, keys, prog, fuel, wb)) -> Idle.Rows(a):
  (_, (_, (_, (_, (_, (rows, _)))))) = state
  rows

def cache.lower(+log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +keys: R.Trie<List<&2, R.Ix>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    state: State.Ready(log, a, tab, d, n, cap, keys, prog, fuel, wb)) -> N.le(3n, U32.to_nat(n)):
  (_, (_, (_, (lower, _)))) = state
  lower

def limit.le(+limit: Nat, eq: {limit == L.pow2(32n) : Nat}) -> N.le(limit, L.pow2(32n)):
  %eq : N.le(limit, _)
  N.le_refl(limit)

def skip.use(+f: Nat, +pass: R.Pass, +s: String, +i: U32, +id: U32, +p: U32, +log: Cert.History,
    +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    +whole: Cursor.Cursor, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +d: Nat, +cap: U32, +limit: Nat, +want: Bool, +w: Watching(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}), below: Goal(f, Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, w),
    state: State.Ready(log, a, tab, d, n, cap, keys, prog, fuel, wb), lower: N.le(3n, U32.to_nat(n)),
    evidence: SkipRound.Next(pass, s, i, id, p, a, whole, prog, fuel, wb, lead, asc, limit),
    residual: {Trace.trace(s, R.dk.key(id, Nil{}), prog, fuel, wb) == want : Bool},
    +count: Counted(R.str.drop(U32.to_nat(R.Pass.n(pass)), s), (i + R.Pass.n(pass) : U32), whole), oldbound: AtMost(p, whole),
    +q: U32, le: N.le(limit, L.pow2(32n)), before: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit),
    idle: {T.read(R.Sk, a, id) == R.dk.key(id, Nil{}) : R.Sk}, scan: Skip.Scan(pass, s, 0, q, id, prog, fuel, wb),
    check: Check(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, w, Cache{log, a, tab, keys, n}, s, i, id, p)) ->
    Checked(SkipRound.follow(f, pass, s, i, id, p, T.reify(U32, tab), T.reify(R.Sk, a), keys, n, prog, fuel, wb,
      lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap), Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, want, w):
  (+small, (+key, (+at, (fit, (safe, (saved, same)))))) = evidence
  +nn = R.Pass.n(pass)
  +s2 = R.str.drop(U32.to_nat(nn), s)
  +i2 = (i + nn : U32)
  +j = SkipRound.row(pass, id, wb)
  +p2 = SkipRound.restart(pass, i, p)
  +out = Cursor.resume(Shift.Dest(pass, s, id, wb), prog, fuel, wb)
  +old = Trace.trace(s, R.dk.key(id, Nil{}), prog, fuel, wb)
  +answer = Equal.trans(Bool, out, old, want, Equal.sym(Bool, old, out, same), residual)
  +e : Env = Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}
  c : Cache = Cache{log, a, tab, keys, n}
  watched = Caps.skip.rows(whole, engine(e), w, pass, s, i, p, q, id, T.read(R.Sk, a, id), T.read(R.Sk, a, j),
    limit, le, before, idle, key, at, scan, check)
  +rev = Equal.sym(R.Sk, T.read(R.Sk, a, j), R.dk.key(j, Nil{}), key)
  kept = Equal.trans(Bool, Saved(p2, e), out, want, saved, answer)
  bound = choose.bound(U32.is_ne(nn, 0), i2, p, whole, counted.bound(s2, i2, whole, count), oldbound)
  below(Read{}, s2, i2, j, R.Pass.prev(pass), p2, c, want,
    (state, (N.lt_of_lt_of_le(U32.to_nat(j), 3n, U32.to_nat(n), small, lower), (Unit{}, (fit,
      ((%rev : {Cursor.at(U32.to_nat(i2), whole, wb) == Cursor.At{s2, R.dk.kind(_)} : Cursor.Cursor}; at),
        ((%rev : Skip.SafeLead(lead, asc, s2, R.dk.kind(_), prog, fuel, wb); safe),
          ((kept, bound), ((%rev : {Trace.trace(s2, _, prog, fuel, wb) == want : Bool}; answer), count)))))))), watched)

def skip.next(+f: Nat, +s: String, +i: U32, +id: U32, +q: U32, +p: U32, +c: Cache, +e: Env, +want: Bool, +w: Watching(e), below: Goal(f, e, w),
    fixed: Fixed(e), good: Good(SkipIdle{}, s, i, id, q, p, c, e, want),
    check: Check(e, w, c, s, i, id, p)) -> Checked(run(1n+f, SkipIdle{}, s, i, id, q, p, c, e), e, want, w):
  Cache{+log, +a, +tab, +keys, +n} = c
  Env{+whole, +prog, +fuel, +wb, +lead, +asc, +d, +cap, +limit} = e
  (lim, _) = fixed
  (+state, (_, (+small, (+fit, (cur, (safe, ((saved, oldbound), (+residual, count)))))))) = good
  lower = cache.lower(log, a, tab, d, n, cap, keys, prog, fuel, wb, state)
  +rows = cache.rows(log, a, tab, d, n, cap, keys, prog, fuel, wb, state)
  +idle = R.dk.key(id, Nil{})
  +eq = Idle.read(id, a, rows, small)
  +pass = R.skip.lead(lead, asc, s, Chr{q})
  now : {Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{s, id} : Cursor.Cursor} = (
    %eq : {Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{s, R.dk.kind(_)} : Cursor.Cursor}
    cur)
  +safe0 : Skip.SafeLead(lead, asc, s, id, prog, fuel, wb) = (
    %eq : Skip.SafeLead(lead, asc, s, R.dk.kind(_), prog, fuel, wb)
    safe)
  +trace : {Trace.trace(s, idle, prog, fuel, wb) == want : Bool} = (
    %eq : {Trace.trace(s, _, prog, fuel, wb) == want : Bool}
    residual)
  old = Equal.trans(Bool, Saved(p, e), want, Trace.trace(s, idle, prog, fuel, wb), saved,
    Equal.sym(Bool, Trace.trace(s, idle, prog, fuel, wb), want, trace))
  +limle = limit.le(limit, lim)
  +scan = Skip.scan.lead(lead, asc, s, q, id, prog, fuel, wb, safe0)
  evidence = SkipRound.refine(pass, s, i, id, q, p, a, whole, prog, fuel, wb, lead, asc, limit, limle, fit, rows, small, now, old, safe0, scan)
  +s2 = R.str.drop(U32.to_nat(R.Pass.n(pass)), s)
  +i2 = (i + R.Pass.n(pass) : U32)
  +shifted = Nat.add(String.length(s2), U32.to_nat(i2))
  +before = Nat.add(String.length(s), U32.to_nat(i))
  nextCount = Equal.trans(Nat, shifted, before, String.length(Cursor.suffix(whole)),
    Shift.residual.length(pass, s, q, id, prog, fuel, wb, i, limit, limle, fit, scan), count)
  +idx = Col.offset(id, R.str.head(s))
  -next = SkipRound.follow(f, pass, s, i, id, p, T.reify(U32, tab), T.reify(R.Sk, a), keys, n, prog, fuel, wb,
    lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap)
  %T.tree_get(U32, tab, idx) :
    Checked(R.dfas(1n+f, R.DsSkip{}, R.Dz0{}, s, _, T.reify(R.Sk, a), keys, n, i, id, q, p, prog, fuel, wb,
      lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap), e, want, w)
  -got = R.dfas(1n+f, R.DsSkip{}, R.Dz0{}, s, (T.reify(U32, tab), T.read(U32, tab, idx)), T.reify(R.Sk, a), keys, n, i, id, q, p,
    prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap)
  %Equal.sym(R.Dr, got, next, SkipRound.unfold(f, s, i, id, q, p, T.reify(U32, tab), T.read(U32, tab, idx), T.reify(R.Sk, a), keys, n, prog, fuel, wb,
    lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap)) : Checked(_, e, want, w)
  skip.use(f, pass, s, i, id, p, log, a, tab, keys, n, whole, prog, fuel, wb, lead, asc, d, cap, limit, want, w, below,
    state, lower, evidence, trace, nextCount, oldbound, q, limle, fit, eq, scan, check)

def pick.round(flag: Bool) -> Round:
  match flag:
    case False{}:
      Read{}
    case True{}:
      SkipIdle{}

def and.left(a: Bool, +b: Bool, eq: {(a && b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      eq
    case True{}:
      {==}

def idle.when(flag: Bool, +dst: U32, +gate: Bool, +extra: Bool,
    eq: {((U32.is_le(dst, 2) && gate) && extra) == flag : Bool}) -> IdleWhen(pick.round(flag), dst):
  match flag:
    case False{}:
      Unit{}
    case True{}:
      Restart.small(dst, and.left(U32.is_le(dst, 2), gate, and.left(U32.is_le(dst, 2) && gate, extra, eq)))

def raw.pick(+flag: Bool, +f: Nat, +s: String, +i: U32, +dst: U32, +x: U32, +p: U32, c: Cache, e: Env) -> R.Dr:
  Cache{log, a, tab, keys, n} = c
  Env{whole, prog, fuel, wb, +lead, +asc, d, cap, limit} = e
  R.dfas(f, Bool.pick(R.Ds, flag, R.DsSkip{}, R.DsRead{}), R.Dz0{}, s,
    Array.get(U32, T.reify(U32, tab), Col.offset(dst, R.str.head(s))), T.reify(R.Sk, a),
    keys, n, i, dst, x, p, prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap)

def picked.run(flag: Bool, +f: Nat, +s: String, +i: U32, +dst: U32, +x: U32, +p: U32, c: Cache, e: Env) ->
    {run(f, pick.round(flag), s, i, dst, x, p, c, e) == raw.pick(flag, f, s, i, dst, x, p, c, e) : R.Dr}:
  match flag c e:
    case False{} Cache{_, _, _, _, _} Env{_, _, _, _, _, _, _, _, _}:
      {==}
    case True{} Cache{_, _, _, _, _} Env{_, _, _, _, _, _, _, _, _}:
      {==}

def picked.input(flag: Bool, +s: String, +x: U32) -> {input(pick.round(flag), s, x) == s : String}:
  match flag:
    case False{}:
      {==}
    case True{}:
      {==}

def taken(+flag: Bool, +f: Nat, +s: String, +i: U32, +dst: U32, +x: U32, +p: U32, +c: Cache, +e: Env,
    +want: Bool, +w: Watching(e), below: Goal(f, e, w), proof: GoodAt(pick.round(flag), s, i, dst, p, c, e, want),
    check: Check(e, w, c, s, i, dst, p)) ->
    Checked(raw.pick(flag, f, s, i, dst, x, p, c, e), e, want, w):
  %picked.run(flag, f, s, i, dst, x, p, c, e) : Checked(_, e, want, w)
  below(pick.round(flag), s, i, dst, x, p, c, want,
    (%Equal.sym(String, input(pick.round(flag), s, x), s, picked.input(flag, s, x)) :
      GoodAt(pick.round(flag), _, i, dst, p, c, e, want); proof),
    (%Equal.sym(String, input(pick.round(flag), s, x), s, picked.input(flag, s, x)) : Check(e, w, c, _, i, dst, p); check))

def counted.char(+s: String, +x: U32, +i: U32, +whole: Cursor.Cursor, +limit: Nat, le: N.le(limit, L.pow2(32n)),
    fit: N.lt(1n+Nat.add(String.length(s), U32.to_nat(i)), limit), count: Counted(SCon{Chr{x}, s}, i, whole)) ->
    Counted(s, (i + 1 : U32), whole):
  +j = U32.to_nat(i)
  Equal.trans(Nat, Nat.add(String.length(s), U32.to_nat((i + 1 : U32))), 1n+Nat.add(String.length(s), j),
    String.length(Cursor.suffix(whole)),
    Cursor.advance.length(s, i, N.lt_of_lt_of_le(1n+j, limit, L.pow2(32n), Cursor.advance.fit(i, s, limit, fit), le)), count)

def advance.location(+s: String, +x: U32, +i: U32, +p: U32, +dst: U32, +a: T.Tree<R.Sk>, +whole: Cursor.Cursor,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +limit: Nat,
    next: Advance.Next(s, x, i, p, dst, a, whole, prog, fuel, wb, lead, asc, limit)) ->
    {Cursor.at(U32.to_nat((i + 1 : U32)), whole, wb) == Cursor.At{s, R.dk.kind(T.read(R.Sk, a, dst))} : Cursor.Cursor}:
  (_, (loc, _)) = next
  loc

def advance.use(+f: Nat, +flag: Bool, +s: String, +x: U32, +i: U32, +p: U32, +dst: U32,
    +log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    +whole: Cursor.Cursor, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +d: Nat, +cap: U32, +limit: Nat, +want: Bool, +w: Watching(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}), below: Goal(f, Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, w),
    state: State.Ready(log, a, tab, d, n, cap, keys, prog, fuel, wb), live: N.lt(U32.to_nat(dst), U32.to_nat(n)),
    idle: IdleWhen(pick.round(flag), dst),
    evidence: Advance.Next(s, x, i, p, dst, a, whole, prog, fuel, wb, lead, asc, limit),
    +exact: {Trace.trace(s, T.read(R.Sk, a, dst), prog, fuel, wb) == want : Bool},
    +count: Counted(s, (i + 1 : U32), whole), oldbound: AtMost(p, whole),
    check: Check(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, w, Cache{log, a, tab, keys, n}, s,
      (i + 1 : U32), dst, Bool.pick(U32, U32.is_le(dst, 2), (i + 1 : U32), p))) ->
    Checked(raw.pick(flag, f, s, (i + 1 : U32), dst, x,
      Bool.pick(U32, U32.is_le(dst, 2), (i + 1 : U32), p), Cache{log, a, tab, keys, n}, Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}),
      Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, want, w):
  (fit, (at, (safe, keep))) = evidence
  new : Cache = Cache{log, a, tab, keys, n}
  +env : Env = Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}
  +i2 = (i + 1 : U32)
  +p2 = Bool.pick(U32, U32.is_le(dst, 2), i2, p)
  +trace = Trace.trace(s, T.read(R.Sk, a, dst), prog, fuel, wb)
  saved = Equal.trans(Bool, Saved(p2, env), trace, want, keep, exact)
  bound = choose.bound(U32.is_le(dst, 2), i2, p, whole, counted.bound(s, i2, whole, count), oldbound)
  taken(flag, f, s, i2, dst, x, p2, new, env, want, w, below,
    (state, (live, (idle, (fit, (at, (safe, ((saved, bound), (exact, count)))))))), check)

def read.use(edge: Table.Edge, +f: Nat, +s: String, +x: U32, +i: U32, +id: U32, +q: U32, +p: U32,
    +log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    +whole: Cursor.Cursor, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +d: Nat, +cap: U32, +limit: Nat, +want: Bool, +w: Watching(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}), -got: R.Dr, below: Goal(f, Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, w),
    fixed: Fixed(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}),
    good: Good(Read{}, SCon{Chr{x}, s}, i, id, q, p, Cache{log, a, tab, keys, n}, Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, want),
    check: Check(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, w, Cache{log, a, tab, keys, n}, SCon{Chr{x}, s}, i, id, p),
    edgeproof: ReadRefine.Refined(edge, f, s, x, a, tab, keys, n, i, id, p, prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap, got)) ->
    Checked(got, Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, want, w):
  match edge:
    case Table.Cold{}:
      +env : Env = Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}
      +c : Cache = Cache{log, a, tab, keys, n}
      %Equal.sym(R.Dr, got, run(f, LearnChar{}, s, i, id, x, p, c, env), edgeproof) : Checked(_, env, want, w)
      below(LearnChar{}, s, i, id, x, p, c, want, good, check)
    case Table.Accept{}:
      (_, (_, (_, (_, (_, (_, (saved, (residual, _)))))))) = good
      (_, capsSaved) = check
      (eq, yes) = edgeproof
      +env : Env = Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}
      +trace = Trace.trace(SCon{Chr{x}, s}, T.read(R.Sk, a, id), prog, fuel, wb)
      %Equal.sym(R.Dr, got, ReadRound.hit.result(f, p), eq) : Checked(_, env, want, w)
      hit(f, p, env, want, w, Equal.trans(Bool, True{}, trace, want, Equal.sym(Bool, trace, True{}, yes), residual), saved, capsSaved)
    case Table.Step{+dst}:
      (lim, _) = fixed
      (+state, (_, (_, (+fit, (at, (safe, ((saved, oldbound), (residual, count)))))))) = good
      (eq, (+same, (live, (+key, no)))) = edgeproof
      +env : Env = Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}
      +extra = Bool.not(R.lead.has(R.str.head(s), R.asc.or(asc), R.lead.sets(lead)))
      +gate = R.dk.sk(lead, asc)
      +flag = (U32.is_le(dst, 2) && gate) && extra
      +old = Trace.trace(SCon{Chr{x}, s}, T.read(R.Sk, a, id), prog, fuel, wb)
      +trace = Trace.trace(s, T.read(R.Sk, a, dst), prog, fuel, wb)
      +ans = Equal.trans(Bool, trace, old, want, Equal.sym(Bool, old, trace, same), residual)
      +keep = Equal.trans(Bool, Saved(p, env), want, trace, saved, Equal.sym(Bool, trace, want, ans))
      +rows = cache.rows(log, a, tab, d, n, cap, keys, prog, fuel, wb, state)
      +le = limit.le(limit, lim)
      +next = Advance.advance(s, x, i, p, dst, a, whole, R.dk.kind(T.read(R.Sk, a, id)), Cert.step(a, id, x, prog, fuel), prog, fuel,
        wb, lead, asc, limit, le, fit, rows, at, safe, key, keep)
      loc = advance.location(s, x, i, p, dst, a, whole, prog, fuel, wb, lead, asc, limit, next)
      watched = Caps.on.edge(whole, engine(env), w, s, i, p, x, T.read(R.Sk, a, id), a, dst, Cert.step(a, id, x, prog, fuel),
        rows, key, {==}, no, loc, check)
      -follow = ReadRound.follow(f, True{}, False{}, dst, x, s, T.reify(U32, tab), T.reify(R.Sk, a), keys, n, i, id, p, prog, fuel, wb,
        lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap)
      %Equal.sym(R.Dr, got, follow, eq) : Checked(_, env, want, w)
      advance.use(f, flag, s, x, i, p, dst, log, a, tab, keys, n, whole, prog, fuel, wb, lead, asc, d, cap, limit, want, w, below, state, live,
        idle.when(flag, dst, gate, extra, {==}), next, ans, counted.char(s, x, i, whole, limit, le, fit, count), oldbound, watched)

def read.decoded(+f: Nat, +s: String, +x: U32, +i: U32, +id: U32, +q: U32, +p: U32,
    +log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    +whole: Cursor.Cursor, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +d: Nat, +cap: U32, +limit: Nat, +want: Bool, +w: Watching(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}), -got: R.Dr, below: Goal(f, Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, w),
    fixed: Fixed(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}),
    good: Good(Read{}, SCon{Chr{x}, s}, i, id, q, p, Cache{log, a, tab, keys, n}, Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, want),
    check: Check(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, w, Cache{log, a, tab, keys, n}, SCon{Chr{x}, s}, i, id, p),
    decoded: &edge: Table.Edge -> ReadRefine.Refined(edge, f, s, x, a, tab, keys, n, i, id, p, prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap, got)) ->
    Checked(got, Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, want, w):
  (edge, proof) = decoded
  read.use(edge, f, s, x, i, id, q, p, log, a, tab, keys, n, whole, prog, fuel, wb, lead, asc, d, cap, limit, want, w, got, below, fixed, good, check, proof)

def cache.upper(+log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +keys: R.Trie<List<&2, R.Ix>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    state: State.Ready(log, a, tab, d, n, cap, keys, prog, fuel, wb)) -> N.le(U32.to_nat(n), U32.to_nat(cap)):
  (_, (_, (_, (_, (upper, _))))) = state
  upper

def cache.table(+log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +d: Nat, +n: U32, +cap: U32,
    +keys: R.Trie<List<&2, R.Ix>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    state: State.Ready(log, a, tab, d, n, cap, keys, prog, fuel, wb)) -> Table.Table(a, tab, d, n, prog, fuel, wb):
  (_, (_, (_, (_, (_, (_, proof)))))) = state
  Cert.table(log, a, tab, d, n, prog, fuel, wb, proof)

def read.cons(ascii: Bool, +f: Nat, +s: String, +x: U32, +i: U32, +id: U32, +q: U32, +p: U32,
    +c: Cache, +e: Env, +want: Bool, +w: Watching(e), below: Goal(f, e, w), +fixed: Fixed(e),
    +good: Good(Read{}, SCon{Chr{x}, s}, i, id, q, p, c, e, want), flag: {U32.is_lt(x, 128) == ascii : Bool},
    check: Check(e, w, c, SCon{Chr{x}, s}, i, id, p)) ->
    Checked(run(1n+f, Read{}, SCon{Chr{x}, s}, i, id, q, p, c, e), e, want, w):
  match ascii:
    case False{}:
      Cache{log, +a, +tab, +keys, +n} = c
      Env{whole, +prog, +fuel, +wb, +lead, +asc, d, +cap, limit} = e
      +idx = Col.offset(id, x)
      -next = run(f, LearnChar{}, s, i, id, x, p, c, e)
      %T.tree_get(U32, tab, idx) :
        Checked(R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SCon{Chr{x}, s}, _, T.reify(R.Sk, a), keys, n, i, id, q, p, prog, fuel, wb,
          lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap), e, want, w)
      -got = R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SCon{Chr{x}, s}, (T.reify(U32, tab), T.read(U32, tab, idx)), T.reify(R.Sk, a),
        keys, n, i, id, q, p, prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap)
      %Equal.sym(R.Dr, got, next, ReadRound.wide(f, x, s, T.reify(U32, tab), T.reify(R.Sk, a), keys, n, i, id, q, p, prog, fuel, wb,
        lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap, T.read(U32, tab, idx), flag)) : Checked(_, e, want, w)
      below(LearnChar{}, s, i, id, x, p, c, want, good, check)
    case True{}:
      Cache{+log, +a, +tab, +keys, +n} = c
      Env{+whole, +prog, +fuel, +wb, +lead, +asc, +d, +cap, +limit} = e
      (eq, (_, (_, (capfit, room)))) = fixed
      (+state, (live, _)) = good
      +count = cache.upper(log, a, tab, d, n, cap, keys, prog, fuel, wb, state)
      fit = N.lt_of_lt_of_le(U32.to_nat(id), U32.to_nat(n), L.pow2(d), live,
        N.le_trans(U32.to_nat(n), U32.to_nat(cap), L.pow2(d), count, capfit))
      nr = N.lt_of_le_of_lt(Nat.add(U32.to_nat(n), 2n), Nat.add(U32.to_nat(cap), 2n), limit,
        N.add_le_add_right(U32.to_nat(n), U32.to_nat(cap), 2n, count), room)
      read.decoded(f, s, x, i, id, q, p, log, a, tab, keys, n, whole, prog, fuel, wb, lead, asc, d, cap, limit, want, w,
        run(1n+f, Read{}, SCon{Chr{x}, s}, i, id, q, p, c, e), below, fixed, good, check,
        ReadRefine.refine(f, s, x, a, tab, d, keys, n, i, id, q, p, prog, fuel, wb,
          lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap, limit, eq, nr, fit, flag,
          cache.table(log, a, tab, d, n, cap, keys, prog, fuel, wb, state)))

def read.next(+f: Nat, +s: String, +i: U32, +id: U32, +q: U32, +p: U32, +c: Cache, +e: Env, +want: Bool,
    +w: Watching(e), below: Goal(f, e, w), fixed: Fixed(e), good: Good(Read{}, s, i, id, q, p, c, e, want),
    check: Check(e, w, c, s, i, id, p)) ->
    Checked(run(1n+f, Read{}, s, i, id, q, p, c, e), e, want, w):
  match s:
    case SNil{}:
      Cache{log, +a, +tab, +keys, +n} = c
      Env{whole, +prog, +fuel, +wb, +lead, +asc, d, +cap, limit} = e
      (_, (_, (_, (_, (_, (_, (saved, (residual, _)))))))) = good
      +idx = Col.offset(id, 0)
      +flag = Trace.trace(SNil{}, T.read(R.Sk, a, id), prog, fuel, wb)
      %T.tree_get(U32, tab, idx) :
        Checked(R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SNil{}, _, T.reify(R.Sk, a), keys, n, i, id, q, p, prog, fuel, wb,
          lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap), e, want, w)
      -got = R.dfas(1n+f, R.DsRead{}, R.Dz0{}, SNil{}, (T.reify(U32, tab), T.read(U32, tab, idx)), T.reify(R.Sk, a), keys, n, i, id, q, p,
        prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap)
      %Equal.sym(R.Dr, got, R.dr.end(flag, p), ReadRefine.eof(f, T.reify(U32, tab), T.read(U32, tab, idx), a, keys, n, i, id, q, p,
        prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap)) : Checked(_, e, want, w)
      (end(flag, p, e, want, residual, saved), Caps.on.eof(flag, source(e), engine(e), w, i, T.read(R.Sk, a, id), p, {==}, check))
    case SCon{Chr{+x}, +t}:
      read.cons(U32.is_lt(x, 128), f, t, x, i, id, q, p, c, e, want, w, below, fixed, good, {==}, check)

def learned.idle(flag: Bool, +dst: U32, +gate: Bool, eq: {(U32.is_le(dst, 2) && gate) == flag : Bool}) ->
    IdleWhen(pick.round(flag), dst):
  match flag:
    case False{}:
      Unit{}
    case True{}:
      Restart.small(dst, and.left(U32.is_le(dst, 2), gate, eq))

def take.run(+f: Nat, +hit: Bool, +ok: Bool, +dst: U32, +s: String, +i: U32, +x: U32, +p: U32, c: Cache, e: Env) -> R.Dr:
  Cache{log, a, tab, keys, n} = c
  Env{whole, prog, fuel, wb, +lead, +asc, d, cap, limit} = e
  LearnRound.take.next(f, hit, ok, dst, s, T.reify(U32, tab), T.reify(R.Sk, a), keys, n, i, x, p,
    prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap)

def take.terminal(f: Nat, flag: Bool, +dst: U32, +s: String, +i: U32, +x: U32, +p: U32, c: Cache, e: Env) ->
    {take.run(f, flag, False{}, dst, s, i, x, p, c, e) == Bool.pick(R.Dr, flag, ReadRound.hit.result(f, p), R.DFull{p}) : R.Dr}:
  match f flag c e:
    case 0n False{} Cache{_, _, _, _, _} Env{_, _, _, _, _, _, _, _, _}:
      {==}
    case 0n True{} Cache{_, _, _, _, _} Env{_, _, _, _, _, _, _, _, _}:
      {==}
    case 1n+_ False{} Cache{_, _, _, _, _} Env{_, _, _, _, _, _, _, _, _}:
      {==}
    case 1n+_ True{} Cache{_, _, _, _, _} Env{_, _, _, _, _, _, _, _, _}:
      {==}

def HitSeed(flag: Bool, +ok: Bool) -> Data:
  match flag:
    case False{}:
      Unit
    case True{}:
      {ok == False{} : Bool}

def hit.seed(flag: Bool, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +cap: U32, +key: R.Sk) ->
    HitSeed(flag, U32.is_ne(R.ik.id(R.dfa.ik(flag, keys, n, cap, key)), R.seed.id())):
  match flag:
    case False{}:
      Unit{}
    case True{}:
      {==}

def CacheReady(c: Cache, e: Env) -> Data:
  Cache{log, a, tab, keys, n} = c
  Env{whole, prog, fuel, wb, lead, asc, d, cap, limit} = e
  State.Ready(log, a, tab, d, n, cap, keys, prog, fuel, wb)

def StepHit(c: Cache, e: Env, +id: U32, +x: U32, +hit: Bool) -> Data:
  Cache{log, a, tab, keys, n} = c
  Env{whole, prog, fuel, wb, lead, asc, d, cap, limit} = e
  {R.dt.hit(Cert.step(a, id, x, prog, fuel)) == hit : Bool}

def LearnCell(+ok: Bool, before: Cache, after: Cache, env: Env, +id: U32, +x: U32, +dst: U32) -> Data:
  Cache{_, a, _, _, _} = before
  Cache{_, b, _, _, n} = after
  Env{_, prog, fuel, wb, _, _, _, _, _} = env
  Learn.LiveCell(ok, b, U32.to_nat(n), Learn.target(Cert.step(a, id, x, prog, fuel), wb, x), dst)

def learn.miss(ok: Bool, +f: Nat, +s: String, +x: U32, +i: U32, +id: U32, +p: U32, +dst: U32,
    +before: Cache, +after: Cache, +env: Env, +want: Bool, +w: Watching(env), below: Goal(f, env, w), fixed: Fixed(env),
    good: Good(LearnChar{}, s, i, id, x, p, before, env, want),
    raw: LearnCell(ok, before, after, env, id, x, dst), +new: CacheReady(after, env),
    +no: StepHit(before, env, id, x, False{}),
    check: Check(env, w, before, SCon{Chr{x}, s}, i, id, p)) ->
    Checked(take.run(f, False{}, ok, dst, s, i, x, p, after, env), env, want, w):
  match ok:
    case False{}:
      Cache{_, _, _, _, _} = before
      Cache{_, _, _, _, _} = after
      Env{_, _, _, _, _, _, _, _, _} = env
      (_, (_, (_, (_, (_, (_, (saved, _))))))) = good
      (_, capsSaved) = check
      %Equal.sym(R.Dr, take.run(f, False{}, False{}, dst, s, i, x, p, after, env), R.DFull{p}, take.terminal(f, False{}, dst, s, i, x, p, after, env)) :
        Checked(_, env, want, w)
      (saved, Caps.on.full(source(env), engine(env), w, p, capsSaved))
    case True{}:
      Cache{_, +a, _, _, _} = before
      Cache{+log, +b, +tab, +keys, +n} = after
      Env{+whole, +prog, +fuel, +wb, +lead, +asc, +d, +cap, +limit} = env
      (lim, _) = fixed
      (_, (_, (_, (+fit, (at, (safe, ((saved, oldbound), (residual, count)))))))) = good
      (+bound, +key) = raw
      +oldkey = T.read(R.Sk, a, id)
      +old = Trace.trace(SCon{Chr{x}, s}, oldkey, prog, fuel, wb)
      +trace = Trace.trace(s, T.read(R.Sk, b, dst), prog, fuel, wb)
      same = Trace.step(s, x, oldkey, b, n, dst, prog, fuel, wb, no, (bound, key))
      +ans = Equal.trans(Bool, trace, old, want, Equal.sym(Bool, old, trace, same), residual)
      keep = Equal.trans(Bool, Saved(p, env), want, trace, saved, Equal.sym(Bool, trace, want, ans))
      +rows = cache.rows(log, b, tab, d, n, cap, keys, prog, fuel, wb, new)
      +le = limit.le(limit, lim)
      +next = Advance.advance(s, x, i, p, dst, b, whole, R.dk.kind(oldkey), Cert.step(a, id, x, prog, fuel), prog, fuel, wb,
        lead, asc, limit, le, fit, rows, at, safe, key, keep)
      loc = advance.location(s, x, i, p, dst, b, whole, prog, fuel, wb, lead, asc, limit, next)
      watched = Caps.on.edge(whole, engine(env), w, s, i, p, x, oldkey, b, dst, Cert.step(a, id, x, prog, fuel),
        rows, key, {==}, no, loc, check)
      +gate = R.dk.sk(lead, asc)
      +skip = U32.is_le(dst, 2) && gate
      advance.use(f, skip, s, x, i, p, dst, log, b, tab, keys, n, whole, prog, fuel, wb, lead, asc, d, cap, limit, want, w, below, new,
        CacheProof.slot.old(dst, n, bound), learned.idle(skip, dst, gate, {==}), next, ans,
        counted.char(s, x, i, whole, limit, le, fit, count), oldbound, watched)

def learn.branch(flag: Bool, +ok: Bool, +f: Nat, +s: String, +x: U32, +i: U32, +id: U32, +p: U32, +dst: U32,
    +before: Cache, +after: Cache, +env: Env, +want: Bool, +w: Watching(env), below: Goal(f, env, w), fixed: Fixed(env),
    good: Good(LearnChar{}, s, i, id, x, p, before, env, want),
    raw: LearnCell(ok, before, after, env, id, x, dst), new: CacheReady(after, env),
    yes: StepHit(before, env, id, x, flag), seed: HitSeed(flag, ok),
    check: Check(env, w, before, SCon{Chr{x}, s}, i, id, p)) ->
    Checked(take.run(f, flag, ok, dst, s, i, x, p, after, env), env, want, w):
  match flag:
    case False{}:
      learn.miss(ok, f, s, x, i, id, p, dst, before, after, env, want, w, below, fixed, good, raw, new, yes, check)
    case True{}:
      Cache{_, +a, _, _, _} = before
      Env{_, +prog, +fuel, +wb, _, _, _, _, _} = env
      (_, (_, (_, (_, (_, (_, (saved, (residual, _)))))))) = good
      (_, capsSaved) = check
      +oldkey = T.read(R.Sk, a, id)
      +trace = Trace.trace(SCon{Chr{x}, s}, oldkey, prog, fuel, wb)
      proved = Trace.hit(s, x, oldkey, prog, fuel, wb, yes)
      %Equal.sym(Bool, ok, False{}, seed) : Checked(take.run(f, True{}, _, dst, s, i, x, p, after, env), env, want, w)
      %Equal.sym(R.Dr, take.run(f, True{}, False{}, dst, s, i, x, p, after, env), ReadRound.hit.result(f, p),
        take.terminal(f, True{}, dst, s, i, x, p, after, env)) : Checked(_, env, want, w)
      hit(f, p, env, want, w, Equal.trans(Bool, True{}, trace, want, Equal.sym(Bool, trace, True{}, proved), residual), saved, capsSaved)

def learn.use(+f: Nat, +s: String, +x: U32, +i: U32, +id: U32, +p: U32,
    +log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    +whole: Cursor.Cursor, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +d: Nat, +cap: U32, +limit: Nat, +want: Bool, +w: Watching(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}), -got: R.Dr, below: Goal(f, Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, w),
    fixed: Fixed(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}),
    good: Good(LearnChar{}, s, i, id, x, p, Cache{log, a, tab, keys, n}, Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, want),
    check: Check(Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, w, Cache{log, a, tab, keys, n}, SCon{Chr{x}, s}, i, id, p),
    evidence: LearnRefine.Next(f, log, a, tab, d, n, cap, s, i, id, x, p, prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead),
      R.dk.sk(lead, asc), R.dfa.ik(R.dt.hit(Cert.step(a, id, x, prog, fuel)), keys, n, cap, Learn.target(Cert.step(a, id, x, prog, fuel), wb, x)), got)) ->
    Checked(got, Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}, want, w):
  (+b, (eq, (cell, new))) = evidence
  +step = Cert.step(a, id, x, prog, fuel)
  +flag = R.dt.hit(step)
  +key = Learn.target(step, wb, x)
  +ik = R.dfa.ik(flag, keys, n, cap, key)
  +dst = R.ik.id(ik)
  +ok = U32.is_ne(dst, R.seed.id())
  before : Cache = Cache{log, a, tab, keys, n}
  +after : Cache = Cache{Cert.Learned{log, a, tab, n, id, x, dst}, b, Cert.after(a, tab, id, x, dst, prog, fuel), R.ik.keys(ik), R.ik.n(ik)}
  +env : Env = Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}
  %Equal.sym(R.Dr, got, take.run(f, flag, ok, dst, s, i, x, p, after, env), eq) : Checked(_, env, want, w)
  learn.branch(flag, ok, f, s, x, i, id, p, dst, before, after, env, want, w, below, fixed, good, cell, new, {==}, hit.seed(flag, keys, n, cap, key), check)

def LearnGoal(+f: Nat, +e: Env, +w: Watching(e)) -> Type:
  @+s:String -> @+i:U32 -> @+id:U32 -> @+x:U32 -> @+p:U32 -> @+c:Cache -> @+want:Bool ->
    @+good:Good(LearnChar{}, s, i, id, x, p, c, e, want) -> Check(e, w, c, SCon{Chr{x}, s}, i, id, p) -> Checked(run(f, LearnChar{}, s, i, id, x, p, c, e), e, want, w)

def learn.one(+e: Env, +w: Watching(e), +s: String, +i: U32, +id: U32, +x: U32, +p: U32, +c: Cache, +want: Bool,
    +good: Good(LearnChar{}, s, i, id, x, p, c, e, want),
    check: Check(e, w, c, SCon{Chr{x}, s}, i, id, p)) ->
    Checked(run(1n, LearnChar{}, s, i, id, x, p, c, e), e, want, w):
  Env{whole, +prog, +fuel, +wb, +lead, +asc, d, +cap, limit} = e
  Cache{log, +a, +tab, +keys, +n} = c
  (_, (_, (_, (_, (_, (_, (saved, _))))))) = good
  (_, capsSaved) = check
  %T.tree_get(U32, tab, 0) :
    Checked(R.dfas(1n, R.DsLearn{}, R.Dz0{}, s, _, T.reify(R.Sk, a), keys, n, i, id, x, p, prog, fuel, wb,
      lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap), e, want, w)
  (saved, Caps.on.full(source(e), engine(e), w, p, capsSaved))

def learn.more(+f: Nat, +e: Env, +w: Watching(e), below: Goal(f, e, w), +fixed: Fixed(e), +s: String, +i: U32, +id: U32, +x: U32, +p: U32, +c: Cache, +want: Bool,
    +good: Good(LearnChar{}, s, i, id, x, p, c, e, want),
    check: Check(e, w, c, SCon{Chr{x}, s}, i, id, p)) ->
    Checked(run(2n+f, LearnChar{}, s, i, id, x, p, c, e), e, want, w):
  Env{+whole, +prog, +fuel, +wb, +lead, +asc, +d, +cap, +limit} = e
  (_, (dep, (tdep, (capfit, _)))) = fixed
  Cache{+log, +a, +tab, +keys, +n} = c
  (state, (live, _)) = good
  %T.tree_get(U32, tab, 0) :
    Checked(R.dfas(2n+f, R.DsLearn{}, R.Dz0{}, s, _, T.reify(R.Sk, a), keys, n, i, id, x, p, prog, fuel, wb,
      lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap), e, want, w)
  +entry = T.read(U32, tab, 0)
  -got = R.dfas(2n+f, R.DsLearn{}, R.Dz0{}, s, (T.reify(U32, tab), entry), T.reify(R.Sk, a), keys, n, i, id, x, p,
    prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), cap)
  learn.use(f, s, x, i, id, p, log, a, tab, keys, n, whole, prog, fuel, wb, lead, asc, d, cap, limit, want, w, got, below, fixed, good, check,
    LearnRefine.refine(f, log, a, tab, d, n, cap, s, i, id, x, p, keys, prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead),
      R.dk.sk(lead, asc), entry, dep, tdep, capfit, live, state))

def step(+f: Nat, +e: Env, +w: Watching(e), +fixed: Fixed(e), below: Goal(f, e, w), learn: LearnGoal(1n+f, e, w),
    +mode: Round, +s: String, +i: U32, +id: U32, +q: U32, +p: U32, +c: Cache, +want: Bool, good: Good(mode, s, i, id, q, p, c, e, want),
    check: Check(e, w, c, input(mode, s, q), i, id, p)) ->
    Checked(run(1n+f, mode, s, i, id, q, p, c, e), e, want, w):
  match mode:
    case Read{}:
      read.next(f, s, i, id, q, p, c, e, want, w, below, fixed, good, check)
    case SkipIdle{}:
      skip.next(f, s, i, id, q, p, c, e, want, w, below, fixed, good, check)
    case LearnChar{}:
      learn(s, i, id, q, p, c, want, good, check)

def exhausted(+e: Env, +w: Watching(e), +mode: Round, +s: String, +i: U32, +id: U32, +q: U32, +p: U32, +c: Cache, +want: Bool,
    good: Good(mode, s, i, id, q, p, c, e, want),
    check: Check(e, w, c, input(mode, s, q), i, id, p)) ->
    Checked(run(0n, mode, s, i, id, q, p, c, e), e, want, w):
  Env{_, _, _, _, _, _, _, _, _} = e
  Cache{_, _, _, _, _} = c
  (_, (_, (_, (_, (_, (_, (saved, _))))))) = good
  (_, capsSaved) = check
  (saved, Caps.on.full(source(e), engine(e), w, p, capsSaved))

# Fuel exhaustion and a full cache are valid exits: both use a certified restart.
def loop(+f: Nat, +e: Env, +w: Watching(e), +fixed: Fixed(e)) -> Goal(f, e, w):
  match f:
    case 0n:
      exhausted(e, w)
    case 1n:
      step(0n, e, w, fixed, loop(0n, e, w, fixed), learn.one(e, w))
    case 2n+g:
      step(1n+g, e, w, fixed, loop(1n+g, e, w, fixed), learn.more(g, e, w, loop(g, e, w, fixed), fixed))
