import Base
import ./regex.bend as R
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-cursor-proof.bend as Cursor
import ./dfa-idle-proof.bend as Idle
import ./dfa-skip-proof.bend as Skip
import ./dfa-skip-cursor-proof.bend as Shift
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The state and restart index installed by the shipped DsSkip round.
def row(+pass: R.Pass, +prior: U32, +wb: Bool) -> U32:
  Bool.pick(U32, U32.is_ne(R.Pass.n(pass), 0), R.dk.of(wb, R.Pass.prev(pass)), prior)

def restart(+pass: R.Pass, +i: U32, +p: U32) -> U32:
  Bool.pick(U32, U32.is_ne(R.Pass.n(pass), 0), (i + R.Pass.n(pass) : U32), p)

def small.kind(flag: Bool) -> N.lt(U32.to_nat(Bool.pick(U32, flag, 2, 1)), 3n):
  match flag:
    case True{}:
      {==}
    case False{}:
      {==}

def small.row(moved: Bool, +prior: U32, +q: U32, +wb: Bool, small: N.lt(U32.to_nat(prior), 3n)) ->
    N.lt(U32.to_nat(Bool.pick(U32, moved, R.dk.of(wb, q), prior)), 3n):
  match moved:
    case True{}:
      small.kind(wb && R.is_word(q))
    case False{}:
      small

def SafeAt(cur: Cursor.Cursor, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Data:
  Cursor.At{s, kind} = cur
  Skip.SafeLead(lead, asc, s, kind, prog, fuel, wb)

def safe.at(+pass: R.Pass, +s: String, +q: U32, +prior: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +i: U32, +limit: Nat, le: N.le(limit, L.pow2(32n)),
    fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit), safe: Skip.SafeLead(lead, asc, s, prior, prog, fuel, wb),
    scan: Skip.Scan(pass, s, 0, q, prior, prog, fuel, wb)) -> SafeAt(Shift.Dest(pass, s, prior, wb), lead, asc, prog, fuel, wb):
  (+k, (+bound, (end, (prev, _)))) = scan
  +nn = R.Pass.n(pass)
  exact = Shift.count.exact(i, nn, k, String.length(s), limit, le, fit, bound, end)
  %Shift.dest.at(pass, s, q, prior, wb, k, bound, exact, prev) : SafeAt(_, lead, asc, prog, fuel, wb)
  %Equal.sym(Cursor.Cursor, Cursor.at(k, Cursor.At{s, prior}, wb), Cursor.At{R.str.drop(k, s), Skip.next.kind(k, s, prior, wb)}, Shift.at(k, s, prior, wb)) :
    SafeAt(_, lead, asc, prog, fuel, wb)
  Skip.safe.drop(k, lead, asc, s, prior, prog, fuel, wb, safe)

def restart.next(moved: Bool, +i2: U32, +p: U32, +next: Cursor.Cursor, +whole: Cursor.Cursor,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    at: {Cursor.at(U32.to_nat(i2), whole, wb) == next : Cursor.Cursor},
    keep: {Cursor.resume(Cursor.at(U32.to_nat(p), whole, wb), prog, fuel, wb) == Cursor.resume(next, prog, fuel, wb) : Bool}) ->
    {Cursor.resume(Cursor.at(U32.to_nat(Bool.pick(U32, moved, i2, p)), whole, wb), prog, fuel, wb) == Cursor.resume(next, prog, fuel, wb) : Bool}:
  match moved:
    case True{}:
      Equal.cong(Cursor.Cursor, Bool, cur => Cursor.resume(cur, prog, fuel, wb), Cursor.at(U32.to_nat(i2), whole, wb), next, at)
    case False{}:
      keep

def follow(+f: Nat, +pass: R.Pass, +s: String, +i: U32, +id: U32, +p: U32, tab: Array<U32>, states: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32) -> R.Dr:
  +nn = R.Pass.n(pass)
  +s2 = R.str.drop(U32.to_nat(nn), s)
  +id2 = row(pass, id, wb)
  +idx = ((id2 * 128) + R.str.head(s2) : U32)
  R.dfas(f, R.DsRead{}, R.Dz0{}, s2, Array.get(U32, tab, idx), states, keys, n, (i + nn : U32), id2, R.Pass.prev(pass),
    restart(pass, i, p), prog, fuel, wb, lead, asc, am, sets, sk, cap)

def unfold(+f: Nat, +s: String, +i: U32, +id: U32, +q: U32, +p: U32, -tab: Array<U32>, +e: U32, -states: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32) ->
    {R.dfas(1n+f, R.DsSkip{}, R.Dz0{}, s, (tab, e), states, keys, n, i, id, q, p,
      prog, fuel, wb, lead, asc, am, sets, sk, cap) ==
    follow(f, R.skip.lead(lead, asc, s, Chr{q}), s, i, id, p, tab, states, keys, n, prog, fuel, wb, lead, asc, am, sets, sk, cap) : R.Dr}:
  {==}

def Next(+pass: R.Pass, +s: String, +i: U32, +id: U32, +p: U32, +a: T.Tree<R.Sk>, +whole: Cursor.Cursor,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +limit: Nat) -> Data:
  +s2 = R.str.drop(U32.to_nat(R.Pass.n(pass)), s)
  +i2 = (i + R.Pass.n(pass) : U32)
  +id2 = row(pass, id, wb)
  +p2 = restart(pass, i, p)
  +dst = Shift.Dest(pass, s, id, wb)
  +Sigma<N.lt(U32.to_nat(id2), 3n), _ =>
  +Sigma<{T.read(R.Sk, a, id2) == R.dk.key(id2, Nil{}) : R.Sk}, _ =>
  +Sigma<{Cursor.at(U32.to_nat(i2), whole, wb) == dst : Cursor.Cursor}, _ =>
  +Sigma<N.lt(Nat.add(String.length(s2), U32.to_nat(i2)), limit), _ =>
  +Sigma<SafeAt(dst, lead, asc, prog, fuel, wb), _ =>
  +Sigma<{Cursor.resume(Cursor.at(U32.to_nat(p2), whole, wb), prog, fuel, wb) == Cursor.resume(dst, prog, fuel, wb) : Bool}, _ =>
  {Trace.trace(s, R.dk.key(id, Nil{}), prog, fuel, wb) == Cursor.resume(dst, prog, fuel, wb) : Bool}>>>>>>

# The skip round retains a live idle row, an in-range cursor and the same answer.
def refine(+pass: R.Pass, +s: String, +i: U32, +id: U32, +q: U32, +p: U32, +a: T.Tree<R.Sk>, +whole: Cursor.Cursor,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +limit: Nat,
    +le: N.le(limit, L.pow2(32n)), +fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit), rows: Idle.Rows(a), small: N.lt(U32.to_nat(id), 3n),
    cur: {Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{s, id} : Cursor.Cursor},
    saved: {Cursor.resume(Cursor.at(U32.to_nat(p), whole, wb), prog, fuel, wb) == Trace.trace(s, R.dk.key(id, Nil{}), prog, fuel, wb) : Bool},
    safe: Skip.SafeLead(lead, asc, s, id, prog, fuel, wb), +scan: Skip.Scan(pass, s, 0, q, id, prog, fuel, wb)) ->
    Next(pass, s, i, id, p, a, whole, prog, fuel, wb, lead, asc, limit):
  +nn = R.Pass.n(pass)
  +id2 = row(pass, id, wb)
  +i2 = (i + nn : U32)
  +dst = Shift.Dest(pass, s, id, wb)
  +live = small.row(U32.is_ne(nn, 0), id, R.Pass.prev(pass), wb, small)
  +at = Shift.relocate(pass, s, q, id, prog, fuel, wb, i, whole, limit, le, fit, cur, scan)
  +input = Trace.trace(s, R.dk.key(id, Nil{}), prog, fuel, wb)
  +out = Cursor.resume(dst, prog, fuel, wb)
  inside = N.lt_of_le_of_lt(String.length(s), Nat.add(String.length(s), U32.to_nat(i)), limit, N.le_add_right(String.length(s), U32.to_nat(i)), fit)
  +same = Shift.result(pass, s, q, id, prog, fuel, wb, limit, le, inside, scan)
  keep = Equal.trans(Bool, Cursor.resume(Cursor.at(U32.to_nat(p), whole, wb), prog, fuel, wb), input, out, saved, same)
  (live, (Idle.read(id2, a, rows, live), (at,
    (Shift.residual.fit(pass, s, q, id, prog, fuel, wb, i, limit, le, fit, scan),
    (safe.at(pass, s, q, id, prog, fuel, wb, lead, asc, i, limit, le, fit, safe, scan),
      (restart.next(U32.is_ne(nn, 0), i2, p, dst, whole, prog, fuel, wb, at, keep), same))))))
