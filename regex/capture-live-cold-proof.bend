import Base
import ./regex.bend as R
import ./capture-cache-cell-proof.bend as Cell
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-state-proof.bend as State
import ./capture-entry-proof.bend as Entry
import ./capture-round-frame-proof.bend as Frame
import ../lemmas/array.bend as T

def Payload(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +row: U32, +c: U32, -r: R.Rq, -a: Array<U32>, +j: U32, +dc: R.Dc, -old: R.Ar, +init: List<&2, Maybe<&2, U32>>,
    +ik: R.Ik, +b: T.Tree<R.Sk>, +dst: U32) -> Type:
  +updated = Cache.replaced(tab, rows, env, row, c, dst)
  +h = {Cache.Wrote{hist, Cache.Snapshot{rows, tab, n}, row, c, dst} : Cache.History}
  {R.qa.from(r, old, init, cap) == Frame.rebuild((a, (ik, (j, dc))), T.reify(R.Tr, updated), Entry.status(R.qa.from(r, old, init, cap)), Frame.flag(r)) : R.Qa} &
    Round.Ready(Cache.Snapshot{b, updated, R.ik.n(ik)}, h, d, cap, R.ik.keys(ik), env) &
    Cache.Target(b, R.ik.n(ik), env, T.read(R.Sk, rows, row), c, R.ik.id(ik))

def Assembled(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +row: U32, +c: U32, -r: R.Rq, -a: Array<U32>, +j: U32, +dc: R.Dc, -old: R.Ar, +init: List<&2, Maybe<&2, U32>>) -> Type:
  (&ik: R.Ik -> &b: T.Tree<R.Sk> -> {Entry.row(r) == R.ik.id(ik) : U32} &
    Payload(rows, tab, n, hist, d, cap, env, row, c, r, a, j, dc, old, init, ik, b, Entry.row(r)))

def frame.row(frame: Array<U32> & (R.Ik & (U32 & R.Dc))) -> U32:
  (_, (ik, _)) = frame
  R.ik.id(ik)

def Props(-r: R.Rq, -old: R.Ar, +init: List<&2, Maybe<&2, U32>>, +cap: U32) -> Type:
  {Entry.row(r) == frame.row(State.frame(r)) : U32} &
  {R.qa.from(r, old, init, cap) == Frame.rebuild(State.frame(r), Cell.table(r), Entry.status(R.qa.from(r, old, init, cap)), Frame.flag(r)) : R.Qa}

def props(r: R.Rq, -old: R.Ar, +init: List<&2, Maybe<&2, U32>>, +cap: U32) -> Props(r, old, init, cap):
  R.Rq{_, _, _, _, _, _, _, _, _} = r
  ({==}, {==})

def related(-r: R.Rq, +ik: R.Ik, -a: Array<U32>, +j: U32, +dc: R.Dc,
    reads: {Entry.row(r) == frame.row(State.frame(r)) : U32}, link: {State.frame(r) == (a, (ik, (j, dc))) : Array<U32> & (R.Ik & (U32 & R.Dc))}) -> {Entry.row(r) == R.ik.id(ik) : U32}:
  Equal.trans(U32, Entry.row(r), frame.row(State.frame(r)), R.ik.id(ik), reads,
    Equal.cong(Array<U32> & (R.Ik & (U32 & R.Dc)), U32, frame.row, State.frame(r), (a, (ik, (j, dc))), link))

def qa(-r: R.Rq, +ik: R.Ik, -a: Array<U32>, -t: Array<R.Tr>, +j: U32, +dc: R.Dc, -old: R.Ar, +init: List<&2, Maybe<&2, U32>>, +cap: U32,
    rebuilt: {R.qa.from(r, old, init, cap) == Frame.rebuild(State.frame(r), Cell.table(r), Entry.status(R.qa.from(r, old, init, cap)), Frame.flag(r)) : R.Qa},
    frame: {State.frame(r) == (a, (ik, (j, dc))) : Array<U32> & (R.Ik & (U32 & R.Dc))}, table: {Cell.table(r) == t : Array<R.Tr>}) ->
    {R.qa.from(r, old, init, cap) == Frame.rebuild((a, (ik, (j, dc))), t, Entry.status(R.qa.from(r, old, init, cap)), Frame.flag(r)) : R.Qa}:
  -q = Entry.status(R.qa.from(r, old, init, cap))
  -same = Frame.flag(r)
  -before = Frame.rebuild(State.frame(r), Cell.table(r), q, same)
  -after = Frame.rebuild((a, (ik, (j, dc))), Cell.table(r), q, same)
  -want = Frame.rebuild((a, (ik, (j, dc))), t, q, same)
  Equal.trans(R.Qa, R.qa.from(r, old, init, cap), before, want, rebuilt,
    Equal.trans(R.Qa, before, after, want,
      Equal.cong(Array<U32> & (R.Ik & (U32 & R.Dc)), R.Qa, f => Frame.rebuild(f, Cell.table(r), q, same), State.frame(r), (a, (ik, (j, dc))), frame),
      Equal.cong(Array<R.Tr>, R.Qa, t0 => Frame.rebuild((a, (ik, (j, dc))), t0, q, same), Cell.table(r), t, table)))

def pack(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +row: U32, +c: U32, -r: R.Rq, -a: Array<U32>, +j: U32, +dc: R.Dc, -old: R.Ar, +init: List<&2, Maybe<&2, U32>>,
    data: Props(r, old, init, cap), facts: State.Physical(rows, tab, n, hist, d, cap, env, row, c, r, a, j, dc)) ->
    Assembled(rows, tab, n, hist, d, cap, env, row, c, r, a, j, dc, old, init):
  (reads, rebuilt) = data
  (+ik, (+frame, (+b, (table, (ready, key))))) = facts
  +rowEq = related(r, ik, a, j, dc, reads, frame)
  payload : Payload(rows, tab, n, hist, d, cap, env, row, c, r, a, j, dc, old, init, ik, b, Entry.row(r)) =
    (%Equal.sym(U32, Entry.row(r), R.ik.id(ik), rowEq) : Payload(rows, tab, n, hist, d, cap, env, row, c, r, a, j, dc, old, init, ik, b, _);
      (qa(r, ik, a, T.reify(R.Tr, Cache.replaced(tab, rows, env, row, c, R.ik.id(ik))), j, dc, old, init, cap, rebuilt, frame, table), (ready, key)))
  (ik, (b, (rowEq, payload)))

def attach(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +row: U32, +c: U32, r: R.Rq, -a: Array<U32>, +j: U32, +dc: R.Dc, -old: R.Ar, +init: List<&2, Maybe<&2, U32>>,
    facts: State.Physical(rows, tab, n, hist, d, cap, env, row, c, r, a, j, dc)) ->
    Assembled(rows, tab, n, hist, d, cap, env, row, c, r, a, j, dc, old, init):
  pack(rows, tab, n, hist, d, cap, env, row, c, r, a, j, dc, old, init, props(r, old, init, cap), facts)
