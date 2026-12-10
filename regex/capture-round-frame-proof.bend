import Base
import ./regex.bend as R
import ./capture-cache-cell-proof.bend as Cell
import ./capture-cache-round-proof.bend as Round
import ./capture-cold-state-proof.bend as State
import ./capture-entry-proof.bend as Entry
import ./capture-identity-proof.bend as Identity
import ./capture-learn-proof.bend as Learn

def flag(r: R.Rq) -> Bool:
  R.Rq{_, _, _, _, _, _, _, _, same} = r
  same

def rebuild(r: Array<U32> & (R.Ik & (U32 & R.Dc)), tab: Array<R.Tr>, q: R.Qst, +same: Bool) -> R.Qa:
  (a, (R.Ik{ix, n, row}, (i, d))) = r
  R.Qa{a, tab, ix, n, row, i, d, q, same}

def from(r: R.Rq, -ar: R.Ar, +init: List<&2, Maybe<&2, U32>>, +cap: U32) ->
    {R.qa.from(r, ar, init, cap) == rebuild(State.frame(r), Cell.table(r), Entry.status(R.qa.from(r, ar, init, cap)), flag(r)) : R.Qa}:
  R.Rq{_, _, _, _, _, _, _, _, _} = r
  {==}

def seed(r: R.Rq, +init: List<&2, Maybe<&2, U32>>) ->
    {R.qa.seed(r, init) == rebuild(State.frame(r), Cell.table(r), Entry.status(R.qa.seed(r, init)), flag(r)) : R.Qa}:
  R.Rq{_, _, _, _, _, _, _, _, _} = r
  {==}

def store(lr: R.Lr, ik: R.Ik, -a: Array<U32>, -t: Array<R.Tr>, +idx: U32, +row: U32, +j: U32, +dc: R.Dc, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {flag(Identity.store(lr, ik, a, t, idx, row, j, dc, R.Vm{xs, best}, init, start)) == Identity.flag(lr, row, R.ik.id(ik), xs) : Bool}:
  R.Lr{_, _, _, _} = lr
  R.Ik{_, _, _} = ik
  {==}

def learned(+lr: R.Lr, -a: Array<U32>, -t: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +cap: U32, +idx: U32, +row: U32,
    +j: U32, +dc: R.Dc, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {flag(R.rq.learn(lr, a, t, ix, n, idx, row, j, dc, R.Vm{xs, best}, init, start, cap)) ==
      Identity.flag(lr, row, R.ik.id(R.intern(ix, n, cap, Learn.key(lr))), xs) : Bool}:
  +st = {R.Vm{xs, best} : R.Vm}
  +ik = R.intern(ix, n, cap, Learn.key(lr))
  %Equal.sym(R.Rq, R.rq.learn(lr, a, t, ix, n, idx, row, j, dc, st, init, start, cap), Identity.store(lr, ik, a, t, idx, row, j, dc, st, init, start),
    Round.rq.store(lr, a, t, ix, n, cap, idx, row, j, dc, st, init, start)) : {flag(_) == Identity.flag(lr, row, R.ik.id(ik), xs) : Bool}
  store(lr, ik, a, t, idx, row, j, dc, xs, best, init, start)
