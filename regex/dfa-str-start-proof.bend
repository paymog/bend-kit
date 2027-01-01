import Base
import ./regex.bend as R
import ./dfa-array-proof.bend as A
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-column-proof.bend as Col
import ./dfa-cursor-proof.bend as Cursor
import ./dfa-idle-proof.bend as Idle
import ./dfa-init-proof.bend as Init
import ./dfa-skip-proof.bend as Skip
import ./dfa-start-proof.bend as Start
import ./dfa-str-loop-proof.bend as Loop
import ./capture-str-monitor-proof.bend as Caps
import ./capture-dfa-monitor-proof.bend as Monitor
import ./dfa-byte-skip-proof.bend as B
import ./dfa-table-certificate.bend as Cert
import ../bits/field-proof.bend as Field
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def initial.idle(flag: Bool, +id: U32, small: N.lt(U32.to_nat(id), 3n)) -> Loop.IdleWhen(Loop.pick.round(flag), id):
  match flag:
    case False{}:
      Unit{}
    case True{}:
      small

def room(+d: Nat, +cap: U32, +limit: Nat, eq: {limit == L.pow2(32n) : Nat}, cap.eq: {U32.to_nat(cap) == L.pow2(d) : Nat},
    tab: N.lt(Nat.add(d, 7n), 32n), fit: N.lt(2n, L.pow2(d))) -> N.lt(Nat.add(U32.to_nat(cap), 2n), limit):
  +n = L.pow2(d)
  %Equal.sym(Nat, limit, L.pow2(32n), eq) : N.lt(Nat.add(U32.to_nat(cap), 2n), _)
  %Equal.sym(Nat, U32.to_nat(cap), n, cap.eq) : N.lt(Nat.add(_, 2n), L.pow2(32n))
  one = N.lt_of_le_of_lt(1n+d, Nat.add(d, 7n), 32n,
    (%Equal.sym(Nat, Nat.add(d, 7n), Nat.add(7n, d), N.add_comm(d, 7n)) : N.le(1n+d, _); N.add_le_add_right(1n, 7n, d, {==})), tab)
  N.lt_trans(Nat.add(n, 2n), L.pow2(1n+d), L.pow2(32n),
    (%N.double_eq_add_sym(n) : N.lt(Nat.add(n, 2n), _); N.add_lt_add_left(2n, n, n, fit)), Field.pow2_lt(1n+d, 32n, one))

def fixed(+d: Nat, +dt: Nat, +cap: U32, +whole: Cursor.Cursor, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +limit: Nat, +eq: {limit == L.pow2(32n) : Nat},
    layout: Init.Layout(d, dt, cap)) -> Loop.Fixed(Loop.Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}):
  (dep, (tab, (tabEq, (+capEq, (fit, _))))) = layout
  +tdep : N.lt(Nat.add(d, 7n), 32n) = (%tabEq : N.lt(_, 32n); tab)
  capfit : N.le(U32.to_nat(cap), L.pow2(d)) = (
    %Equal.sym(Nat, U32.to_nat(cap), L.pow2(d), capEq) : N.le(_, L.pow2(d))
    N.le_refl(L.pow2(d)))
  (eq, (dep, (tdep, (capfit, room(d, cap, limit, eq, capEq, tdep, fit)))))

def cached(+f: Nat, +s: String, +i: U32, +id: U32, +len: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>) -> R.Dr:
  +sk = R.dk.sk(lead, asc)
  R.dfas(f, Bool.pick(R.Ds, sk, R.DsSkip{}, R.DsRead{}), R.Dz0{}, s,
    Array.get(U32, Array.new(U32, R.dk.tab(len), 0), Col.offset(id, R.str.head(s))), R.dk.sts(R.dk.depth(len)), R.dk.keys(R.dk.cap(len)),
    3, i, id, R.dk.none(), i, prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), sk, R.dk.cap(len))

def initial.use(+f: Nat, +s: String, +i: U32, +id: U32, +len: U32, +whole: Cursor.Cursor, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +limit: Nat,
    +w: Monitor.Watch<B.Engine{prog, fuel, wb, R.asc.or(asc), R.lead.sets(lead)}>, below: Loop.Goal(f, Loop.Env{whole, prog, fuel, wb, lead, asc, R.dk.depth(len), R.dk.cap(len), limit}, w),
    +layout: Init.Layout(R.dk.depth(len), R.dk.tab(len), R.dk.cap(len)), +small: N.lt(U32.to_nat(id), 3n),
    fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit),
    +at: {Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{s, id} : Cursor.Cursor},
    +count: Loop.Counted(s, i, whole),
    safe: Skip.SafeLead(lead, asc, s, id, prog, fuel, wb),
    check: Caps.DataAt(whole, B.Engine{prog, fuel, wb, R.asc.or(asc), R.lead.sets(lead)}, w, s, i, R.dk.key(id, Nil{}), i), evidence: Start.Established(R.dk.depth(len), R.dk.cap(len), prog, fuel, wb)) ->
    Loop.Checked(cached(f, s, i, id, len, prog, fuel, wb, lead, asc),
      Loop.Env{whole, prog, fuel, wb, lead, asc, R.dk.depth(len), R.dk.cap(len), limit}, Trace.trace(s, R.dk.key(id, Nil{}), prog, fuel, wb), w):
  (dep, (_, (dtEq, (_, (idleFit, _))))) = layout
  (states, (table, state)) = evidence
  +d = R.dk.depth(len)
  +cap = R.dk.cap(len)
  +a = Init.initial(d)
  +tab = A.fill(U32, Nat.add(d, 7n), 0)
  +keys = R.dk.keys(cap)
  +env : Loop.Env = Loop.Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}
  +c : Loop.Cache = Loop.Cache{Cert.EmptyTable{}, a, tab, keys, 3}
  +flag = R.dk.sk(lead, asc)
  +want = Trace.trace(s, R.dk.key(id, Nil{}), prog, fuel, wb)
  rows = Idle.initial(d, dep, idleFit)
  +key = Equal.sym(R.Sk, T.read(R.Sk, a, id), R.dk.key(id, Nil{}), Idle.read(id, a, rows, small))
  saved = Equal.cong(Cursor.Cursor, Bool, cur => Cursor.resume(cur, prog, fuel, wb), Cursor.at(U32.to_nat(i), whole, wb), Cursor.At{s, id}, at)
  %Equal.sym(Nat, R.dk.tab(len), Nat.add(d, 7n), dtEq) :
    Loop.Checked(R.dfas(f, Bool.pick(R.Ds, flag, R.DsSkip{}, R.DsRead{}), R.Dz0{}, s,
      Array.get(U32, Array.new(U32, _, 0), Col.offset(id, R.str.head(s))), R.dk.sts(d), keys, 3, i, id, R.dk.none(), i,
      prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), flag, cap), env, want, w)
  %states : Loop.Checked(R.dfas(f, Bool.pick(R.Ds, flag, R.DsSkip{}, R.DsRead{}), R.Dz0{}, s,
    Array.get(U32, Array.new(U32, Nat.add(d, 7n), 0), Col.offset(id, R.str.head(s))), _, keys, 3, i, id, R.dk.none(), i,
    prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), flag, cap), env, want, w)
  %table : Loop.Checked(R.dfas(f, Bool.pick(R.Ds, flag, R.DsSkip{}, R.DsRead{}), R.Dz0{}, s,
    Array.get(U32, _, Col.offset(id, R.str.head(s))), T.reify(R.Sk, a), keys, 3, i, id, R.dk.none(), i,
    prog, fuel, wb, lead, asc, R.asc.or(asc), R.lead.sets(lead), flag, cap), env, want, w)
  Loop.taken(flag, f, s, i, id, R.dk.none(), i, c, env, want, w, below,
    (state, (small, (initial.idle(flag, id, small), (fit,
      ((%key : {Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{s, R.dk.kind(_)} : Cursor.Cursor}; at),
        ((%key : Skip.SafeLead(lead, asc, s, R.dk.kind(_), prog, fuel, wb); safe),
          ((saved, Loop.counted.bound(s, i, whole, count)), ((%key : {Trace.trace(s, _, prog, fuel, wb) == want : Bool}; {==}), count)))))))),
    (%key : Caps.DataAt(whole, Loop.engine(env), w, s, i, _, i); check))

def initial.watch(+f: Nat, +s: String, +i: U32, +id: U32, +len: U32, +whole: Cursor.Cursor, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +limit: Nat, lim: {limit == L.pow2(32n) : Nat},
    small: N.lt(U32.to_nat(id), 3n), fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit),
    at: {Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{s, id} : Cursor.Cursor}, count: Loop.Counted(s, i, whole),
    safe: Skip.SafeLead(lead, asc, s, id, prog, fuel, wb), +w: Monitor.Watch<B.Engine{prog, fuel, wb, R.asc.or(asc), R.lead.sets(lead)}>,
    check: Caps.DataAt(whole, B.Engine{prog, fuel, wb, R.asc.or(asc), R.lead.sets(lead)}, w, s, i, R.dk.key(id, Nil{}), i)) ->
    Loop.Checked(cached(f, s, i, id, len, prog, fuel, wb, lead, asc),
      Loop.Env{whole, prog, fuel, wb, lead, asc, R.dk.depth(len), R.dk.cap(len), limit}, Trace.trace(s, R.dk.key(id, Nil{}), prog, fuel, wb), w):
  +layout = Init.layout(len)
  +d = R.dk.depth(len)
  +cap = R.dk.cap(len)
  +env : Loop.Env = Loop.Env{whole, prog, fuel, wb, lead, asc, d, cap, limit}
  initial.use(f, s, i, id, len, whole, prog, fuel, wb, lead, asc, limit, w,
    Loop.loop(f, env, w, fixed(d, R.dk.tab(len), cap, whole, prog, fuel, wb, lead, asc, limit, lim, layout)),
    layout, small, fit, at, count, safe, check, Start.start(len, prog, fuel, wb, layout))

def boolean(+d: R.Dr, +e: Loop.Env, +want: Bool, proof: Loop.Checked(d, e, want, Monitor.BoolOnly{})) -> Loop.Verdict(d, e, want):
  (verdict, _) = proof
  verdict

def initial(+f: Nat, +s: String, +i: U32, +id: U32, +len: U32, +whole: Cursor.Cursor, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +limit: Nat, lim: {limit == L.pow2(32n) : Nat},
    small: N.lt(U32.to_nat(id), 3n), fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit),
    at: {Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{s, id} : Cursor.Cursor}, count: Loop.Counted(s, i, whole),
    safe: Skip.SafeLead(lead, asc, s, id, prog, fuel, wb)) ->
    Loop.Verdict(cached(f, s, i, id, len, prog, fuel, wb, lead, asc),
      Loop.Env{whole, prog, fuel, wb, lead, asc, R.dk.depth(len), R.dk.cap(len), limit}, Trace.trace(s, R.dk.key(id, Nil{}), prog, fuel, wb)):
  +env = {Loop.Env{whole, prog, fuel, wb, lead, asc, R.dk.depth(len), R.dk.cap(len), limit} : Loop.Env}
  boolean(cached(f, s, i, id, len, prog, fuel, wb, lead, asc), env, Trace.trace(s, R.dk.key(id, Nil{}), prog, fuel, wb),
    initial.watch(f, s, i, id, len, whole, prog, fuel, wb, lead, asc, limit, lim, small, fit, at, count, safe, Monitor.BoolOnly{}, (Unit{}, Unit{})))
