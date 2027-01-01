import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Packed
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-resume-proof.bend as Snap
import ./capture-entry-proof.bend as Entry
import ./capture-idle-step-proof.bend as Loop
import ./capture-loop-exit-proof.bend as Exit
import ./capture-proof.bend as Cap
import ./capture-round-answer-proof.bend as Answer
import ./pike-skip-proof.bend as Pike
import ../encoding/utf8-spec.bend as S
import ./dfa-cache-proof.bend as Index
import ./dfa-learn-proof.bend as Key
import ../encoding/utf8-arithmetic-proof.bend as Word
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def qa(fix: Loop.Fixed, +snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +i: U32, +dc: R.Dc, status: R.Qst, +flag: Bool) -> R.Qa:
  R.Qa{T.reify(U32, Packed.tree(Loop.whole(fix))), T.reify(R.Tr, Snap.table(snap)), ix, Snap.count(snap), row, i, dc, status, flag}

def plain(f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +i: U32, +dc: R.Dc,
    +flag: Bool, +s: String, +p: U32, +st: R.Vm, +ref: R.Vm,
    enough: N.le(1n+String.length(s), f), valid: S.scalars(s), place: Input.At(Loop.whole(fix), s, p, i),
    read: Input.Read(Loop.source(fix), i, dc), cur: Input.Aligned(Loop.source(fix), s, p, i, dc),
    scan: {Pike.observed(st, Loop.runner(fix), String.get(s, 0n)) == Pike.observed(ref, Loop.runner(fix), String.get(s, 0n)) : R.Sc},
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix))) ->
    {Loop.iterate(f, fix, qa(fix, snap, ix, row, i, dc, R.QPlain{Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st)}, flag)) == Loop.model(fix, s, p, ref) : Input.Answer()}:
  match f:
    case 0n:
      Empty.absurd({Loop.iterate(0n, fix, qa(fix, snap, ix, row, i, dc, R.QPlain{Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st)}, flag)) ==
        Loop.model(fix, s, p, ref) : Input.Answer()}, B.false_ne_true()(enough))
    case 1n+n:
      Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
      Input.Source{+whole, +len, +limit} = src
      Cache.Snapshot{+rows, +tab, +count} = snap
      +k = {Loop.Fixed{Input.Source{whole, len, limit}, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
      +runner = Loop.runner(k)
      +mapped = Cap.vm.state(Cap.Utf8Offsets{whole}, st)
      Equal.trans(Input.Answer(), Loop.iterate(1n+n, k, qa(k, Cache.Snapshot{rows, tab, count}, ix, row, i, dc, R.QPlain{mapped}, flag)),
        Input.packed(1n+n, whole, len, i, dc, runner, st), Loop.model(k, s, p, ref),
        Exit.plain(n, whole, len, env, init, start, lead, asc, cap, T.reify(R.Tr, tab), ix, count, row, i, dc, flag, st),
        pike(s, p, i, dc, st, ref, enough, valid, place, read, cur, scan))

def eof(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +i: U32,
    +flag: Bool, +p: U32, +st: R.Vm, +ref: R.Vm, -ar: R.Ar, -q: R.Qst, +room: Nat,
    loaded: Entry.loaded(Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st), ar, q, room),
    scan: {Pike.observed(st, Loop.runner(fix), None{}) == Pike.observed(ref, Loop.runner(fix), None{}) : R.Sc}) ->
    {Loop.iterate(1n+f, fix, qa(fix, snap, ix, row, i, R.DEnd{}, q, flag)) == Loop.model(fix, SNil{}, p, ref) : Input.Answer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +depth} = fix
  Cache.Snapshot{+rows, +tab, +count} = snap
  Exit.eof(Input.source.whole(src), Cache.Machine{prog, fuel, slots, any}, init, start, asc, f, Input.source.len(src), i, p, st, ref,
    cap, T.reify(R.Tr, tab), ix, count, row, ar, q, flag, room, loaded, scan)

def saved(s: String, +r: Pike.Runner, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +ref: R.Vm,
    scan: {R.Sc{Nil{}, Some{caps}, False{}} == Pike.observed(ref, r, String.get(s, 0n)) : R.Sc}) ->
    {Some{caps} == Pike.ref(s, r, p, ref) : Answer.Answer()}:
  match s r:
    case SNil{} +runner:
      +sc = Pike.observed(ref, runner, None{})
      Equal.sym(Answer.Answer(), Pike.ref(SNil{}, runner, p, ref), Some{caps},
        Equal.trans(Answer.Answer(), Pike.ref(SNil{}, runner, p, ref), R.run.end(sc), Some{caps}, Input.ref.eof(runner, p, ref),
          Equal.cong(R.Sc, Answer.Answer(), R.run.end, sc, R.Sc{Nil{}, Some{caps}, False{}},
            Equal.sym(R.Sc, R.Sc{Nil{}, Some{caps}, False{}}, sc, scan))))
    case SCon{Chr{+c}, +tail} Pike.Runner{e, start, lead, asc}:
      Pike.ref.saved(tail, c, e, start, lead, asc, p, ref, caps, scan)

def done.run(+f: Nat, fix: Loop.Fixed, +snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +i: U32, dc: R.Dc,
    +flag: Bool, +caps: List<&2, Maybe<&2, U32>>) ->
    {Loop.iterate(1n+f, fix, qa(fix, snap, ix, row, i, dc, R.QDone{Cap.offsets(Loop.whole(fix), caps)}, flag)) ==
      Input.output(Loop.whole(fix), Some{caps}) : Input.Answer()}:
  Loop.Fixed{_, Cache.Machine{_, _, _, _}, _, _, _, _, _, _} = fix
  match dc:
    case R.DEnd{}:
      {==}
    case R.Dc{_, _}:
      {==}

def done(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +i: U32, +dc: R.Dc,
    +flag: Bool, +s: String, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +ref: R.Vm,
    scan: {R.Sc{Nil{}, Some{caps}, False{}} == Pike.observed(ref, Loop.runner(fix), String.get(s, 0n)) : R.Sc}) ->
    {Loop.iterate(1n+f, fix, qa(fix, snap, ix, row, i, dc, R.QDone{Cap.offsets(Loop.whole(fix), caps)}, flag)) == Loop.model(fix, s, p, ref) : Input.Answer()}:
  +whole = Loop.whole(fix)
  +r = Loop.runner(fix)
  Equal.trans(Input.Answer(), Loop.iterate(1n+f, fix, qa(fix, snap, ix, row, i, dc, R.QDone{Cap.offsets(whole, caps)}, flag)),
    Input.output(whole, Some{caps}), Loop.model(fix, s, p, ref), done.run(f, fix, snap, ix, row, i, dc, flag, caps),
    Equal.cong(Answer.Answer(), Input.Answer(), Input.output(whole), Some{caps}, Pike.ref(s, r, p, ref), saved(s, r, p, caps, ref, scan)))

def real.row(+row: U32, +cap: U32, room: {U32.is_lt(row, cap) == True{} : Bool},
    max: N.le(U32.to_nat(cap), U32.to_nat(R.seed.id())),
    eq: {U32.is_eq(row, R.seed.id()) == True{} : Bool}) -> Empty:
  +bound = N.lt_of_lt_of_le(U32.to_nat(row), U32.to_nat(cap), U32.to_nat(R.seed.id()),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(row), U32.to_nat(cap)), U32.is_lt(row, cap), True{},
      Equal.sym(Bool, U32.is_lt(row, cap), Nat.is_lt(U32.to_nat(row), U32.to_nat(cap)), L.u32_is_lt_nat(row, cap)), room), max)
  N.lt_irrefl(U32.to_nat(row))(
    (%Equal.sym(U32, row, R.seed.id(), Word.eq.word(row, R.seed.id(), eq)) : N.lt(U32.to_nat(row), U32.to_nat(_)); bound))

def not.sentinel(equal: Bool, +row: U32, +cap: U32, eq: {U32.is_eq(row, R.seed.id()) == equal : Bool},
    room: {U32.is_lt(row, cap) == True{} : Bool}, max: N.le(U32.to_nat(cap), U32.to_nat(R.seed.id()))) ->
    {U32.is_ne(row, R.seed.id()) == True{} : Bool}:
  match equal:
    case False{}:
      Equal.cong(Bool, Bool, Bool.not, U32.is_eq(row, R.seed.id()), False{}, eq)
    case True{}:
      Empty.absurd({U32.is_ne(row, R.seed.id()) == True{} : Bool}, real.row(row, cap, room, max, eq))

def row.known(+rows: T.Tree<R.Sk>, +n: U32, +row: U32, +key: R.Sk, cell: Index.Cell(rows, U32.to_nat(n), key, row)) ->
    N.lt(U32.to_nat(row), U32.to_nat(n)) & {key == T.read(R.Sk, rows, row) : R.Sk}:
  (live, correct) = cell
  (Index.slot.old(row, n, live), Equal.sym(R.Sk, T.read(R.Sk, rows, row), key, correct))

def row.cert(+rows: T.Tree<R.Sk>, +n: U32, +row: U32, +cap: U32, +key: R.Sk,
    active: {U32.is_lt(row, cap) == True{} : Bool}, max: N.le(U32.to_nat(cap), U32.to_nat(R.seed.id())),
    got: Key.LiveCell(U32.is_ne(row, R.seed.id()), rows, U32.to_nat(n), key, row)) ->
    N.lt(U32.to_nat(row), U32.to_nat(n)) & {key == T.read(R.Sk, rows, row) : R.Sk}:
  row.known(rows, n, row, key,
    (%not.sentinel(U32.is_eq(row, R.seed.id()), row, cap, {==}, active, max) :
      Key.LiveCell(_, rows, U32.to_nat(n), key, row);
      got))
