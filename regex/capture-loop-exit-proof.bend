import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-table-proof.bend as Cache
import ./capture-entry-proof.bend as Entry
import ./capture-exit-proof.bend as Exit
import ./capture-proof.bend as Cap
import ./capture-spin-refine-proof.bend as Refine
import ./pike-skip-proof.bend as Pike
import ../lemmas/array.bend as T

def model(env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>) -> Pike.Runner:
  Pike.Runner{Refine.engine(env, init), start, None{}, asc}

def pair(st: R.Vm, +whole: String, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +asc: Maybe<&2, R.Asc>, +f: Nat, +len: U32, +i: U32) ->
    {(T.reify(U32, Idle.tree(whole)), Pike.ref(SNil{}, Refine.runner(env, Cap.offsets(whole, init)), 0, Cap.vm.state(Cap.Utf8Offsets{whole}, st))) ==
      Input.packed(1n+f, whole, len, i, R.DEnd{}, model(env, init, start, asc), st) : Input.Answer()}:
  R.Vm{_, _} = st
  Cache.Machine{_, _, _, _} = env
  {==}

def eof(+whole: String, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +f: Nat, +len: U32, +i: U32, +p: U32, +st: R.Vm, +ref: R.Vm, +cap: U32, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>,
    +n: U32, +row: U32, -ar: R.Ar, -q: R.Qst, +same: Bool, +min: Nat, loaded: Entry.loaded(Cap.vm.state(Cap.Utf8Offsets{whole}, st), ar, q, min),
    scan: {Pike.observed(st, model(env, init, start, asc), None{}) == Pike.observed(ref, model(env, init, start, asc), None{}) : R.Sc}) ->
    {Exit.run(1n+f, R.Qa{T.reify(U32, Idle.tree(whole)), tab, ix, n, row, i, R.DEnd{}, q, same}, len, env, Cap.offsets(whole, init), start, asc, cap) ==
      Input.output(whole, Pike.ref(SNil{}, model(env, init, start, asc), p, ref)) : Input.Answer()}:
  -a = T.reify(U32, Idle.tree(whole))
  +pr = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +m = Cap.vm.state(pr, st)
  -got = Exit.run(1n+f, R.Qa{a, tab, ix, n, row, i, R.DEnd{}, q, same}, len, env, Cap.offsets(whole, init), start, asc, cap)
  -mid : Input.Answer() = (a, Pike.ref(SNil{}, Refine.runner(env, Cap.offsets(whole, init)), 0, m))
  -refb = Input.packed(1n+f, whole, len, i, R.DEnd{}, model(env, init, start, asc), st)
  -out = Input.output(whole, Pike.ref(SNil{}, model(env, init, start, asc), p, ref))
  Equal.trans(Input.Answer(), got, mid, out, Exit.eof(f, len, env, Cap.offsets(whole, init), start, asc, cap, a, tab, ix, n, row, i, ar, q, same, m, min, loaded),
    Equal.trans(Input.Answer(), mid, refb, out, pair(st, whole, env, init, start, asc, f, len, i),
      Input.eof(f, whole, len, p, i, R.DEnd{}, model(env, init, start, asc), st, ref, {==}, scan)))

# Cache exhaustion continues with the same decoder, mapped VM, and fuel.
def plain(+f: Nat, +whole: String, +len: U32, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +cap: U32,
    -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +i: U32, +dc: R.Dc, +same: Bool, +st: R.Vm) ->
    {Exit.run(1n+f, R.Qa{T.reify(U32, Idle.tree(whole)), tab, ix, n, row, i, dc, R.QPlain{Cap.vm.state(Cap.Utf8Offsets{whole}, st)}, same},
      len, env, Cap.offsets(whole, init), start, asc, cap) ==
      Input.packed(1n+f, whole, len, i, dc, Pike.Runner{Refine.engine(env, init), start, lead, asc}, st) : Input.Answer()}:
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  Exit.plain(f, len, Cache.Machine{prog, fuel, slots, any}, Cap.offsets(whole, init), start, asc, cap,
    T.reify(U32, Idle.tree(whole)), tab, ix, n, row, i, dc, same, Cap.vm.state(Cap.Utf8Offsets{whole}, st))

# An already-saved winner is final even with input still to consume.
def done(+f: Nat, +whole: String, +tail: String, +len: U32, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +cap: U32, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>,
    +n: U32, +row: U32, +i: U32, +p: U32, +c: U32, +w: U32, +same: Bool, +caps: List<&2, Maybe<&2, U32>>, +ref: R.Vm,
    scan: {R.Sc{Nil{}, Some{caps}, False{}} == Pike.observed(ref, model(env, init, start, asc), Some{Chr{c}}) : R.Sc}) ->
    {Exit.run(1n+f, R.Qa{T.reify(U32, Idle.tree(whole)), tab, ix, n, row, i, R.Dc{c, w}, R.QDone{Cap.offsets(whole, caps)}, same},
      len, env, Cap.offsets(whole, init), start, asc, cap) ==
      Input.output(whole, Pike.ref(SCon{Chr{c}, tail}, model(env, init, start, asc), p, ref)) : Input.Answer()}:
  Cache.Machine{+prog, +fuel, _, +any} = env
  +e = {Pike.Engine{prog, fuel, init, any} : Pike.Engine}
  +r = {Pike.Runner{e, start, None{}, asc} : Pike.Runner}
  Equal.cong(Refine.Answer(), Input.Answer(), Input.output(whole), Some{caps},
    Pike.ref(SCon{Chr{c}, tail}, r, p, ref), Pike.ref.saved(tail, c, e, start, None{}, asc, p, ref, caps, scan))
