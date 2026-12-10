import Base
import ./regex.bend as R
import ./capture-cache-table-proof.bend as Cache
import ./capture-entry-proof.bend as Entry
import ./capture-spin-refine-proof.bend as Refine
import ./pike-skip-proof.bend as Pike
import bend-mathlib@0.8.0.0/nat.bend as N

def run(+f: Nat, r: R.Qa, +len: U32, env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +cap: U32) -> Array<U32> & Refine.Answer():
  Cache.Machine{prog, fuel, slots, any} = env
  R.runqa(f, r, len, prog, fuel, init, start, asc, any, slots, cap)

def standard(+f: Nat, r: R.Rb, +len: U32, env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>) -> Array<U32> & Refine.Answer():
  Cache.Machine{prog, fuel, _, any} = env
  R.runb(f, r, len, prog, fuel, init, start, asc, any)

def end(env: Cache.Machine, q: R.Qst, a: Array<U32>) -> Array<U32> & Refine.Answer():
  Cache.Machine{prog, _, _, any} = env
  R.qa.end.status(q, a, prog, any)

def finish(st: R.Vm, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, -q: R.Qst, -ar: R.Ar, -a: Array<U32>,
    +min: Nat, loaded: Entry.loaded(st, ar, q, min)) ->
    {end(env, q, a) == (a, Pike.ref(SNil{}, Refine.runner(env, init), 0, st)) : Array<U32> & Refine.Answer()}:
  R.Vm{+xs, +best} = st
  Cache.Machine{+prog, _, _, +any} = env
  Entry.eof(R.Vm{xs, best}, ar, q, a, prog, any, min, loaded)

def eof(+f: Nat, +len: U32, env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +asc: Maybe<&2, R.Asc>, +cap: U32, -a: Array<U32>, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +i: U32,
    -ar: R.Ar, -q: R.Qst, +same: Bool, +st: R.Vm, +min: Nat, loaded: Entry.loaded(st, ar, q, min)) ->
    {run(1n+f, R.Qa{a, tab, ix, n, row, i, R.DEnd{}, q, same}, len, env, init, start, asc, cap) ==
      (a, Pike.ref(SNil{}, Refine.runner(env, init), 0, st)) : Array<U32> & Refine.Answer()}:
  Cache.Machine{+prog, +cfuel, +slots, +any} = env
  finish(st, Cache.Machine{prog, cfuel, slots, any}, init, q, ar, a, min, loaded)

def plain(+f: Nat, +len: U32, env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +asc: Maybe<&2, R.Asc>, +cap: U32, -a: Array<U32>, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +i: U32,
    dc: R.Dc, +same: Bool, +st: R.Vm) ->
    {run(1n+f, R.Qa{a, tab, ix, n, row, i, dc, R.QPlain{st}, same}, len, env, init, start, asc, cap) ==
      standard(1n+f, R.Rb{a, i, dc, st}, len, env, init, start, asc) : Array<U32> & Refine.Answer()}:
  match env dc st:
    case Cache.Machine{_, _, _, _} R.DEnd{} R.Vm{_, _}:
      {==}
    case Cache.Machine{+prog, +cfuel, _, +any} R.Dc{+c, +w} R.Vm{+ths, +b}:
      -r = {R.Rb{a, i, R.Dc{c, w}, R.Vm{ths, b}} : R.Rb}
      Equal.cong(Nat, Array<U32> & Refine.Answer(), g => R.runb(g, r, len, prog, cfuel, init, start, asc, any),
        Nat.add(f, 1n), 1n+f, N.add_comm(f, 1n))
