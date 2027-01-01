import Base
import ./regex.bend as R

# Learn passes its result directly to Take. The old arrays are dead there.
def learn(+f: Nat, +s: String, -tab: Array<U32>, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +i: U32, +id: U32, +x: U32, +p: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32, +e: U32) ->
    {R.dfas(1n+f, R.DsLearn{}, R.Dz0{}, s, (tab, e), sts, keys, n, i, id, x, p,
      prog, cfuel, wb, lead, asc, am, sets, sk, cap) ==
      R.dfas(f, R.DsTake{}, R.DzL{R.dfa.learn(Array.get(R.Sk, sts, id), tab, keys, n, id, x, prog, cfuel, wb, cap)},
        s, (Array.new(U32, 0n, 0), 0), Array.new(R.Sk, 0n, R.dk.key(0, Nil{})), keys, n, i, id, x, p,
        prog, cfuel, wb, lead, asc, am, sets, sk, cap) : R.Dr}:
  {==}

def take.next(+f: Nat, +hit: Bool, +ok: Bool, +dst: U32, +s: String, tab: Array<U32>, sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +x: U32, +p: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32) -> R.Dr:
  +idle = ok && U32.is_le(dst, 2)
  +i2 = (i + 1 : U32)
  +p2 = Bool.pick(U32, idle, i2, p)
  +next = Bool.pick(R.Ds, idle && sk, R.DsSkip{}, R.DsRead{})
  +mode = Bool.pick(R.Ds, hit, R.DsHit{}, Bool.pick(R.Ds, ok, next, R.DsFull{}))
  +address = ((dst * 128) + R.str.head(s) : U32)
  R.dfas(f, mode, R.Dz0{}, s, Array.get(U32, tab, address), sts, keys, n, i2, dst, x, p2, prog, cfuel, wb, lead, asc, am, sets, sk, cap)

def take(+f: Nat, +s: String, -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +i: U32, +id: U32, +x: U32, +p: U32, +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32,
    -tab2: Array<U32>, -sts2: Array<R.Sk>, +keys2: R.Trie<List<&2, R.Ix>>, +n2: U32, +dst: U32, +hit: Bool) ->
    {R.dfas(1n+f, R.DsTake{}, R.DzL{R.Dl{tab2, sts2, keys2, n2, dst, hit}}, s, rt, sts, keys, n, i, id, x, p,
      prog, cfuel, wb, lead, asc, am, sets, sk, cap) ==
      take.next(f, hit, U32.is_ne(dst, R.seed.id()), dst, s, tab2, sts2, keys2, n2, i, x, p, prog, cfuel, wb,
        lead, asc, am, sets, sk, cap) : R.Dr}:
  {==}
