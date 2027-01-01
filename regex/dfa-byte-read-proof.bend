import Base
import ./regex.bend as R
import ./dfa-read-proof.bend as Read
import ./dfa-table-proof.bend as Table
import ./dfa-column-proof.bend as Col
import ./dfa-read-round-proof.bend as Str
import ./dfa-read-refine-proof.bend as Refine
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-learn-proof.bend as Learn
import ./dfa-cache-proof.bend as Cache
import ../bytes/append-proof.bend as Bytes
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

type Env is Data:
  Env{prog: R.Trie<R.Inst>, cfuel: Nat, wb: Bool, asc: R.Asc, sets: List<&2, R.Inst>, skip: Bool, cap: U32, len: U32}

type Pos is Data:
  Pos{i: U32, id: U32, restart: U32, b: U32}

def run(+f: Nat, mode: R.Db, z: R.Dzb, a: Array<U32> & U32, tab: Array<U32> & U32, sts: Array<R.Sk>,
    keys: R.Trie<List<&2, R.Ix>>, n: U32, cur: Pos, env: Env) -> Array<U32> & R.Dr:
  Pos{i, id, restart, b} = cur
  Env{prog, cfuel, wb, asc, sets, skip, cap, len} = env
  R.dfab(f, mode, z, a, tab, sts, keys, n, len, i, id, restart, b, prog, cfuel, wb, asc, sets, skip, cap)

def prime(+f: Nat, +t: T.Tree<U32>, -tab: Array<U32>, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    +i: U32, +id: U32, +p: U32, +b: U32, +env: Env, +e: U32) ->
    {run(1n+f, R.DbPrime{}, R.Dzb0{}, Array.get(U32, T.reify(U32, t), (i >> 2n : U32)), (tab, e), sts, keys, n, Pos{i, id, p, b}, env) ==
      run(f, R.DbRead{}, R.Dzb0{}, Array.get(U32, T.reify(U32, t), ((i + 1) >> 2n : U32)), Array.get(U32, tab, Col.offset(id, Bytes.peek(t, i))),
        sts, keys, n, Pos{i, id, p, Bytes.peek(t, i)}, env) : Array<U32> & R.Dr}:
  Env{_, _, _, _, _, _, _, _} = env
  %T.tree_get(U32, t, (i >> 2n : U32)) :
    {run(1n+f, R.DbPrime{}, R.Dzb0{}, _, (tab, e), sts, keys, n, Pos{i, id, p, b}, env) ==
      run(f, R.DbRead{}, R.Dzb0{}, Array.get(U32, T.reify(U32, t), ((i + 1) >> 2n : U32)), Array.get(U32, tab, Col.offset(id, Bytes.peek(t, i))),
        sts, keys, n, Pos{i, id, p, Bytes.peek(t, i)}, env) : Array<U32> & R.Dr}
  {==}

# Split the two tests on a cached table word from the choice of its next round.
def follow(+f: Nat, +adv: Bool, +hit: Bool, +dst: U32, a: Array<U32>, +wn: U32, tab: Array<U32>, sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, cur: Pos, +env: Env) -> Array<U32> & R.Dr:
  Pos{+i, +id, p, b} = cur
  Env{prog, cfuel, wb, +asc, sets, +sk, cap, len} = env
  +bn = R.byte.at(wn, (i + 1 : U32))
  +id2 = Bool.pick(U32, adv, dst, id)
  +i2 = Bool.pick(U32, adv, (i + 1 : U32), i)
  +p2 = Bool.pick(U32, adv && U32.is_le(id2, 2), i2, p)
  +md = R.dfa.mode(id2, i2, len, sk && Bool.not(R.asc.has(bn, asc)), R.DbRead{})
  +mode = Bool.pick(R.Db, adv, md, Bool.pick(R.Db, hit, R.DbHit{}, R.DbLearn{}))
  +idx = Bool.pick(U32, adv, Col.offset(id2, bn), 0)
  run(f, mode, R.Dzb0{}, Array.get(U32, a, ((i2 + 1) >> 2n : U32)), Array.get(U32, tab, idx), sts, keys, n,
    Pos{i2, id2, p2, Bool.pick(U32, adv, bn, b)}, env)

def unfold(+f: Nat, -a: Array<U32>, +wn: U32, -tab: Array<U32>, +e: U32, -sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +b: U32, +env: Env) ->
    {run(1n+f, R.DbRead{}, R.Dzb0{}, (a, wn), (tab, e), sts, keys, n, Pos{i, id, p, b}, env) ==
      follow(f, U32.is_lt(b, 128) && U32.is_le(2, e), U32.is_lt(b, 128) && U32.is_eq(e, 1), (e - 2 : U32), a, wn, tab, sts, keys, n,
        Pos{i, id, p, b}, env) : Array<U32> & R.Dr}:
  Env{_, _, _, _, _, _, _, _} = env
  {==}

def miss(+f: Nat, -a: Array<U32>, +wn: U32, -tab: Array<U32>, +e: U32, -sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +b: U32, +env: Env,
    adv: {(U32.is_lt(b, 128) && U32.is_le(2, e)) == False{} : Bool}, hit: {(U32.is_lt(b, 128) && U32.is_eq(e, 1)) == False{} : Bool}) ->
    {run(1n+f, R.DbRead{}, R.Dzb0{}, (a, wn), (tab, e), sts, keys, n, Pos{i, id, p, b}, env) ==
      follow(f, False{}, False{}, (e - 2 : U32), a, wn, tab, sts, keys, n, Pos{i, id, p, b}, env) : Array<U32> & R.Dr}:
  +cur = {Pos{i, id, p, b} : Pos}
  +dst = (e - 2 : U32)
  +start = U32.is_lt(b, 128) && U32.is_le(2, e)
  +found = U32.is_lt(b, 128) && U32.is_eq(e, 1)
  -lhs = run(1n+f, R.DbRead{}, R.Dzb0{}, (a, wn), (tab, e), sts, keys, n, cur, env)
  -mid = follow(f, start, found, dst, a, wn, tab, sts, keys, n, cur, env)
  %Equal.sym(Array<U32> & R.Dr, lhs, mid, unfold(f, a, wn, tab, e, sts, keys, n, i, id, p, b, env)) :
    {_ == follow(f, False{}, False{}, dst, a, wn, tab, sts, keys, n, cur, env) : Array<U32> & R.Dr}
  %Equal.sym(Bool, start, False{}, adv) : {follow(f, _, found, dst, a, wn, tab, sts, keys, n, cur, env) ==
    follow(f, False{}, False{}, dst, a, wn, tab, sts, keys, n, cur, env) : Array<U32> & R.Dr}
  %Equal.sym(Bool, found, False{}, hit) : {follow(f, False{}, _, dst, a, wn, tab, sts, keys, n, cur, env) ==
    follow(f, False{}, False{}, dst, a, wn, tab, sts, keys, n, cur, env) : Array<U32> & R.Dr}
  {==}

def wide(+f: Nat, -a: Array<U32>, +wn: U32, -tab: Array<U32>, +e: U32, -sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +b: U32, +env: Env, +h: {U32.is_lt(b, 128) == False{} : Bool}) ->
    {run(1n+f, R.DbRead{}, R.Dzb0{}, (a, wn), (tab, e), sts, keys, n, Pos{i, id, p, b}, env) ==
      follow(f, False{}, False{}, (e - 2 : U32), a, wn, tab, sts, keys, n, Pos{i, id, p, b}, env) : Array<U32> & R.Dr}:
  miss(f, a, wn, tab, e, sts, keys, n, i, id, p, b, env, Str.wide.flag(b, U32.is_le(2, e), h), Str.wide.flag(b, U32.is_eq(e, 1), h))

def result(r: Array<U32> & U32, d: R.Dr) -> Array<U32> & R.Dr:
  (a, _) = r
  (a, d)

def hit.reduced(f: Nat, r: Array<U32> & U32, -tab: Array<U32>, -sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +b: U32, +env: Env) ->
    {run(f, R.DbHit{}, R.Dzb0{}, r, Array.get(U32, tab, 0), sts, keys, n, Pos{i, id, p, b}, env) ==
      result(r, Str.hit.result(f, p)) : Array<U32> & R.Dr}:
  match f r env:
    case 0n Tuple{_, _} Env{_, _, _, _, _, _, _, _}:
      {==}
    case 1n+_ Tuple{_, _} Env{_, _, _, _, _, _, _, _}:
      {==}

def take(+f: Nat, -a: Array<U32>, +wn: U32, -tab: Array<U32>, +e: U32, -sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +b: U32, +env: Env, +dst: U32,
    ascii: {U32.is_lt(b, 128) == True{} : Bool}, decoded: Read.Decoded(Table.Step{dst}, e)) ->
    {run(1n+f, R.DbRead{}, R.Dzb0{}, (a, wn), (tab, e), sts, keys, n, Pos{i, id, p, b}, env) ==
      follow(f, True{}, False{}, dst, a, wn, tab, sts, keys, n, Pos{i, id, p, b}, env) : Array<U32> & R.Dr}:
  (adv, (nohit, next)) = decoded
  +c = {Pos{i, id, p, b} : Pos}
  +slot = (e - 2 : U32)
  -want = follow(f, True{}, False{}, dst, a, wn, tab, sts, keys, n, c, env)
  -lhs = run(1n+f, R.DbRead{}, R.Dzb0{}, (a, wn), (tab, e), sts, keys, n, c, env)
  -mid = follow(f, U32.is_lt(b, 128) && U32.is_le(2, e), U32.is_lt(b, 128) && U32.is_eq(e, 1), slot, a, wn, tab, sts, keys, n, c, env)
  %Equal.sym(Array<U32> & R.Dr, lhs, mid, unfold(f, a, wn, tab, e, sts, keys, n, i, id, p, b, env)) : {_ == want : Array<U32> & R.Dr}
  %Equal.sym(Bool, U32.is_lt(b, 128), True{}, ascii) :
    {follow(f, _ && U32.is_le(2, e), _ && U32.is_eq(e, 1), slot, a, wn, tab, sts, keys, n, c, env) == want : Array<U32> & R.Dr}
  %Equal.sym(Bool, U32.is_le(2, e), True{}, adv) :
    {follow(f, _, U32.is_eq(e, 1), slot, a, wn, tab, sts, keys, n, c, env) == want : Array<U32> & R.Dr}
  %Equal.sym(Bool, U32.is_eq(e, 1), False{}, nohit) :
    {follow(f, True{}, _, slot, a, wn, tab, sts, keys, n, c, env) == want : Array<U32> & R.Dr}
  %Equal.sym(U32, slot, dst, next) : {follow(f, True{}, False{}, _, a, wn, tab, sts, keys, n, c, env) == want : Array<U32> & R.Dr}
  {==}

def learn.follow(+f: Nat, -a: Array<U32>, +wn: U32, -tab: Array<U32>, +dst: U32, -sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +b: U32, +env: Env) ->
    {follow(f, False{}, False{}, dst, a, wn, tab, sts, keys, n, Pos{i, id, p, b}, env) ==
      run(f, R.DbLearn{}, R.Dzb0{}, Array.get(U32, a, ((i + 1) >> 2n : U32)), Array.get(U32, tab, 0), sts, keys, n, Pos{i, id, p, b}, env) :
      Array<U32> & R.Dr}:
  Env{_, _, _, _, _, _, _, _} = env
  {==}

def hit.follow(+f: Nat, +t: T.Tree<U32>, +wn: U32, -tab: Array<U32>, +dst: U32, -sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +b: U32, +env: Env) ->
    {follow(f, False{}, True{}, dst, T.reify(U32, t), wn, tab, sts, keys, n, Pos{i, id, p, b}, env) ==
      (T.reify(U32, t), Str.hit.result(f, p)) : Array<U32> & R.Dr}:
  Env{_, _, _, _, _, _, _, _} = env
  +j = ((i + 1) >> 2n : U32)
  -a = T.reify(U32, t)
  %T.tree_get(U32, t, j) :
    {run(f, R.DbHit{}, R.Dzb0{}, _, Array.get(U32, tab, 0), sts, keys, n, Pos{i, id, p, b}, env) ==
      (a, Str.hit.result(f, p)) : Array<U32> & R.Dr}
  hit.reduced(f, (T.reify(U32, t), T.read(U32, t, j)), tab, sts, keys, n, i, id, p, b, env)

def hit(+f: Nat, +t: T.Tree<U32>, +wn: U32, -tab: Array<U32>, +e: U32, -sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +b: U32, +env: Env,
    ascii: {U32.is_lt(b, 128) == True{} : Bool}, decoded: Read.Decoded(Table.Accept{}, e)) ->
    {run(1n+f, R.DbRead{}, R.Dzb0{}, (T.reify(U32, t), wn), (tab, e), sts, keys, n, Pos{i, id, p, b}, env) ==
      (T.reify(U32, t), Str.hit.result(f, p)) : Array<U32> & R.Dr}:
  (adv, found) = decoded
  +cur = {Pos{i, id, p, b} : Pos}
  +slot = (e - 2 : U32)
  -a = T.reify(U32, t)
  -lhs = run(1n+f, R.DbRead{}, R.Dzb0{}, (a, wn), (tab, e), sts, keys, n, cur, env)
  -mid = follow(f, U32.is_lt(b, 128) && U32.is_le(2, e), U32.is_lt(b, 128) && U32.is_eq(e, 1), slot, a, wn, tab, sts, keys, n, cur, env)
  -want = {(a, Str.hit.result(f, p)) : Array<U32> & R.Dr}
  %Equal.sym(Array<U32> & R.Dr, lhs, mid, unfold(f, a, wn, tab, e, sts, keys, n, i, id, p, b, env)) : {_ == want : Array<U32> & R.Dr}
  %Equal.sym(Bool, U32.is_lt(b, 128), True{}, ascii) :
    {follow(f, _ && U32.is_le(2, e), _ && U32.is_eq(e, 1), slot, a, wn, tab, sts, keys, n, cur, env) == want : Array<U32> & R.Dr}
  %Equal.sym(Bool, U32.is_le(2, e), False{}, adv) :
    {follow(f, _, U32.is_eq(e, 1), slot, a, wn, tab, sts, keys, n, cur, env) == want : Array<U32> & R.Dr}
  %Equal.sym(Bool, U32.is_eq(e, 1), True{}, found) :
    {follow(f, False{}, _, slot, a, wn, tab, sts, keys, n, cur, env) == want : Array<U32> & R.Dr}
  hit.follow(f, t, wn, tab, slot, sts, keys, n, i, id, p, b, env)

def trace(+s: String, +key: R.Sk, e: Env) -> Bool:
  Env{prog, cfuel, wb, _, _, _, _, _} = e
  Trace.trace(s, key, prog, cfuel, wb)

def target(+key: R.Sk, +b: U32, e: Env) -> R.Sk:
  Env{prog, cfuel, wb, _, _, _, _, _} = e
  Learn.target(R.dfa.go(prog, cfuel, key, Some{Chr{b}}), wb, b)

def rejects(+key: R.Sk, +c: U32, env: Env) -> Data:
  Env{prog, fuel, _, _, _, _, _, _} = env
  {R.dt.hit(R.dfa.go(prog, fuel, key, Some{Chr{c}})) == False{} : Bool}

def Refined(edge: Table.Edge, +f: Nat, +t: T.Tree<U32>, +wn: U32, +tab: T.Tree<U32>, +sts: T.Tree<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +b: U32, +s: String, +e: U32, +env: Env,
    -got: Array<U32> & R.Dr) -> Type:
  match edge:
    case Table.Cold{}:
      {got == run(f, R.DbLearn{}, R.Dzb0{}, Array.get(U32, T.reify(U32, t), ((i + 1) >> 2n : U32)), Array.get(U32, T.reify(U32, tab), 0),
        T.reify(R.Sk, sts), keys, n, Pos{i, id, p, b}, env) : Array<U32> & R.Dr}
    case Table.Accept{}:
      {got == (T.reify(U32, t), Str.hit.result(f, p)) : Array<U32> & R.Dr} &
        {trace(SCon{Chr{b}, s}, T.read(R.Sk, sts, id), env) == True{} : Bool}
    case Table.Step{+dst}:
      {got == follow(f, True{}, False{}, dst, T.reify(U32, t), wn, T.reify(U32, tab), T.reify(R.Sk, sts), keys, n, Pos{i, id, p, b}, env) : Array<U32> & R.Dr} &
        {trace(SCon{Chr{b}, s}, T.read(R.Sk, sts, id), env) == trace(s, T.read(R.Sk, sts, dst), env) : Bool} &
        N.lt(U32.to_nat(dst), U32.to_nat(n)) &
        {T.read(R.Sk, sts, dst) == target(T.read(R.Sk, sts, id), b, env) : R.Sk} &
        rejects(T.read(R.Sk, sts, id), b, env)

def refine.at(edge: Table.Edge, +f: Nat, +t: T.Tree<U32>, +wn: U32, +tab: T.Tree<U32>, +sts: T.Tree<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +b: U32, +s: String, +e: U32,
    +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32, +len: U32,
    +ascii: {U32.is_lt(b, 128) == True{} : Bool}, decoded: Read.Decoded(edge, e),
    means: Table.Means(edge, sts, n, id, R.dfa.go(prog, cfuel, T.read(R.Sk, sts, id), Some{Chr{b}}), wb, b)) ->
    Refined(edge, f, t, wn, tab, sts, keys, n, i, id, p, b, s, e, Env{prog, cfuel, wb, am, sets, sk, cap, len},
      run(1n+f, R.DbRead{}, R.Dzb0{}, (T.reify(U32, t), wn), (T.reify(U32, tab), e), T.reify(R.Sk, sts), keys, n, Pos{i, id, p, b},
        Env{prog, cfuel, wb, am, sets, sk, cap, len})):
  match edge:
    case Table.Cold{}:
      (noadv, nohit) = decoded
      +env = {Env{prog, cfuel, wb, am, sets, sk, cap, len} : Env}
      +cur = {Pos{i, id, p, b} : Pos}
      -a = T.reify(U32, t)
      -cache = T.reify(U32, tab)
      -rows = T.reify(R.Sk, sts)
      -lhs = run(1n+f, R.DbRead{}, R.Dzb0{}, (a, wn), (cache, e), rows, keys, n, cur, env)
      -mid = follow(f, False{}, False{}, (e - 2 : U32), a, wn, cache, rows, keys, n, cur, env)
      -dst = run(f, R.DbLearn{}, R.Dzb0{}, Array.get(U32, a, ((i + 1) >> 2n : U32)), Array.get(U32, cache, 0), rows, keys, n, cur, env)
      Equal.trans(Array<U32> & R.Dr, lhs, mid, dst,
        miss(f, a, wn, cache, e, rows, keys, n, i, id, p, b, env,
          Refine.miss.flag(b, U32.is_le(2, e), ascii, noadv), Refine.miss.flag(b, U32.is_eq(e, 1), ascii, nohit)),
        learn.follow(f, a, wn, cache, (e - 2 : U32), rows, keys, n, i, id, p, b, env))
    case Table.Accept{}:
      (_, yes) = means
      (hit(f, t, wn, T.reify(U32, tab), e, T.reify(R.Sk, sts), keys, n, i, id, p, b, Env{prog, cfuel, wb, am, sets, sk, cap, len}, ascii, decoded),
        Trace.hit(s, b, T.read(R.Sk, sts, id), prog, cfuel, wb, yes))
    case Table.Step{+dst}:
      (_, (+no, (+lo, +key))) = means
      (take(f, T.reify(U32, t), wn, T.reify(U32, tab), e, T.reify(R.Sk, sts), keys, n, i, id, p, b,
        Env{prog, cfuel, wb, am, sets, sk, cap, len}, dst, ascii, decoded),
        (Trace.step(s, b, T.read(R.Sk, sts, id), sts, n, dst, prog, cfuel, wb, no, (lo, key)), (Cache.slot.old(dst, n, lo), (key, no))))

def decoded(+f: Nat, +t: T.Tree<U32>, +wn: U32, +tab: T.Tree<U32>, +sts: T.Tree<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +b: U32, +s: String, +e: U32,
    +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32, +len: U32,
    ascii: {U32.is_lt(b, 128) == True{} : Bool},
    entry: Read.DecodedEntry(sts, n, id, R.dfa.go(prog, cfuel, T.read(R.Sk, sts, id), Some{Chr{b}}), wb, b, e)) ->
    &edge: Table.Edge -> Refined(edge, f, t, wn, tab, sts, keys, n, i, id, p, b, s, e, Env{prog, cfuel, wb, am, sets, sk, cap, len},
      run(1n+f, R.DbRead{}, R.Dzb0{}, (T.reify(U32, t), wn), (T.reify(U32, tab), e), T.reify(R.Sk, sts), keys, n, Pos{i, id, p, b},
        Env{prog, cfuel, wb, am, sets, sk, cap, len})):
  (+edge, (means, word)) = entry
  (edge, refine.at(edge, f, t, wn, tab, sts, keys, n, i, id, p, b, s, e, prog, cfuel, wb, am, sets, sk, cap, len, ascii, word, means))

# A real primed ASCII round either learns a cold entry, accepts at its saved
# restart, or advances to the exact key of the next uncached trace step.
def refine(+f: Nat, +t: T.Tree<U32>, +tab: T.Tree<U32>, +sts: T.Tree<R.Sk>, +dep: Nat,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +i: U32, +id: U32, +p: U32, +b: U32, +s: String,
    +prog: R.Trie<R.Inst>, +cfuel: Nat, +wb: Bool, +am: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32, +len: U32,
    +limit: Nat, eq_limit: {limit == L.pow2(32n) : Nat}, room: N.lt(Nat.add(U32.to_nat(n), 2n), limit),
    row: N.lt(U32.to_nat(id), L.pow2(dep)), +ascii: {U32.is_lt(b, 128) == True{} : Bool}, table: Table.Table(sts, tab, dep, n, prog, cfuel, wb)) ->
    &edge: Table.Edge -> Refined(edge, f, t, T.read(U32, t, ((i + 1) >> 2n : U32)), tab, sts, keys, n, i, id, p, b, s, T.read(U32, tab, Col.offset(id, b)),
      Env{prog, cfuel, wb, am, sets, sk, cap, len},
      run(1n+f, R.DbRead{}, R.Dzb0{}, Array.get(U32, T.reify(U32, t), ((i + 1) >> 2n : U32)), Array.get(U32, T.reify(U32, tab), Col.offset(id, b)),
        T.reify(R.Sk, sts), keys, n, Pos{i, id, p, b}, Env{prog, cfuel, wb, am, sets, sk, cap, len})):
  +pos = ((i + 1) >> 2n : U32)
  +idx = Col.offset(id, b)
  +wn = T.read(U32, t, pos)
  +e = T.read(U32, tab, idx)
  +env = {Env{prog, cfuel, wb, am, sets, sk, cap, len} : Env}
  %T.tree_get(U32, t, pos) :
    &edge: Table.Edge -> Refined(edge, f, t, wn, tab, sts, keys, n, i, id, p, b, s, e, env,
      run(1n+f, R.DbRead{}, R.Dzb0{}, _, Array.get(U32, T.reify(U32, tab), idx),
        T.reify(R.Sk, sts), keys, n, Pos{i, id, p, b}, env))
  %T.tree_get(U32, tab, idx) :
    &edge: Table.Edge -> Refined(edge, f, t, wn, tab, sts, keys, n, i, id, p, b, s, e, env,
      run(1n+f, R.DbRead{}, R.Dzb0{}, (T.reify(U32, t), wn), _, T.reify(R.Sk, sts), keys, n, Pos{i, id, p, b}, env))
  +dt = R.dfa.go(prog, cfuel, T.read(R.Sk, sts, id), Some{Chr{b}})
  decoded(f, t, wn, tab, sts, keys, n, i, id, p, b, s, e, prog, cfuel, wb, am, sets, sk, cap, len, ascii,
    Read.decode(sts, n, id, dt, wb, b, e, limit, eq_limit, room, table(id, b, row, Word.lt.nat(b, 128, ascii))))
