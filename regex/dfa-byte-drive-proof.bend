import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-idle-proof.bend as Idle
import ./dfa-byte-fuel-proof.bend as Fuel
import ./dfa-byte-learn-proof.bend as Learn
import ./dfa-byte-read-proof.bend as Byte
import ./dfa-table-proof.bend as Table
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./dfa-byte-skip-proof.bend as Skip
import ./dfa-loop-state-proof.bend as State
import ./dfa-column-proof.bend as Col
import ./dfa-str-loop-proof.bend as Str
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

# The extra carried words are machine state, not logical cursor state. Only
# a primed read relies on the next input word and the indexed transition word.
type Round is Data:
  Round{mode: R.Db, pos: Byte.Pos, wn: U32, entry: U32}

def run(+f: Nat, src: Input.Source, round: Round, cache: Str.Cache, e: Byte.Env) -> Array<U32> & R.Dr:
  Round{mode, pos, wn, entry} = round
  Str.Cache{_, states, tab, keys, n} = cache
  Byte.run(f, mode, R.Dzb0{}, (Skip.buffer(src), wn), (T.reify(U32, tab), entry), T.reify(R.Sk, states), keys, n, pos, e)

def read(+t: T.Tree<U32>, tab: T.Tree<U32>, pos: Byte.Pos) -> Round:
  Byte.Pos{+i, +id, +p, _} = pos
  +b = Packed.peek(t, i)
  Round{R.DbRead{}, Byte.Pos{i, id, p, b}, T.read(U32, t, ((i + 1) >> 2n : U32)), T.read(U32, tab, Col.offset(id, b))}

def table(cache: Str.Cache) -> T.Tree<U32>:
  Str.Cache{_, _, tab, _, _} = cache
  tab

def prime.budget(+remaining: Nat, +f: Nat, enough: N.le(Fuel.cost(remaining, Fuel.overhead(R.DbPrime{})), 1n+f)) ->
    N.le(Fuel.cost(remaining, Fuel.overhead(R.DbRead{})), f):
  Fuel.stay(remaining, 4n, 3n, f, {==}, enough)

# Priming from the real byte word establishes exactly the two observations
# the subsequent DbRead consumes, without changing the cursor or restart.
def prime(+f: Nat, src: Input.Source, pos: Byte.Pos, cache: Str.Cache, +e: Byte.Env, +entry: U32) ->
    {run(1n+f, src, Round{R.DbPrime{}, pos, T.read(U32, Idle.tree(Input.source.whole(src)), (Learn.index(pos) >> 2n : U32)), entry}, cache, e) ==
      run(f, src, read(Idle.tree(Input.source.whole(src)), table(cache), pos), cache, e) : Array<U32> & R.Dr}:
  Input.Source{+whole, +len, +limit} = src
  Byte.Pos{+i, +id, +p, +old} = pos
  Str.Cache{+log, +states, +tab, +keys, +n} = cache
  +src0 = {Input.Source{whole, len, limit} : Input.Source}
  +cache0 = {Str.Cache{log, states, tab, keys, n} : Str.Cache}
  +t = Idle.tree(whole)
  +b = Packed.peek(t, i)
  +at = (i >> 2n : U32)
  +nx = ((i + 1) >> 2n : U32)
  +idx = Col.offset(id, b)
  -buf = T.reify(U32, t)
  -tr = T.reify(U32, tab)
  -rows = T.reify(R.Sk, states)
  +cur = {Byte.Pos{i, id, p, old} : Byte.Pos}
  +next = {Byte.Pos{i, id, p, b} : Byte.Pos}
  -goal = run(f, src0, read(t, tab, cur), cache0, e)
  %Equal.sym(Array<U32> & U32, (buf, T.read(U32, t, at)), Array.get(U32, buf, at), T.tree_get(U32, t, at)) :
    {Byte.run(1n+f, R.DbPrime{}, R.Dzb0{}, _, (tr, entry), rows, keys, n, cur, e) == goal : Array<U32> & R.Dr}
  -start = Byte.run(1n+f, R.DbPrime{}, R.Dzb0{}, Array.get(U32, buf, at), (tr, entry), rows, keys, n, cur, e)
  -mid = Byte.run(f, R.DbRead{}, R.Dzb0{}, Array.get(U32, buf, nx), Array.get(U32, tr, idx), rows, keys, n, next, e)
  %Equal.sym(Array<U32> & R.Dr, start, mid, Byte.prime(f, t, tr, rows, keys, n, i, id, p, old, e, entry)) : {_ == goal : Array<U32> & R.Dr}
  %T.tree_get(U32, t, nx) : {Byte.run(f, R.DbRead{}, R.Dzb0{}, _, Array.get(U32, tr, idx), rows, keys, n, next, e) == goal : Array<U32> & R.Dr}
  %T.tree_get(U32, tab, idx) : {Byte.run(f, R.DbRead{}, R.Dzb0{}, (buf, T.read(U32, t, nx)), _, rows, keys, n, next, e) == goal : Array<U32> & R.Dr}
  {==}

def Edge(+f: Nat, +src: Input.Source, +pos: Byte.Pos, +cache: Str.Cache, +s: String, +e: Byte.Env,
    -out: Array<U32> & R.Dr) -> Type:
  Byte.Pos{+i, +id, +p, _} = pos
  Str.Cache{_, +states, +tab, +keys, +n} = cache
  +t = Idle.tree(Input.source.whole(src))
  +b = Packed.peek(t, i)
  (&edge: Table.Edge -> Byte.Refined(edge, f, t, T.read(U32, t, ((i + 1) >> 2n : U32)), tab, states, keys, n, i, id, p,
    b, s, T.read(U32, tab, Col.offset(id, b)), e, out))

def CacheTable(+d: Nat, cache: Str.Cache, e: Byte.Env) -> Type:
  Str.Cache{_, states, tab, _, n} = cache
  Byte.Env{prog, fuel, wb, _, _, _, _, _} = e
  Table.Table(states, tab, d, n, prog, fuel, wb)

def cache.count(cache: Str.Cache) -> U32:
  Str.Cache{_, _, _, _, n} = cache
  n

def row(pos: Byte.Pos) -> U32:
  Byte.Pos{_, id, _, _} = pos
  id

def read.warm(+f: Nat, src: Input.Source, pos: Byte.Pos, cache: Str.Cache, e: Byte.Env, +s: String, +d: Nat,
    +wordLimit: Nat, eqLimit: {wordLimit == L.pow2(32n) : Nat}, room: N.lt(Nat.add(U32.to_nat(cache.count(cache)), 2n), wordLimit),
    live: N.lt(U32.to_nat(row(pos)), L.pow2(d)),
    ascii: {U32.is_lt(Packed.peek(Idle.tree(Input.source.whole(src)), Learn.index(pos)), 128) == True{} : Bool},
    cert: CacheTable(d, cache, e)) ->
    Edge(f, src, pos, cache, s, e, run(1n+f, src, read(Idle.tree(Input.source.whole(src)), table(cache), pos), cache, e)):
  Input.Source{+whole, +len, +limit} = src
  Byte.Pos{+i, +id, +p, +old} = pos
  Str.Cache{+log, +states, +tab, +keys, +n} = cache
  Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +lenb} = e
  +ss = {Input.Source{whole, len, limit} : Input.Source}
  +cur = {Byte.Pos{i, id, p, old} : Byte.Pos}
  +cc = {Str.Cache{log, states, tab, keys, n} : Str.Cache}
  +ee = {Byte.Env{prog, fuel, wb, m, sets, sk, cap, lenb} : Byte.Env}
  +t = Idle.tree(whole)
  +b = Packed.peek(t, i)
  +nx = ((i + 1) >> 2n : U32)
  +idx = Col.offset(id, b)
  +pr = {Byte.Pos{i, id, p, b} : Byte.Pos}
  -a = T.reify(U32, t)
  -v = T.reify(U32, tab)
  -rows = T.reify(R.Sk, states)
  %Equal.sym(Array<U32> & U32, (a, T.read(U32, t, nx)), Array.get(U32, a, nx), T.tree_get(U32, t, nx)) :
    Edge(f, ss, cur, cc, s, ee, Byte.run(1n+f, R.DbRead{}, R.Dzb0{}, _, (v, T.read(U32, tab, idx)), rows, keys, n, pr, ee))
  %Equal.sym(Array<U32> & U32, (v, T.read(U32, tab, idx)), Array.get(U32, v, idx), T.tree_get(U32, tab, idx)) :
    Edge(f, ss, cur, cc, s, ee, Byte.run(1n+f, R.DbRead{}, R.Dzb0{}, Array.get(U32, a, nx), _, rows, keys, n, pr, ee))
  Byte.refine(f, t, tab, states, d, keys, n, i, id, p, b, s, prog, fuel, wb, m, sets, sk, cap, lenb,
    wordLimit, eqLimit, room, live, ascii, cert)

def cold(+t: T.Tree<U32>, tab: T.Tree<U32>, pos: Byte.Pos) -> Round:
  Byte.Pos{+i, +id, +p, _} = pos
  Round{R.DbLearn{}, Byte.Pos{i, id, p, Packed.peek(t, i)}, T.read(U32, t, ((i + 1) >> 2n : U32)), T.read(U32, tab, 0)}

def cold.budget(+n: Nat, +f: Nat, enough: N.le(Fuel.cost(n, Fuel.overhead(R.DbRead{})), 1n+f)) ->
    N.le(Fuel.cost(n, Fuel.overhead(R.DbLearn{})), f):
  Fuel.stay(n, 3n, 2n, f, {==}, enough)

def read.wide(+f: Nat, src: Input.Source, pos: Byte.Pos, cache: Str.Cache, +e: Byte.Env,
    wide: {U32.is_lt(Packed.peek(Idle.tree(Input.source.whole(src)), Learn.index(pos)), 128) == False{} : Bool}) ->
    {run(1n+f, src, read(Idle.tree(Input.source.whole(src)), table(cache), pos), cache, e) ==
      run(f, src, cold(Idle.tree(Input.source.whole(src)), table(cache), pos), cache, e) : Array<U32> & R.Dr}:
  Input.Source{+whole, _, _} = src
  Byte.Pos{+i, +id, +p, _} = pos
  Str.Cache{_, +states, +tab, +keys, +n} = cache
  +t = Idle.tree(whole)
  +b = Packed.peek(t, i)
  +cur = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +nx = ((i + 1) >> 2n : U32)
  +wn = T.read(U32, t, nx)
  +tr = T.read(U32, tab, Col.offset(id, b))
  +unused = (tr - 2 : U32)
  -a = T.reify(U32, t)
  -v = T.reify(U32, tab)
  -rows = T.reify(R.Sk, states)
  -lhs = Byte.run(1n+f, R.DbRead{}, R.Dzb0{}, (a, wn), (v, tr), rows, keys, n, cur, e)
  -next = Byte.follow(f, False{}, False{}, unused, a, wn, v, rows, keys, n, cur, e)
  -rhs = Byte.run(f, R.DbLearn{}, R.Dzb0{}, (a, wn), (v, T.read(U32, tab, 0)), rows, keys, n, cur, e)
  %Equal.sym(Array<U32> & R.Dr, lhs, next, Byte.wide(f, a, wn, v, tr, rows, keys, n, i, id, p, b, e, wide)) :
    {_ == rhs : Array<U32> & R.Dr}
  %Equal.sym(Array<U32> & U32, (a, wn), Array.get(U32, a, nx), T.tree_get(U32, t, nx)) :
    {next == Byte.run(f, R.DbLearn{}, R.Dzb0{}, _, (v, T.read(U32, tab, 0)), rows, keys, n, cur, e) : Array<U32> & R.Dr}
  %Equal.sym(Array<U32> & U32, (v, T.read(U32, tab, 0)), Array.get(U32, v, 0), T.tree_get(U32, tab, 0)) :
    {next == Byte.run(f, R.DbLearn{}, R.Dzb0{}, Array.get(U32, a, nx), _, rows, keys, n, cur, e) : Array<U32> & R.Dr}
  Byte.learn.follow(f, a, wn, v, unused, rows, keys, n, i, id, p, b, e)

def cold.arrays(+f: Nat, src: Input.Source, pos: Byte.Pos, cache: Str.Cache, e: Byte.Env) -> Array<U32> & R.Dr:
  Input.Source{+whole, _, _} = src
  Byte.Pos{+i, +id, +p, _} = pos
  Str.Cache{_, states, tab, keys, n} = cache
  +t = Idle.tree(whole)
  Byte.run(f, R.DbLearn{}, R.Dzb0{}, Array.get(U32, T.reify(U32, t), ((i + 1) >> 2n : U32)), Array.get(U32, T.reify(U32, tab), 0),
    T.reify(R.Sk, states), keys, n, Byte.Pos{i, id, p, Packed.peek(t, i)}, e)

def cold.followed(+f: Nat, src: Input.Source, pos: Byte.Pos, cache: Str.Cache, +e: Byte.Env) ->
    {run(f, src, cold(Idle.tree(Input.source.whole(src)), table(cache), pos), cache, e) ==
      cold.arrays(f, src, pos, cache, e) : Array<U32> & R.Dr}:
  Input.Source{+whole, +len, +limit} = src
  Byte.Pos{+i, +id, +p, +old} = pos
  Str.Cache{+log, +states, +tab, +keys, +n} = cache
  +ss = {Input.Source{whole, len, limit} : Input.Source}
  +cur = {Byte.Pos{i, id, p, old} : Byte.Pos}
  +cc = {Str.Cache{log, states, tab, keys, n} : Str.Cache}
  +t = Idle.tree(whole)
  +b = Packed.peek(t, i)
  +nx = ((i + 1) >> 2n : U32)
  -a = T.reify(U32, t)
  -v = T.reify(U32, tab)
  -rows = T.reify(R.Sk, states)
  -lhs = run(f, ss, cold(t, tab, cur), cc, e)
  %T.tree_get(U32, t, nx) : {lhs == Byte.run(f, R.DbLearn{}, R.Dzb0{}, _, Array.get(U32, v, 0), rows, keys, n, Byte.Pos{i, id, p, b}, e) : Array<U32> & R.Dr}
  %T.tree_get(U32, tab, 0) : {lhs == Byte.run(f, R.DbLearn{}, R.Dzb0{}, (a, T.read(U32, t, nx)), _, rows, keys, n, Byte.Pos{i, id, p, b}, e) : Array<U32> & R.Dr}
  {==}

# A cached step has already made both reads for its next round.
def warm.next(+t: T.Tree<U32>, tab: T.Tree<U32>, +dst: U32, pos: Byte.Pos, e: Byte.Env) -> Round:
  Byte.Pos{+i, _, +p, _} = pos
  Byte.Env{_, _, _, +m, _, +sk, _, +len} = e
  +j = (i + 1 : U32)
  +b = Packed.peek(t, j)
  +next = R.dfa.mode(dst, j, len, sk && Bool.not(R.asc.has(b, m)), R.DbRead{})
  +saved = Bool.pick(U32, U32.is_le(dst, 2), j, p)
  Round{next, Byte.Pos{j, dst, saved, b}, T.read(U32, t, ((j + 1) >> 2n : U32)), T.read(U32, tab, Col.offset(dst, b))}

def cache.rows(cache: Str.Cache) -> T.Tree<R.Sk>:
  Str.Cache{_, a, _, _, _} = cache
  a

def cache.keys(cache: Str.Cache) -> R.Trie<List<&2, R.Ix>>:
  Str.Cache{_, _, _, keys, _} = cache
  keys

def warm.followed(+f: Nat, src: Input.Source, +dst: U32, pos: Byte.Pos, cache: Str.Cache, e: Byte.Env) ->
    {Byte.follow(f, True{}, False{}, dst, Skip.buffer(src), T.read(U32, Idle.tree(Input.source.whole(src)), ((Learn.index(pos) + 1) >> 2n : U32)),
      T.reify(U32, table(cache)), T.reify(R.Sk, cache.rows(cache)), cache.keys(cache), cache.count(cache), pos, e) ==
      run(f, src, warm.next(Idle.tree(Input.source.whole(src)), table(cache), dst, pos, e), cache, e) : Array<U32> & R.Dr}:
  Input.Source{+whole, +len, +limit} = src
  Byte.Pos{+i, +id, +p, +b} = pos
  Str.Cache{+log, +states, +tab, +keys, +n} = cache
  Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +lenb} = e
  +ss = {Input.Source{whole, len, limit} : Input.Source}
  +cur = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +cc = {Str.Cache{log, states, tab, keys, n} : Str.Cache}
  +ee = {Byte.Env{prog, fuel, wb, m, sets, sk, cap, lenb} : Byte.Env}
  +t = Idle.tree(whole)
  +j = (i + 1 : U32)
  +b2 = Packed.peek(t, j)
  +pos2 = {Byte.Pos{j, dst, Bool.pick(U32, U32.is_le(dst, 2), j, p), b2} : Byte.Pos}
  +mode = R.dfa.mode(dst, j, lenb, sk && Bool.not(R.asc.has(b2, m)), R.DbRead{})
  +j2 = ((j + 1) >> 2n : U32)
  +idx = Col.offset(dst, b2)
  -a = T.reify(U32, t)
  -v = T.reify(U32, tab)
  -rows = T.reify(R.Sk, states)
  -goal = run(f, ss, warm.next(t, tab, dst, cur, ee), cc, ee)
  %T.tree_get(U32, t, j2) :
    {Byte.run(f, mode, R.Dzb0{}, _, Array.get(U32, v, idx), rows, keys, n, pos2, ee) == goal : Array<U32> & R.Dr}
  %T.tree_get(U32, tab, idx) :
    {Byte.run(f, mode, R.Dzb0{}, (a, T.read(U32, t, j2)), _, rows, keys, n, pos2, ee) == goal : Array<U32> & R.Dr}
  {==}

def learned.next(+t: T.Tree<U32>, +hit: Bool, +width: U32, +dst: U32, pos: Byte.Pos, e: Byte.Env) -> Round:
  Byte.Pos{+i, _, +p, +b} = pos
  Byte.Env{_, _, _, _, _, +sk, _, +len} = e
  +j = (i + width : U32)
  +mode = Bool.pick(R.Db, hit, R.DbHit{}, R.dfa.mode(dst, j, len, sk, R.DbPrime{}))
  +saved = Bool.pick(U32, U32.is_ne(dst, R.seed.id()) && U32.is_le(dst, 2), j, p)
  Round{mode, Byte.Pos{j, dst, saved, b}, T.read(U32, t, (j >> 2n : U32)), 0}

def learn.followed(+f: Nat, src: Input.Source, +hit: Bool, +width: U32, +dst: U32, pos: Byte.Pos, cache: Str.Cache, e: Byte.Env) ->
    {Learn.next(f, width, hit, dst, Skip.buffer(src), T.reify(U32, table(cache)), T.reify(R.Sk, cache.rows(cache)),
      cache.keys(cache), cache.count(cache), pos, e) ==
      run(f, src, learned.next(Idle.tree(Input.source.whole(src)), hit, width, dst, pos, e), cache, e) : Array<U32> & R.Dr}:
  Input.Source{+whole, +len, +limit} = src
  Byte.Pos{+i, +id, +p, +b} = pos
  Str.Cache{+log, +states, +tab, +keys, +n} = cache
  Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +lenb} = e
  +ss = {Input.Source{whole, len, limit} : Input.Source}
  +cur = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +cc = {Str.Cache{log, states, tab, keys, n} : Str.Cache}
  +ee = {Byte.Env{prog, fuel, wb, m, sets, sk, cap, lenb} : Byte.Env}
  +t = Idle.tree(whole)
  +j = (i + width : U32)
  +saved = Bool.pick(U32, U32.is_ne(dst, R.seed.id()) && U32.is_le(dst, 2), j, p)
  +mode = Bool.pick(R.Db, hit, R.DbHit{}, R.dfa.mode(dst, j, lenb, sk, R.DbPrime{}))
  %T.tree_get(U32, t, (j >> 2n : U32)) :
    {Byte.run(f, mode, R.Dzb0{}, _, (T.reify(U32, tab), 0), T.reify(R.Sk, states), keys, n, Byte.Pos{j, dst, saved, b}, ee) ==
      run(f, ss, learned.next(t, hit, width, dst, cur, ee), cc, ee) : Array<U32> & R.Dr}
  {==}

def CacheReady(+d: Nat, cache: Str.Cache, e: Byte.Env) -> Data:
  Str.Cache{log, states, tab, keys, n} = cache
  Byte.Env{prog, fuel, wb, _, _, _, cap, _} = e
  State.Ready(log, states, tab, d, n, cap, keys, prog, fuel, wb)

def capacity(e: Byte.Env) -> U32:
  Byte.Env{_, _, _, _, _, _, cap, _} = e
  cap

def warm.certified(+f: Nat, +src: Input.Source, +pos: Byte.Pos, cache: Str.Cache, e: Byte.Env, +s: String, +d: Nat,
    +wordLimit: Nat, eqLimit: {wordLimit == L.pow2(32n) : Nat}, capRoom: N.lt(Nat.add(U32.to_nat(capacity(e)), 2n), wordLimit),
    capFit: N.le(U32.to_nat(capacity(e)), L.pow2(d)), live: N.lt(U32.to_nat(row(pos)), U32.to_nat(cache.count(cache))),
    ascii: {U32.is_lt(Packed.peek(Idle.tree(Input.source.whole(src)), Learn.index(pos)), 128) == True{} : Bool},
    +state: CacheReady(d, cache, e)) ->
    Edge(f, src, pos, cache, s, e, run(1n+f, src, read(Idle.tree(Input.source.whole(src)), table(cache), pos), cache, e)):
  Str.Cache{+log, +states, +tab, +keys, +n} = cache
  Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +len} = e
  +c = {Str.Cache{log, states, tab, keys, n} : Str.Cache}
  +env = {Byte.Env{prog, fuel, wb, m, sets, sk, cap, len} : Byte.Env}
  +count = Str.cache.upper(log, states, tab, d, n, cap, keys, prog, fuel, wb, state)
  +room = N.lt_of_le_of_lt(Nat.add(U32.to_nat(n), 2n), Nat.add(U32.to_nat(cap), 2n), wordLimit,
    N.add_le_add_right(U32.to_nat(n), U32.to_nat(cap), 2n, count), capRoom)
  +rowFit = N.lt_of_lt_of_le(U32.to_nat(row(pos)), U32.to_nat(n), L.pow2(d), live,
    N.le_trans(U32.to_nat(n), U32.to_nat(cap), L.pow2(d), count, capFit))
  read.warm(f, src, pos, c, env, s, d, wordLimit, eqLimit, room, rowFit, ascii,
    Str.cache.table(log, states, tab, d, n, cap, keys, prog, fuel, wb, state))

def Learned(+f: Nat, +src: Input.Source, pos: Byte.Pos, cache: Str.Cache, e: Byte.Env, +d: Nat, +c: U32, +w: U32,
    -out: Array<U32> & R.Dr) -> Type:
  Byte.Pos{+i, +id, +p, _} = pos
  Str.Cache{+log, +states, +tab, +keys, +n} = cache
  Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +len} = e
  +t = Idle.tree(Input.source.whole(src))
  +ik = Learn.intern(states, keys, n, cap, id, c, prog, fuel, wb)
  Learn.Next(f, log, t, states, tab, d, n, Byte.Pos{i, id, p, Packed.peek(t, i)}, Byte.Env{prog, fuel, wb, m, sets, sk, cap, len}, c, w, ik, out)

def cold.certified(+f: Nat, src: Input.Source, pos: Byte.Pos, cache: Str.Cache, e: Byte.Env, +c: U32, +w: U32, +d: Nat,
    dep: N.lt(d, 32n), tableDep: N.lt(Nat.add(d, 7n), 32n), fit: N.le(U32.to_nat(capacity(e)), L.pow2(d)),
    live: N.lt(U32.to_nat(row(pos)), U32.to_nat(cache.count(cache))),
    rd: {R.dec(Skip.buffer(src), Learn.length(e), Learn.index(pos)) == (Skip.buffer(src), R.Dc{c, w}) : Array<U32> & R.Dc},
    state: CacheReady(d, cache, e)) ->
    Learned(f, src, pos, cache, e, d, c, w, run(2n+f, src, cold(Idle.tree(Input.source.whole(src)), table(cache), pos), cache, e)):
  Input.Source{+whole, _, _} = src
  Byte.Pos{+i, +id, +p, _} = pos
  Str.Cache{+log, +states, +tab, +keys, +n} = cache
  Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +len} = e
  +t = Idle.tree(whole)
  +b = Packed.peek(t, i)
  +wn = T.read(U32, t, ((i + 1) >> 2n : U32))
  Learn.refine(f, log, t, states, tab, d, n, keys, i, id, p, b, len, prog, fuel, wb, m, sets, sk, cap,
    wn, T.read(U32, tab, 0), c, w, rd, dep, tableDep, fit, live, state)
