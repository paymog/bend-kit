import Base
import ./regex.bend as R
import ./dfa-byte-read-proof.bend as Byte
import ./dfa-column-proof.bend as Col
import ./dfa-learn-proof.bend as Learn
import ./dfa-loop-state-proof.bend as State
import ./dfa-table-certificate.bend as Cert
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The take round owns the input in DzbL, not the dummy array in ra.
# Its successor uses the decoded scalar width even when the cache fills.
def next(+f: Nat, +w: U32, +hit: Bool, +dst: U32, a: Array<U32>, tab: Array<U32>, sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, n: U32, pos: Byte.Pos, env: Byte.Env) -> Array<U32> & R.Dr:
  Byte.Pos{+i, _, p, b} = pos
  Byte.Env{prog, cfuel, wb, asc, sets, +sk, +cap, +len} = env
  +j = (i + w : U32)
  +mode = Bool.pick(R.Db, hit, R.DbHit{}, R.dfa.mode(dst, j, len, sk, R.DbPrime{}))
  +restart = Bool.pick(U32, U32.is_ne(dst, R.seed.id()) && U32.is_le(dst, 2), j, p)
  R.dfab(f, mode, R.Dzb0{}, Array.get(U32, a, (j >> 2n : U32)), (tab, 0), sts, keys, n, len, j, dst, restart,
    b, prog, cfuel, wb, asc, sets, sk, cap)

def pending(+f: Nat, got: R.Dlb, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, pos: Byte.Pos, env: Byte.Env) -> Array<U32> & R.Dr:
  Byte.run(1n+f, R.DbTake{}, R.DzbL{got}, (Array.new(U32, 0n, 0), 0), (Array.new(U32, 0n, 0), 0),
    Array.new(R.Sk, 0n, R.dk.key(0, Nil{})), keys, n, pos, env)

def take(+f: Nat, -a: Array<U32>, -tab: Array<U32>, -sts: Array<R.Sk>, +w: U32, +hit: Bool, +dst: U32,
    +oldkeys: R.Trie<List<&2, R.Ix>>, +oldn: U32, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, pos: Byte.Pos, env: Byte.Env) ->
    {pending(f, R.Dlb{a, w, R.Dl{tab, sts, keys, n, dst, hit}}, oldkeys, oldn, pos, env) ==
      next(f, w, hit, dst, a, tab, sts, keys, n, pos, env) : Array<U32> & R.Dr}:
  Byte.Pos{_, _, _, _} = pos
  Byte.Env{_, _, _, _, _, _, _, _} = env
  {==}

def index(pos: Byte.Pos) -> U32:
  Byte.Pos{i, _, _, _} = pos
  i

def length(env: Byte.Env) -> U32:
  Byte.Env{_, _, _, _, _, _, _, len} = env
  len

def run.learn(+states: T.Tree<R.Sk>, tab: T.Tree<U32>, keys: R.Trie<List<&2, R.Ix>>, n: U32, pos: Byte.Pos, env: Byte.Env, c: U32) -> R.Dl:
  Byte.Pos{_, +id, _, _} = pos
  Byte.Env{prog, fuel, wb, _, _, _, cap, _} = env
  R.dfa.learn(Array.get(R.Sk, T.reify(R.Sk, states), id), T.reify(U32, tab), keys, n, id, c, prog, fuel, wb, cap)

def learned(+f: Nat, +t: T.Tree<U32>, +states: T.Tree<R.Sk>, +tab: T.Tree<U32>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    pos: Byte.Pos, env: Byte.Env, +wn: U32, +e: U32, +c: U32, +w: U32,
    rd: {R.dec(T.reify(U32, t), length(env), index(pos)) == (T.reify(U32, t), R.Dc{c, w}) : Array<U32> & R.Dc}) ->
    {Byte.run(2n+f, R.DbLearn{}, R.Dzb0{}, (T.reify(U32, t), wn), (T.reify(U32, tab), e), T.reify(R.Sk, states), keys, n, pos, env) ==
      pending(f, R.Dlb{T.reify(U32, t), w, run.learn(states, tab, keys, n, pos, env, c)}, keys, n, pos, env) : Array<U32> & R.Dr}:
  Byte.Pos{+i, +id, +p, +b} = pos
  Byte.Env{+prog, +fuel, +wb, +asc, +sets, +sk, +cap, +len} = env
  +pos0 = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +env0 = {Byte.Env{prog, fuel, wb, asc, sets, sk, cap, len} : Byte.Env}
  -a = T.reify(U32, t)
  -s = Array.get(R.Sk, T.reify(R.Sk, states), id)
  -v = T.reify(U32, tab)
  %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, i), (a, R.Dc{c, w}), rd) :
    {pending(f, R.dfab.learn(_, s, v, keys, n, id, prog, fuel, wb, cap), keys, n, pos0, env0) ==
      pending(f, R.Dlb{a, w, R.dfa.learn(s, v, keys, n, id, c, prog, fuel, wb, cap)}, keys, n, pos0, env0) : Array<U32> & R.Dr}
  {==}

def Next(+f: Nat, +log: Cert.History, +t: T.Tree<U32>, +states: T.Tree<R.Sk>, +tab: T.Tree<U32>, +depth: Nat, +n: U32,
    pos: Byte.Pos, env: Byte.Env, +c: U32, +w: U32, +ik: R.Ik, -got: Array<U32> & R.Dr) -> Type:
  Byte.Pos{+i, +id, +p, +b} = pos
  Byte.Env{+prog, +fuel, +wb, +asc, +sets, +sk, +cap, +len} = env
  +dst = R.ik.id(ik)
  +m = R.ik.n(ik)
  +keys = R.ik.keys(ik)
  +dt = Cert.step(states, id, c, prog, fuel)
  +tab2 = Cert.after(states, tab, id, c, dst, prog, fuel)
  (&out: T.Tree<R.Sk> ->
    {got == next(f, w, R.dt.hit(dt), dst, T.reify(U32, t), T.reify(U32, tab2), T.reify(R.Sk, out), keys, m,
      Byte.Pos{i, id, p, b}, Byte.Env{prog, fuel, wb, asc, sets, sk, cap, len}) : Array<U32> & R.Dr} &
    Learn.LiveCell(U32.is_ne(dst, R.seed.id()), out, U32.to_nat(m), Learn.target(dt, wb, c), dst) &
    State.Ready(Cert.Learned{log, states, tab, n, id, c, dst}, out, tab2, depth, m, cap, keys, prog, fuel, wb))

def certify(+f: Nat, +log: Cert.History, +t: T.Tree<U32>, +states: T.Tree<R.Sk>, +tab: T.Tree<U32>, +depth: Nat, +n: U32,
    +keys: R.Trie<List<&2, R.Ix>>, +i: U32, +id: U32, +p: U32, +b: U32, +len: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +asc: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32,
    +c: U32, +w: U32, +ik: R.Ik, -got: R.Dl,
    stamped: State.After(log, states, tab, depth, n, cap, id, c, prog, fuel, wb, ik, got)) ->
    Next(f, log, t, states, tab, depth, n, Byte.Pos{i, id, p, b}, Byte.Env{prog, fuel, wb, asc, sets, sk, cap, len}, c, w, ik,
      pending(f, R.Dlb{T.reify(U32, t), w, got}, keys, n, Byte.Pos{i, id, p, b}, Byte.Env{prog, fuel, wb, asc, sets, sk, cap, len})):
  (+out, (eq, (cell, ready))) = stamped
  +pos = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +env = {Byte.Env{prog, fuel, wb, asc, sets, sk, cap, len} : Byte.Env}
  +hit = R.dt.hit(Cert.step(states, id, c, prog, fuel))
  +dst = R.ik.id(ik)
  -a = T.reify(U32, t)
  -v = T.reify(U32, Cert.after(states, tab, id, c, dst, prog, fuel))
  -s = T.reify(R.Sk, out)
  +k = R.ik.keys(ik)
  +m = R.ik.n(ik)
  part : {pending(f, R.Dlb{a, w, got}, keys, n, pos, env) == next(f, w, hit, dst, a, v, s, k, m, pos, env) : Array<U32> & R.Dr} = (
    %eq : {pending(f, R.Dlb{a, w, _}, keys, n, pos, env) == next(f, w, hit, dst, a, v, s, k, m, pos, env) : Array<U32> & R.Dr}
    take(f, a, v, s, w, hit, dst, keys, n, k, m, pos, env))
  (out, (part, (cell, ready)))

def intern(+states: T.Tree<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +cap: U32, +row: U32, +c: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> R.Ik:
  +dt = Cert.step(states, row, c, prog, fuel)
  R.dfa.ik(R.dt.hit(dt), keys, n, cap, Learn.target(dt, wb, c))

# The real learn and take rounds move by the decoded width and leave the
# original buffer and the scalar transition's destination key in the successor.
def refine(+f: Nat, +log: Cert.History, +t: T.Tree<U32>, +states: T.Tree<R.Sk>, +tab: T.Tree<U32>, +depth: Nat, +n: U32,
    +keys: R.Trie<List<&2, R.Ix>>, +i: U32, +id: U32, +p: U32, +b: U32, +len: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +asc: R.Asc, +sets: List<&2, R.Inst>, +sk: Bool, +cap: U32,
    +wn: U32, +e: U32, +c: U32, +w: U32, rd: {R.dec(T.reify(U32, t), len, i) == (T.reify(U32, t), R.Dc{c, w}) : Array<U32> & R.Dc},
    dep: N.lt(depth, 32n), table.dep: N.lt(Nat.add(depth, 7n), 32n), fit: N.le(U32.to_nat(cap), L.pow2(depth)),
    live: N.lt(U32.to_nat(id), U32.to_nat(n)), before: State.Ready(log, states, tab, depth, n, cap, keys, prog, fuel, wb)) ->
    Next(f, log, t, states, tab, depth, n, Byte.Pos{i, id, p, b}, Byte.Env{prog, fuel, wb, asc, sets, sk, cap, len}, c, w,
      intern(states, keys, n, cap, id, c, prog, fuel, wb),
      Byte.run(2n+f, R.DbLearn{}, R.Dzb0{}, (T.reify(U32, t), wn), (T.reify(U32, tab), e), T.reify(R.Sk, states), keys, n,
        Byte.Pos{i, id, p, b}, Byte.Env{prog, fuel, wb, asc, sets, sk, cap, len})):
  +pos = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +env = {Byte.Env{prog, fuel, wb, asc, sets, sk, cap, len} : Byte.Env}
  +ik = intern(states, keys, n, cap, id, c, prog, fuel, wb)
  -a = T.reify(U32, t)
  -dl = run.learn(states, tab, keys, n, pos, env, c)
  -lhs = Byte.run(2n+f, R.DbLearn{}, R.Dzb0{}, (a, wn), (T.reify(U32, tab), e), T.reify(R.Sk, states), keys, n, pos, env)
  -rhs = pending(f, R.Dlb{a, w, dl}, keys, n, pos, env)
  %Equal.sym(Array<U32> & R.Dr, lhs, rhs, learned(f, t, states, tab, keys, n, pos, env, wn, e, c, w, rd)) :
    Next(f, log, t, states, tab, depth, n, pos, env, c, w, ik, _)
  certify(f, log, t, states, tab, depth, n, keys, i, id, p, b, len, prog, fuel, wb, asc, sets, sk, cap, c, w, ik, dl,
    State.learn(log, states, tab, depth, n, cap, keys, id, c, prog, fuel, wb, dep, table.dep, fit, live, before))
