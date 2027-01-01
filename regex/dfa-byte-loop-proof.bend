import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./byte-position-proof.bend as Position
import ./byte-skip-cursor-proof.bend as ByteCursor
import ./utf8-cursor-proof.bend as Decode
import ../bytes/append-proof.bend as Packed
import ./dfa-byte-idle-round-proof.bend as Shift
import ./dfa-byte-learn-proof.bend as Learn
import ./dfa-byte-read-proof.bend as Byte
import ./dfa-byte-skip-proof.bend as Skip
import ./dfa-cache-trace-proof.bend as Trace
import ../lemmas/array.bend as T
import ./dfa-idle-proof.bend as DfaIdle
import ./dfa-learn-proof.bend as Key
import ./dfa-restart-proof.bend as RestartProof
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/nat.bend as N

# A saved restart must also be a real encoded scalar boundary. Keep the last
# scalar, rather than just its kind, for the subsequent Pike capture replay.
type Restart is Data:
  Begin{}
  After{last: U32}

def StartAt(origin: Restart, +src: Input.Source, +e: Skip.Engine, pos: Skip.Place) -> Data:
  match origin:
    case Begin{}:
      {pos == Skip.Place{Input.source.whole(src), 0, 0, 0} : Skip.Place}
    case After{+last}:
      Skip.Place{+s, +q, +i, +k} = pos
      +Sigma<Idle.Position(Input.source.whole(src), s, q, i, last), _ => {k == R.dk.of(Skip.word.boundaries(e), last) : U32}>

def Saved(+src: Input.Source, +e: Byte.Env, +p: U32, +answer: Bool) -> Data:
  +env = Shift.scan.env(e)
  +Sigma<Skip.Place, at => +Sigma<Restart, origin => +Sigma<StartAt(origin, src, env, at), _ =>
    +Sigma<{Skip.index(at) == p : U32}, _ => {Skip.answer(env, at) == answer : Bool}>>>>

def Verdict(d: R.Dr, +src: Input.Source, +e: Byte.Env, +want: Bool) -> Data:
  match d:
    case R.DNo{}:
      {False{} == want : Bool}
    case R.DHit{p}:
      +Sigma<{True{} == want : Bool}, _ => Saved(src, e, p, want)>
    case R.DFull{p}:
      Saved(src, e, p, want)

def Output(+src: Input.Source, +e: Byte.Env, +want: Bool, -r: Array<U32> & R.Dr) -> Type:
  (&d: R.Dr -> {r == (Skip.buffer(src), d) : Array<U32> & R.Dr} & Verdict(d, src, e, want))

def end.result(hit: Bool, +src: Input.Source, +e: Byte.Env, +p: U32, +want: Bool,
    answer: {hit == want : Bool}, saved: Saved(src, e, p, want)) -> Output(src, e, want, (Skip.buffer(src), R.dr.end(hit, p))):
  match hit:
    case False{}:
      (R.DNo{}, ({==}, answer))
    case True{}:
      (R.DHit{p}, ({==}, (answer, saved)))

def end.flag(+e: Byte.Env, key: R.Sk) -> Bool:
  Byte.Env{prog, fuel, _, _, _, _, _, _} = e
  R.dt.hit(R.dfa.go(prog, fuel, key, None{}))

def end.read(+f: Nat, +src: Input.Source, e: Byte.Env, +states: T.Tree<R.Sk>, +i: U32, +id: U32, +p: U32, +b: U32,
    +wn: U32, -rt: Array<U32> & U32, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +want: Bool,
    answer: {end.flag(e, T.read(R.Sk, states, id)) == want : Bool}, saved: Saved(src, e, p, want)) ->
    Output(src, e, want, Byte.run(1n+f, R.DbEnd{}, R.Dzb0{}, (Skip.buffer(src), wn), rt, T.reify(R.Sk, states), keys, n, Byte.Pos{i, id, p, b}, e)):
  Byte.Env{+prog, +fuel, +wb, +m, +xs, +sk, +cap, +len} = e
  +e0 = {Byte.Env{prog, fuel, wb, m, xs, sk, cap, len} : Byte.Env}
  -a = Skip.buffer(src)
  %T.tree_get(R.Sk, states, id) : Output(src, e0, want, R.dfab.end(_, a, p, prog, fuel))
  end.result(end.flag(e0, T.read(R.Sk, states, id)), src, e0, p, want, answer, saved)

def trace.at(+s: String, +key: R.Sk, e: Byte.Env) -> Bool:
  Byte.Env{prog, fuel, wb, _, _, _, _, _} = e
  Trace.trace(s, key, prog, fuel, wb)
def end.trace(+f: Nat, +src: Input.Source, e: Byte.Env, +states: T.Tree<R.Sk>, +i: U32, +id: U32, +p: U32, +b: U32,
    +wn: U32, -rt: Array<U32> & U32, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +want: Bool,
    trace: {trace.at(SNil{}, T.read(R.Sk, states, id), e) == want : Bool}, saved: Saved(src, e, p, want)) ->
    Output(src, e, want, Byte.run(1n+f, R.DbEnd{}, R.Dzb0{}, (Skip.buffer(src), wn), rt, T.reify(R.Sk, states), keys, n, Byte.Pos{i, id, p, b}, e)):
  Byte.Env{+prog, +fuel, +wb, +m, +xs, +sk, +cap, +len} = e
  end.read(f, src, Byte.Env{prog, fuel, wb, m, xs, sk, cap, len}, states, i, id, p, b, wn, rt, keys, n, want, trace, saved)

def full(+f: Nat, +src: Input.Source, e: Byte.Env, +i: U32, +id: U32, +p: U32, +b: U32, +wn: U32,
    -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +want: Bool, saved: Saved(src, e, p, want)) ->
    Output(src, e, want, Byte.run(1n+f, R.DbFull{}, R.Dzb0{}, (Skip.buffer(src), wn), rt, sts, keys, n, Byte.Pos{i, id, p, b}, e)):
  Byte.Env{_, _, _, _, _, _, _, _} = e
  (R.DFull{p}, ({==}, saved))

def hit(+f: Nat, +src: Input.Source, e: Byte.Env, +i: U32, +id: U32, +p: U32, +b: U32, +wn: U32,
    -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +want: Bool,
    accepted: {True{} == want : Bool}, saved: Saved(src, e, p, want)) ->
    Output(src, e, want, Byte.run(1n+f, R.DbHit{}, R.Dzb0{}, (Skip.buffer(src), wn), rt, sts, keys, n, Byte.Pos{i, id, p, b}, e)):
  Byte.Env{_, _, _, _, _, _, _, _} = e
  (R.DHit{p}, ({==}, (accepted, saved)))

def save.begin(+src: Input.Source, +e: Byte.Env) ->
    Saved(src, e, 0, Skip.answer(Shift.scan.env(e), Skip.Place{Input.source.whole(src), 0, 0, 0})):
  (Skip.Place{Input.source.whole(src), 0, 0, 0}, (Begin{}, ({==}, ({==}, {==}))))

def save.after(+src: Input.Source, +e: Byte.Env, +s: String, +q: U32, +j: U32, +c: U32, +want: Bool,
    at: Idle.Position(Input.source.whole(src), s, q, j, c),
    answer: {Skip.verdict(s, R.dk.of(Shift.word.boundaries(e), c), Shift.scan.env(e)) == want : Bool}) ->
    Saved(src, e, j, want):
  Byte.Env{+prog, +fuel, +wb, +m, +xs, +sk, +cap, +len} = e
  (Skip.Place{s, q, j, R.dk.of(wb, c)}, (After{c}, ((at, {==}), ({==}, answer))))

# A successful transition to an idle row makes its exact encoded position
# the new replay point; a live row keeps the previous restart.
def save.choose(moved: Bool, +src: Input.Source, e: Byte.Env, +states: T.Tree<R.Sk>, +p: U32, +j: U32, +q: U32,
    +s: String, +c: U32, +dst: U32, +step: R.Dt, +want: Bool,
    flag: {U32.is_le(dst, 2) == moved : Bool}, +rows: DfaIdle.Rows(states),
    key: {T.read(R.Sk, states, dst) == Key.target(step, Shift.word.boundaries(e), c) : R.Sk},
    at: Idle.Position(Input.source.whole(src), s, q, j, c),
    trace: {trace.at(s, T.read(R.Sk, states, dst), e) == want : Bool}, prev: Saved(src, e, p, want)) ->
    Saved(src, e, Bool.pick(U32, moved, j, p), want):
  match moved:
    case False{}:
      prev
    case True{}:
      Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +len} = e
      +env = {Byte.Env{prog, fuel, wb, m, sets, sk, cap, len} : Byte.Env}
      +small = RestartProof.small(dst, flag)
      answer : {Skip.verdict(s, R.dk.of(wb, c), Shift.scan.env(env)) == want : Bool} = (
        %RestartProof.at.idle(states, dst, step, wb, c, rows, small, key) :
          {Trace.trace(s, R.dk.key(_, Nil{}), prog, fuel, wb) == want : Bool}
        %DfaIdle.read(dst, states, rows, small) : {Trace.trace(s, _, prog, fuel, wb) == want : Bool}
        trace)
      save.after(src, env, s, q, j, c, want, at, answer)

def eof.flag(+src: Input.Source, +p: U32, +i: U32, bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), SNil{}, p, i)) ->
    {U32.is_lt(i, Input.source.len(src)) == False{} : Bool}:
  %Equal.sym(U32, Input.source.len(src), i, Position.end(src, p, i, bounds, at)) : {U32.is_lt(i, _) == False{} : Bool}
  Word.not.lt(i, i, Word.u32.le(i, i, N.le_refl(U32.to_nat(i))))

def next.flag(+src: Input.Source, +c: U32, +s: String, +p: U32, +i: U32,
    bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), SCon{Chr{c}, s}, p, i)) ->
    {U32.is_lt(i, Input.source.len(src)) == True{} : Bool}:
  Word.u32.lt(i, Input.source.len(src), Position.head.more(src, c, s, p, i, bounds, at))

# On a warm ASCII read the byte tested by the table is exactly the scalar
# seen by the uncached transition, and its byte advance is one.
def read.ascii(+src: Input.Source, +s: String, +c: U32, +q: U32, +i: U32,
    bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), SCon{Chr{c}, s}, q, i),
    small: {U32.is_lt(Packed.peek(Idle.tree(Input.source.whole(src)), i), 128) == True{} : Bool},
    observed: Input.Read(src, i, R.Dc{c, R.u8w(c)})) ->
    {R.Dc{c, R.u8w(c)} == R.Dc{Packed.peek(Idle.tree(Input.source.whole(src)), i), 1} : R.Dc}:
  Input.Source{+whole, +len, +limit} = src
  +source = {Input.Source{whole, len, limit} : Input.Source}
  +t = Idle.tree(whole)
  +b = Packed.peek(t, i)
  ByteCursor.arrival(t, len, i, R.Dc{c, R.u8w(c)}, R.Dc{b, 1}, observed,
    Decode.ascii(t, len, i, b, small, next.flag(source, c, s, q, i, bounds, at), {==}))

def take.result(+hit: Bool, +p: U32) -> R.Dr:
  Bool.pick(R.Dr, hit, R.DHit{p}, R.DFull{p})

def stop.after(+f: Nat, hit: Bool, -a: Array<U32>, +wn: U32, -tab: Array<U32>, -sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +j: U32, +p: U32, +b: U32, env: Byte.Env) ->
    {Byte.run(1n+f, Bool.pick(R.Db, hit, R.DbHit{}, R.DbFull{}), R.Dzb0{}, (a, wn), (tab, 0), sts, keys, n,
      Byte.Pos{j, R.seed.id(), p, b}, env) == (a, take.result(hit, p)) : Array<U32> & R.Dr}:
  match hit env:
    case True{} Byte.Env{_, _, _, _, _, _, _, _}:
      {==}
    case False{} Byte.Env{_, _, _, _, _, _, _, _}:
      {==}

# Both accepting learns and full-cache learns use the sentinel, so neither
# can overwrite the saved restart even though DbTake updates the byte cursor.
def take.end(+f: Nat, +hit: Bool, +w: U32, +src: Input.Source, +i: U32, +p: U32, +id: U32, +b: U32, env: Byte.Env,
    -tab: Array<U32>, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32) ->
    {Learn.next(1n+f, w, hit, R.seed.id(), Skip.buffer(src), tab, sts, keys, n, Byte.Pos{i, id, p, b}, env) ==
      (Skip.buffer(src), take.result(hit, p)) : Array<U32> & R.Dr}:
  Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +len} = env
  +e = {Byte.Env{prog, fuel, wb, m, sets, sk, cap, len} : Byte.Env}
  +j = (i + w : U32)
  +tree = Idle.tree(Input.source.whole(src))
  -a = T.reify(U32, tree)
  %T.tree_get(U32, tree, (j >> 2n : U32)) :
    {Byte.run(1n+f, Bool.pick(R.Db, hit, R.DbHit{}, R.DbFull{}), R.Dzb0{}, _, (tab, 0), sts, keys, n,
      Byte.Pos{j, R.seed.id(), p, b}, e) == (a, take.result(hit, p)) : Array<U32> & R.Dr}
  stop.after(f, hit, a, T.read(U32, tree, (j >> 2n : U32)), tab, sts, keys, n, j, p, b, e)
