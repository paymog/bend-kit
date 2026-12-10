import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-idle-proof.bend as Idle
import ./byte-prior-proof.bend as Prior
import ./dfa-byte-read-proof.bend as Byte
import ./dfa-byte-kind-proof.bend as Kind
import ./dfa-byte-learn-proof.bend as Learn
import ./dfa-byte-skip-proof.bend as Skip
import ../lemmas/array.bend as T
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word.boundaries(e: Byte.Env) -> Bool:
  Byte.Env{_, _, wb, _, _, _, _, _} = e
  wb

# Only DbSkipped uses the offset returned by skip.wide; the other fields are
# unchanged until that offset is compared with the starting cursor.
def twice.left(+len: U32, +i: U32) -> Nat:
  Nat.mul(2n, U32.to_nat((len - i : U32)))

def scan.env(e: Byte.Env) -> Skip.Engine:
  Byte.Env{prog, fuel, wb, m, sets, _, _, _} = e
  Skip.Engine{prog, fuel, wb, m, sets}

def raw.scan(a: Array<U32>, +len: U32, +i: U32, +m: R.Asc, xs: List<&2, R.Inst>) -> Array<U32> & U32:
  R.skip.wide(Nat.add(twice.left(len, i), 4n), 1, R.skip.from(a, len, i, m), len, i, m, xs)

def scan(+src: Input.Source, +e: Byte.Env, +pos: Skip.Place) -> Array<U32> & U32:
  raw.scan(Skip.buffer(src), Input.source.len(src), Skip.index(pos), Skip.table(scan.env(e)), Skip.sets(scan.env(e)))

def scan.refine(+src: Input.Source, +e: Byte.Env, +pos: Skip.Place, bounds: Input.Bound(src), ok: Skip.PlaceOK(src, scan.env(e), pos)) ->
    Skip.ResultAt(src, scan.env(e), pos, scan(src, e, pos)):
  +eng = scan.env(e)
  +len = Input.source.len(src)
  +i = Skip.index(pos)
  +left = twice.left(len, i)
  %Equal.sym(Nat, Nat.add(left, 4n), 1n+Nat.add(left, 3n), N.add_succ(left, 3n)) :
    Skip.ResultAt(src, eng, pos, Skip.wide.run(_, 1, Skip.skip.ascii(src, eng, i), src, eng, i))
  Skip.wide(Nat.add(left, 3n), src, eng, pos, bounds, ok)

def skip.run(+f: Nat, ra: Array<U32> & U32, rt: Array<U32> & U32, sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, pos: Byte.Pos, e: Byte.Env) -> Array<U32> & R.Dr:
  Byte.run(1n+f, R.DbSkip{}, R.Dzb0{}, ra, rt, sts, keys, n, pos, e)

def skip.unfold(+f: Nat, -a: Array<U32>, +x: U32, -rt: Array<U32> & U32, -sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, pos: Byte.Pos, e: Byte.Env) ->
    {skip.run(f, (a, x), rt, sts, keys, n, pos, e) ==
      Byte.run(f, R.DbSkipped{}, R.Dzb0{},
        raw.scan(a, Learn.length(e), Learn.index(pos), Skip.table(scan.env(e)), Skip.sets(scan.env(e))),
        rt, sts, keys, n, pos, e) : Array<U32> & R.Dr}:
  Byte.Pos{_, _, _, _} = pos
  Byte.Env{_, _, _, _, _, _, _, _} = e
  {==}

def skipped.next(+f: Nat, +moved: Bool, a: Array<U32>, +j: U32, rt: Array<U32> & U32, sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, pos: Byte.Pos, e: Byte.Env) -> Array<U32> & R.Dr:
  Byte.Pos{_, +id, +p, +b} = pos
  +at = Bool.pick(U32, moved, (j - 1 : U32), j)
  +mode = Bool.pick(R.Db, moved, R.DbKind{}, R.DbPrime{})
  Byte.run(f, mode, R.Dzb0{}, Array.get(U32, a, (at >> 2n : U32)), rt, sts, keys, n, Byte.Pos{j, id, p, b}, e)

def skipped.unfold(+f: Nat, +moved: Bool, -a: Array<U32>, +j: U32, -rt: Array<U32> & U32, -sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, pos: Byte.Pos, e: Byte.Env, same: {U32.is_ne(j, Learn.index(pos)) == moved : Bool}) ->
    {Byte.run(1n+f, R.DbSkipped{}, R.Dzb0{}, (a, j), rt, sts, keys, n, pos, e) ==
      skipped.next(f, moved, a, j, rt, sts, keys, n, pos, e) : Array<U32> & R.Dr}:
  Byte.Pos{+i, +id, +p, +b} = pos
  Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +len} = e
  +pos0 = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +env = {Byte.Env{prog, fuel, wb, m, sets, sk, cap, len} : Byte.Env}
  %Equal.sym(Bool, U32.is_ne(j, i), moved, same) :
    {skipped.next(f, _, a, j, rt, sts, keys, n, pos0, env) == skipped.next(f, moved, a, j, rt, sts, keys, n, pos0, env) : Array<U32> & R.Dr}
  {==}

def kind.next(+f: Nat, +k: U32, a: Array<U32>, rt: Array<U32> & U32, sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, pos: Byte.Pos, +e: Byte.Env) -> Array<U32> & R.Dr:
  Byte.Pos{+i, _, _, +b} = pos
  +mode = Bool.pick(R.Db, U32.is_lt(i, Learn.length(e)), R.DbPrime{}, R.DbEnd{})
  Byte.run(f, mode, R.Dzb0{}, Array.get(U32, a, (i >> 2n : U32)), rt, sts, keys, n, Byte.Pos{i, k, i, b}, e)

def kind.reify(+f: Nat, +t: T.Tree<U32>, -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    pos: Byte.Pos, e: Byte.Env, +k: U32, eq: {Kind.kind(word.boundaries(e), Prior.prev.raw(t, Learn.index(pos))) == k : U32}) ->
    {Byte.run(1n+f, R.DbKind{}, R.Dzb0{}, Array.get(U32, T.reify(U32, t), ((Learn.index(pos) - 1) >> 2n : U32)), rt, sts, keys, n, pos, e) ==
      kind.next(f, k, T.reify(U32, t), rt, sts, keys, n, pos, e) : Array<U32> & R.Dr}:
  Byte.Pos{+i, +id, +p, +b} = pos
  Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +len} = e
  +pos0 = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +env = {Byte.Env{prog, fuel, wb, m, sets, sk, cap, len} : Byte.Env}
  -a = T.reify(U32, t)
  %T.tree_get(U32, t, ((i - 1) >> 2n : U32)) :
    {Byte.run(1n+f, R.DbKind{}, R.Dzb0{}, _, rt, sts, keys, n, pos0, env) == kind.next(f, k, a, rt, sts, keys, n, pos0, env) : Array<U32> & R.Dr}
  %Equal.sym(U32, Kind.kind(wb, Prior.prev.raw(t, i)), k, eq) :
    {kind.next(f, _, a, rt, sts, keys, n, pos0, env) == kind.next(f, k, a, rt, sts, keys, n, pos0, env) : Array<U32> & R.Dr}
  {==}

def Shifted(+f: Nat, +src: Input.Source, +e: Byte.Env, +pos: Skip.Place, +cur: Byte.Pos,
    -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, -r: Array<U32> & R.Dr) -> Type:
  (&dst: Skip.Place -> Skip.PlaceOK(src, scan.env(e), dst) &
    {Skip.answer(scan.env(e), pos) == Skip.answer(scan.env(e), dst) : Bool} &
    Skip.MotionOf(src, scan.env(e), pos, dst) &
    {r == skipped.next(f, U32.is_ne(Skip.index(dst), Learn.index(cur)), Skip.buffer(src), Skip.index(dst), rt, sts, keys, n, cur, e) :
      Array<U32> & R.Dr})

def shift.at(+f: Nat, +src: Input.Source, +e: Byte.Env, +pos: Skip.Place, +cur: Byte.Pos,
    -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    -got: Array<U32> & U32, witnessed: Skip.ResultAt(src, scan.env(e), pos, got)) ->
    Shifted(f, src, e, pos, cur, rt, sts, keys, n, Byte.run(1n+f, R.DbSkipped{}, R.Dzb0{}, got, rt, sts, keys, n, cur, e)):
  (+dst, (ok, (ans, (motion, eq)))) = witnessed
  -a = Skip.buffer(src)
  +j = Skip.index(dst)
  +moved = U32.is_ne(j, Learn.index(cur))
  %Equal.sym(Array<U32> & U32, got, (a, j), eq) :
    Shifted(f, src, e, pos, cur, rt, sts, keys, n, Byte.run(1n+f, R.DbSkipped{}, R.Dzb0{}, _, rt, sts, keys, n, cur, e))
  (dst, (ok, (ans, (motion, skipped.unfold(f, moved, a, j, rt, sts, keys, n, cur, e, {==})))))

# DbSkip and DbSkipped jointly relocate to a proved scalar boundary and retain
# the old answer. DbKind can then reconstruct the idle key from the packed byte.
def shift(+f: Nat, +src: Input.Source, +e: Byte.Env, pos: Skip.Place, +id: U32, +p: U32, +b: U32, +wn: U32,
    -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    len: {Learn.length(e) == Input.source.len(src) : U32}, bounds: Input.Bound(src), ok: Skip.PlaceOK(src, scan.env(e), pos)) ->
    Shifted(f, src, e, pos, Byte.Pos{Skip.index(pos), id, p, b}, rt, sts, keys, n,
      skip.run(1n+f, (Skip.buffer(src), wn), rt, sts, keys, n, Byte.Pos{Skip.index(pos), id, p, b}, e)):
  Skip.Place{+s, +q, +i, +k} = pos
  +pos0 = {Skip.Place{s, q, i, k} : Skip.Place}
  +cur = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +eng = scan.env(e)
  -a = Skip.buffer(src)
  -lhs = skip.run(1n+f, (a, wn), rt, sts, keys, n, cur, e)
  -skip0 = raw.scan(a, Learn.length(e), i, Skip.table(eng), Skip.sets(eng))
  -rhs = Byte.run(1n+f, R.DbSkipped{}, R.Dzb0{}, skip0, rt, sts, keys, n, cur, e)
  %Equal.sym(Array<U32> & R.Dr, lhs, rhs, skip.unfold(1n+f, a, wn, rt, sts, keys, n, cur, e)) :
    Shifted(f, src, e, pos0, cur, rt, sts, keys, n, _)
  %Equal.sym(U32, Learn.length(e), Input.source.len(src), len) :
    Shifted(f, src, e, pos0, cur, rt, sts, keys, n, Byte.run(1n+f, R.DbSkipped{}, R.Dzb0{},
      raw.scan(a, _, i, Skip.table(eng), Skip.sets(eng)), rt, sts, keys, n, cur, e))
  shift.at(f, src, e, pos0, cur, rt, sts, keys, n, scan(src, e, pos0), scan.refine(src, e, pos0, bounds, ok))

def kind.encoded(+f: Nat, +src: Input.Source, +e: Byte.Env, +s: String, +q: U32, +i: U32, +c: U32,
    +id: U32, +p: U32, +b: U32, -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    bounds: Input.Bound(src), at: Idle.Position(Input.source.whole(src), s, q, i, c)) ->
    {Byte.run(1n+f, R.DbKind{}, R.Dzb0{}, Array.get(U32, Skip.buffer(src), ((i - 1) >> 2n : U32)),
      rt, sts, keys, n, Byte.Pos{i, id, p, b}, e) ==
      kind.next(f, R.dk.of(word.boundaries(e), c), Skip.buffer(src), rt, sts, keys, n, Byte.Pos{i, id, p, b}, e) : Array<U32> & R.Dr}:
  +t = Idle.tree(Input.source.whole(src))
  +wb = word.boundaries(e)
  kind.reify(f, t, rt, sts, keys, n, Byte.Pos{i, id, p, b}, e, R.dk.of(wb, c), Kind.encoded(src, wb, q, i, s, c, bounds, at))

def same.flag(+i: U32) -> {U32.is_ne(i, i) == False{} : Bool}:
  Equal.cong(Bool, Bool, Bool.not, U32.is_eq(i, i), True{},
    Equal.trans(Bool, U32.is_eq(i, i), Nat.is_eq(U32.to_nat(i), U32.to_nat(i)), True{},
      L.u32_is_eq_nat(i, i), N.is_eq_refl(U32.to_nat(i))))

def moved.flag(+i: U32, +j: U32, strict: N.lt(U32.to_nat(i), U32.to_nat(j))) ->
    {U32.is_ne(j, i) == True{} : Bool}:
  Equal.cong(Bool, Bool, Bool.not, U32.is_eq(j, i), False{}, Word.ne.gt(j, i, Word.u32.lt(i, j, strict)))

def resume.still(+f: Nat, +i: U32, +id: U32, +p: U32, +b: U32, +e: Byte.Env, -a: Array<U32>,
    -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32) ->
    {skipped.next(f, U32.is_ne(i, i), a, i, rt, sts, keys, n, Byte.Pos{i, id, p, b}, e) ==
      Byte.run(f, R.DbPrime{}, R.Dzb0{}, Array.get(U32, a, (i >> 2n : U32)), rt, sts, keys, n, Byte.Pos{i, id, p, b}, e) : Array<U32> & R.Dr}:
  +cur = {Byte.Pos{i, id, p, b} : Byte.Pos}
  %Equal.sym(Bool, U32.is_ne(i, i), False{}, same.flag(i)) :
    {skipped.next(f, _, a, i, rt, sts, keys, n, cur, e) ==
      Byte.run(f, R.DbPrime{}, R.Dzb0{}, Array.get(U32, a, (i >> 2n : U32)), rt, sts, keys, n, cur, e) : Array<U32> & R.Dr}
  {==}

def resume.moved(+f: Nat, +src: Input.Source, +e: Byte.Env, +s: String, +q: U32, +i: U32, +j: U32, +c: U32,
    +id: U32, +p: U32, +b: U32, -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    bounds: Input.Bound(src), at: Idle.Position(Input.source.whole(src), s, q, j, c), strict: N.lt(U32.to_nat(i), U32.to_nat(j))) ->
    {skipped.next(1n+f, U32.is_ne(j, i), Skip.buffer(src), j, rt, sts, keys, n, Byte.Pos{i, id, p, b}, e) ==
      kind.next(f, R.dk.of(word.boundaries(e), c), Skip.buffer(src), rt, sts, keys, n, Byte.Pos{j, id, p, b}, e) : Array<U32> & R.Dr}:
  -a = Skip.buffer(src)
  +old = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +new = {Byte.Pos{j, id, p, b} : Byte.Pos}
  +k = R.dk.of(word.boundaries(e), c)
  %Equal.sym(Bool, U32.is_ne(j, i), True{}, moved.flag(i, j, strict)) :
    {skipped.next(1n+f, _, a, j, rt, sts, keys, n, old, e) == kind.next(f, k, a, rt, sts, keys, n, new, e) : Array<U32> & R.Dr}
  kind.encoded(f, src, e, s, q, j, c, id, p, b, rt, sts, keys, n, bounds, at)
