import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-table-proof.bend as Cache
import ./capture-exit-proof.bend as Exit
import ./capture-proof.bend as Cap
import ./capture-spin-refine-proof.bend as Refine
import ./dfa-skip-proof.bend as Skip
import ./pike-skip-proof.bend as Pike
import ./utf8-run-proof.bend as Run
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-spec.bend as S
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def InputAnswer() -> Data:
  Maybe<&2, List<&2, Maybe<&2, U32>>>

def runner.engine(r: Pike.Runner) -> Pike.Engine:
  Pike.Runner{e, _, _, _} = r
  e

# A real idle round lands on a certified scalar boundary and starts with a
# fresh capture VM. The residual scalar answer is unchanged by relocation.
def Next(+src: Input.Source, +r: Pike.Runner, +f: Nat, +s: String, +p: U32, +x: U32, -rb: R.Rb) -> Type:
  +whole = Input.source.whole(src)
  (&tail: String -> &pos: U32 -> &i: U32 -> &dc: R.Dc -> &st: R.Vm -> &ref: R.Vm ->
    N.le(1n+String.length(tail), f) & S.scalars(tail) & Input.At(whole, tail, pos, i) & Input.Read(src, i, dc) & Input.Aligned(src, tail, pos, i, dc) &
    {rb == R.Rb{T.reify(U32, Idle.tree(whole)), i, dc, Cap.vm.state(Cap.Utf8Offsets{whole}, st)} : R.Rb} &
    {Pike.observed(st, r, String.get(tail, 0n)) == Pike.observed(ref, r, String.get(tail, 0n)) : R.Sc} &
    {Pike.plain.at(s, p, x, runner.engine(r)) == Pike.ref(tail, r, pos, ref) : InputAnswer()})

def restart(src: Input.Source, eng: Pike.Engine, +start: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +j: U32, +x: U32) -> R.Rb:
  Input.Source{+whole, len, _} = src
  Pike.Engine{prog, fuel, init, any} = eng
  R.rb.idle(asc, T.reify(U32, Idle.tree(whole)), len, j, x, prog, fuel, Cap.offsets(whole, init), start, any)

def skipped(+src: Input.Source, eng: Pike.Engine, +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +f: Nat, +s: String, +p: U32, +j: U32, +x: U32, +enough: N.le(1n+String.length(s), f), valid: S.scalars(s),
    seed: Input.CanSeed(Pike.Runner{eng, start, lead, asc}),
    arrived: Idle.Arrived(Input.source.whole(src), s, Input.source.len(src), p, j, x, eng, start, restart(src, eng, start, asc, j, x))) ->
    Next(src, Pike.Runner{eng, start, lead, asc}, f, s, p, x, restart(src, eng, start, asc, j, x)):
  Input.Source{+whole, +len, +lim} = src
  Pike.Engine{+prog, +fuel, +init, +any} = eng
  (+n, (+dc, (dst, (rd, (cur, (answer, moved)))))) = arrived
  +tail = String.drop(s, n)
  +pos = Packed.advance(n, p)
  +i = Packed.advance(n, j)
  +q = Skip.last(n, s, x)
  +prev = {Some{Chr{q}} : Maybe<&2, Char>}
  +next = String.get(tail, 0n)
  +st = Pike.seeded(start, prog, fuel, pos, prev, next, init)
  +ref = Pike.seeded(None{}, prog, fuel, pos, prev, next, init)
  more = N.le_trans(1n+String.length(tail), 1n+String.length(s), f, Input.drop.bound(n, s), enough)
  (tail, (pos, (i, (dc, (st, (ref, (more, (Input.drop.scalars(n, s, valid),
    (Input.at.idle(whole, tail, pos, i, q, dst), (rd, (cur, (moved, (seed(pos, prev, next), answer)))))))))))))

def linear(+src: Input.Source, eng: Pike.Engine, +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>,
    +f: Nat, +s: String, +p: U32, +j: U32, +x: U32, +d: R.Dc, enough: N.le(1n+String.length(s), f), valid: S.scalars(s),
    at: Idle.Position(Input.source.whole(src), s, p, j, x), +rd: Input.Read(src, j, d), cursor: Input.Aligned(src, s, p, j, d),
    off: {j == Cap.offset(Input.source.whole(src), p) : U32}, head: {R.Dc.char(d) == String.get(s, 0n) : Maybe<&2, Char>},
    seed: Pike.SeedOK(Pike.Runner{eng, start, lead, None{}}, p, Some{Chr{x}}, String.get(s, 0n))) ->
    Next(src, Pike.Runner{eng, start, lead, None{}}, f, s, p, x, restart(src, eng, start, None{}, j, x)):
  Input.Source{+whole, +len, +lim} = src
  Pike.Engine{+prog, +fuel, +init, +any} = eng
  -a = T.reify(U32, Idle.tree(whole))
  +bi = Cap.offsets(whole, init)
  +empty = {R.Vm{Nil{}, None{}} : R.Vm}
  +prev = {Some{Chr{x}} : Maybe<&2, Char>}
  +next = String.get(s, 0n)
  +st = Pike.seeded(start, prog, fuel, p, prev, next, init)
  +ref = Pike.seeded(None{}, prog, fuel, p, prev, next, init)
  moved : {R.rb.idle(None{}, a, len, j, x, prog, fuel, bi, start, any) == R.Rb{a, j, d, Cap.vm.state(Cap.Utf8Offsets{whole}, st)} : R.Rb} = (
    %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, j), (a, d), rd) :
      {R.rb.step(_, j, empty, x, prog, fuel, bi, start, any) == R.Rb{a, j, d, Cap.vm.state(Cap.Utf8Offsets{whole}, st)} : R.Rb}
    Run.rb.step(whole, s, a, j, p, d, x, empty, prog, fuel, init, start, any, off, head))
  (s, (p, (j, (d, (st, (ref, (enough, (valid, (Input.at.idle(whole, s, p, j, x, at), (rd, (cursor, (moved, (seed, {==})))))))))))))

def next(lead: Maybe<&2, List<&2, R.Inst>>, asc: Maybe<&2, R.Asc>, src: Input.Source, eng: Pike.Engine, +start: Maybe<&2, List<&2, R.Inst>>,
    +f: Nat, +s: String, +p: U32, +j: U32, +x: U32, +d: R.Dc, ok: Input.Bound(src), enough: N.le(1n+String.length(s), f),
    valid: S.scalars(s), +at: Idle.Position(Input.source.whole(src), s, p, j, x), rd: Input.Read(src, j, d),
    cursor: Input.Aligned(src, s, p, j, d), off: {j == Cap.offset(Input.source.whole(src), p) : U32},
    head: {R.Dc.char(d) == String.get(s, 0n) : Maybe<&2, Char>},
    seed: Input.CanSeed(Pike.Runner{eng, start, lead, asc}), safe: Pike.SafeLead(lead, asc, s, p, x, eng),
    shape: Input.Coherent(Pike.Runner{eng, start, lead, asc})) ->
    Next(src, Pike.Runner{eng, start, lead, asc}, f, s, p, x, restart(src, eng, start, asc, j, x)):
  match lead asc src eng:
    case +ls None{} Input.Source{+whole, +len, +lim} Pike.Engine{+prog, +fuel, +init, +any}:
      linear(Input.Source{whole, len, lim}, Pike.Engine{prog, fuel, init, any}, start, ls, f, s, p, j, x, d, enough, valid, at, rd, cursor, off, head,
        seed(p, Some{Chr{x}}, String.get(s, 0n)))
    case None{} Some{+m} +src0 +eng0:
      Empty.absurd(Next(src0, Pike.Runner{eng0, start, None{}, Some{m}}, f, s, p, x, restart(src0, eng0, start, Some{m}, j, x)),
        B.true_ne_false()(Equal.cong(Maybe<&2, R.Asc>, Bool, a => Maybe.is_some(&2, R.Asc, a), Some{m}, None{}, shape)))
    case Some{+sets} Some{+m} Input.Source{+whole, +len, +lim} Pike.Engine{+prog, +fuel, +init, +any}:
      (+fit, (+bytes, (code, (size, _)))) = ok
      +within = Input.within(whole, s, len, p, j, lim, fit, bytes, size, Input.at.idle(whole, s, p, j, x, at))
      skipped(Input.Source{whole, len, lim}, Pike.Engine{prog, fuel, init, any}, start, Some{sets}, Some{m}, f, s, p, j, x, enough, valid, seed,
        Idle.idle(whole, s, len, p, j, x, m, sets, prog, fuel, init, any, start, lim, fit, bytes, code, at, safe, within, (d, (rd, (head, cursor)))))

def round(env: Cache.Machine, +src: Input.Source, +f: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +asc: Maybe<&2, R.Asc>, +cap: U32, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32,
    +i: U32, +c: U32, +w: U32, -ar: R.Ar, +same: Bool) ->
    {Exit.run(1n+f, R.Qa{T.reify(U32, Idle.tree(Input.source.whole(src))), tab, ix, n, row, i, R.Dc{c, w}, R.QIdle{ar}, same},
      Input.source.len(src), env, Cap.offsets(Input.source.whole(src), init), start, asc, cap) ==
      Exit.run(f, R.qa.from(R.rq.of(restart(src, Refine.engine(env, init), start, asc, (i + w : U32), c), tab, ix, n, cap),
        ar, Cap.offsets(Input.source.whole(src), init), cap), Input.source.len(src), env, Cap.offsets(Input.source.whole(src), init), start, asc, cap) : Input.Answer()}:
  Cache.Machine{_, _, _, _} = env
  Input.Source{_, _, _} = src
  {==}
