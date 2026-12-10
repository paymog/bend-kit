import Base
import ./capture-proof.bend as Cap
import ./dfa-first-proof.bend as First
import ./dfa-skip-proof.bend as Skip
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-skip-proof.bend as BytePike
import ./byte-skip-cursor-proof.bend as ByteCursor
import ./pike-skip-proof.bend as Pike
import ./utf8-aligned-proof.bend as Align
import ./utf8-run-proof.bend as Run
import ../encoding/encoding.bend as E
import ../encoding/utf8-spec.bend as S
import ../bytes/bytes.bend as LocalBytes
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# The prefix may be empty (unlike Idle.Position, which names its last scalar).
def At(+whole: String, +tail: String, +p: U32, +i: U32) -> Data:
  +Sigma<String, pre => +Sigma<{whole == pre ++ tail : String}, _ =>
    +Sigma<{U32.to_nat(p) == String.length(pre) : Nat}, _ => {i == Align.byte.pos(pre) : U32}>>>

def at.idle(+whole: String, +tail: String, +p: U32, +i: U32, +q: U32, at: Idle.Position(whole, tail, p, i, q)) ->
    At(whole, tail, p, i):
  (h, rest) = at
  (Idle.prefix(h, q), rest)

def within(+whole: String, +tail: String, +len: U32, +p: U32, +i: U32, +limit: Nat,
    fit: N.le(limit, L.pow2(32n)), bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    size: {U32.to_nat(len) == String.length(S.encode(whole)) : Nat}, at: At(whole, tail, p, i)) ->
    N.le(U32.to_nat(i), U32.to_nat(len)):
  (+pre, (+split, (_, eq))) = at
  +enc = S.encode(pre)
  +s = S.encode(tail)
  +n = String.length(enc)
  +m = String.length(s)
  +lim = Align.bound.prefix(whole, pre, tail, limit, split, bound)
  %Equal.sym(U32, i, Align.byte.pos(pre), eq) : N.le(U32.to_nat(_), U32.to_nat(len))
  %Equal.sym(Nat, U32.to_nat(Align.byte.pos(pre)), n,
    L.u32_to_from_nat(n, N.lt_of_lt_of_le(n, limit, L.pow2(32n), lim, fit))) : N.le(_, U32.to_nat(len))
  %Equal.sym(Nat, U32.to_nat(len), String.length(S.encode(whole)), size) : N.le(n, _)
  %Equal.sym(String, S.encode(whole), enc ++ s, Align.encode.split(whole, pre, tail, split)) : N.le(n, String.length(_))
  %Equal.sym(Nat, String.length(enc ++ s), Nat.add(n, m), Packed.length_append(enc, s)) : N.le(n, _)
  N.le_add_right(n, m)

def advance(+whole: String, +c: U32, +s: String, +p: U32, +i: U32, +limit: Nat,
    fit: N.le(limit, L.pow2(32n)), bytes: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    code: N.lt(String.length(whole), limit), at: At(whole, SCon{Chr{c}, s}, p, i)) ->
    Idle.Position(whole, s, (p + 1 : U32), (i + R.u8w(c) : U32), c):
  (+pre, (split, (place, byte))) = at
  Idle.step(whole, pre, c, s, p, i, limit, fit, bytes, code, split, place, byte)

def width(+whole: String, +c: U32, +s: String, +len: U32, +p: U32, +i: U32, +w: U32, +limit: Nat,
    fit: N.le(limit, L.pow2(32n)), bytes: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    packed: {E.utf8.encode(whole) == Bytes.Bytes{len, T.reify(U32, Idle.tree(whole))} : Bytes.Bytes},
    at: At(whole, SCon{Chr{c}, s}, p, i), valid: S.scalars(SCon{Chr{c}, s}),
    observed: {R.dec(T.reify(U32, Idle.tree(whole)), len, i) == (T.reify(U32, Idle.tree(whole)), R.Dc{c, w}) : Array<U32> & R.Dc}) ->
    {w == R.u8w(c) : U32}:
  (+pre, (+split, (_, byte))) = at
  (valid_c, valid_s) = valid
  +t = Idle.tree(whole)
  +d1 = {R.Dc{c, w} : R.Dc}
  +d2 = {R.Dc{c, R.u8w(c)} : R.Dc}
  expected = Align.read.at(i, pre, len, t, d2, E.utf8.encode(whole), packed, byte,
    Align.encoded.read(whole, pre, c, s, limit, fit, split, bytes, valid_c, valid_s))
  Equal.cong(R.Dc, U32, R.dc.w, d1, d2, ByteCursor.arrival(t, len, i, d1, d2, observed, expected))

def drop.bound(+n: Nat, +s: String) -> N.le(String.length(String.drop(s, n)), String.length(s)):
  match n s:
    case 0n SNil{}:
      {==}
    case 0n SCon{Chr{_}, +tail}:
      N.le_refl(1n+String.length(tail))
    case 1n+_ SNil{}:
      {==}
    case 1n+f SCon{Chr{_}, +tail}:
      +k = String.length(String.drop(tail, f))
      +m = String.length(tail)
      N.le_trans(k, m, 1n+m, drop.bound(f, tail), N.le_of_lt(m, 1n+m, N.lt_succ_self(m)))

def drop.scalars(n: Nat, s: String, valid: S.scalars(s)) -> S.scalars(String.drop(s, n)):
  match n s:
    case 0n SNil{}:
      valid
    case 0n SCon{_, _}:
      valid
    case 1n+_ SNil{}:
      Unit{}
    case 1n+f SCon{Chr{_}, +tail}:
      (_, rest) = valid
      drop.scalars(f, tail, rest)

type Source is Data:
  Source{whole: String, len: U32, limit: Nat}

def Bound(src: Source) -> Data:
  Source{+whole, +len, +limit} = src
  +Sigma<N.le(limit, L.pow2(32n)), _ =>
    +Sigma<N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit), _ =>
    +Sigma<N.lt(String.length(whole), limit), _ =>
    +Sigma<{U32.to_nat(len) == String.length(S.encode(whole)) : Nat}, _ =>
      {E.utf8.encode(whole) == Bytes.Bytes{len, T.reify(U32, Idle.tree(whole))} : Bytes.Bytes}>>>>

def source(+s: String, limit: Nat) -> Source:
  Source{s, LocalBytes.count(S.encode(s), 0), limit}

def source.bound(+s: String, +limit: Nat, +fit: N.le(limit, L.pow2(32n)),
    +bytes: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit)) -> Bound(source(s, limit)):
  (fit, (bytes, (Align.bound.code(s, limit, bytes),
    (Packed.canonical_length(S.encode(s), limit, bytes, fit), Align.packed.source(s, limit, fit, bytes)))))

def Answer() -> Type:
  Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>

def output(+whole: String, caps: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Answer():
  (T.reify(U32, Idle.tree(whole)), Cap.best(Cap.Utf8Offsets{whole}, caps))

def packed(+f: Nat, +whole: String, +len: U32, +i: U32, +d: R.Dc, r: Pike.Runner, +st: R.Vm) -> Answer():
  Pike.Runner{Pike.Engine{prog, fuel, init, any}, start, _, asc} = r
  a = T.reify(U32, Idle.tree(whole))
  R.runb(f, R.Rb{a, i, d, Cap.vm.state(Cap.Utf8Offsets{whole}, st)}, len, prog, fuel, Cap.offsets(whole, init), start, asc, any)

def Goal(+f: Nat, src: Source, +r: Pike.Runner) -> Type:
  Source{+whole, +len, _} = src
  -a = T.reify(U32, Idle.tree(whole))
  (@+s:String -> @+p:U32 -> @+i:U32 -> @+d:R.Dc -> @+st:R.Vm -> @+ref:R.Vm ->
    N.le(1n+String.length(s), f) -> S.scalars(s) -> At(whole, s, p, i) ->
    {R.dec(a, len, i) == (a, d) : Array<U32> & R.Dc} -> Run.Cursor(whole, s, a, len, p, i, d) ->
    {Pike.observed(st, r, String.get(s, 0n)) == Pike.observed(ref, r, String.get(s, 0n)) : R.Sc} ->
    {packed(f, whole, len, i, d, r, st) == output(whole, Pike.ref(s, r, p, ref)) : Answer()})

def eof.output(+f: Nat, +whole: String, +len: U32, +i: U32, r: Pike.Runner, st: R.Vm) ->
    {packed(1n+f, whole, len, i, R.DEnd{}, r, st) == output(whole, R.run.end(Pike.observed(st, r, None{}))) : Answer()}:
  Pike.Runner{Pike.Engine{+prog, _, _, +any}, _, _, _} = r
  R.Vm{+xs, +m} = st
  +pr = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +sc = {R.Sc{Nil{}, m, False{}} : R.Sc}
  +raw = R.scan(xs, prog, None{}, any, sc)
  -a = T.reify(U32, Idle.tree(whole))
  %Cap.scan(xs, pr, prog, None{}, any, sc) : {(a, R.run.end(_)) == output(whole, R.run.end(raw)) : Answer()}
  Equal.cong(Maybe<&2, List<&2, Maybe<&2, U32>>>, Answer(), z => (a, z),
    R.run.end(Cap.scan.state(pr, raw)), Cap.best(pr, R.run.end(raw)),
    Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, Cap.best(pr, R.run.end(raw)), R.run.end(Cap.scan.state(pr, raw)), Run.end(pr, raw)))

def ref.eof(r: Pike.Runner, +p: U32, st: R.Vm) ->
    {Pike.ref(SNil{}, r, p, st) == R.run.end(Pike.observed(st, r, None{})) : BytePike.Answer()}:
  Pike.Runner{Pike.Engine{_, _, _, _}, _, _, _} = r
  R.Vm{_, _} = st
  {==}

def eof(+f: Nat, +whole: String, +len: U32, +p: U32, +i: U32, +d: R.Dc, +r: Pike.Runner, +st: R.Vm, +ref: R.Vm,
    cursor: Run.Cursor(whole, SNil{}, T.reify(U32, Idle.tree(whole)), len, p, i, d),
    same: {Pike.observed(st, r, None{}) == Pike.observed(ref, r, None{}) : R.Sc}) ->
    {packed(1n+f, whole, len, i, d, r, st) == output(whole, Pike.ref(SNil{}, r, p, ref)) : Answer()}:
  %Equal.sym(R.Dc, d, R.DEnd{}, cursor) :
    {packed(1n+f, whole, len, i, _, r, st) == output(whole, Pike.ref(SNil{}, r, p, ref)) : Answer()}
  %Equal.sym(BytePike.Answer(), Pike.ref(SNil{}, r, p, ref), R.run.end(Pike.observed(ref, r, None{})), ref.eof(r, p, ref)) :
    {packed(1n+f, whole, len, i, R.DEnd{}, r, st) == output(whole, _) : Answer()}
  %same : {packed(1n+f, whole, len, i, R.DEnd{}, r, st) == output(whole, R.run.end(_)) : Answer()}
  eof.output(f, whole, len, i, r, st)

def source.whole(src: Source) -> String:
  Source{whole, _, _} = src
  whole

def Read(src: Source, +i: U32, +d: R.Dc) -> Data:
  Source{whole, +len, _} = src
  -a = T.reify(U32, Idle.tree(whole))
  {R.dec(a, len, i) == (a, d) : Array<U32> & R.Dc}

def Aligned(src: Source, +s: String, +p: U32, +i: U32, +d: R.Dc) -> Type:
  Source{+whole, len, _} = src
  Run.Cursor(whole, s, T.reify(U32, Idle.tree(whole)), len, p, i, d)

def observe(+r: Pike.Runner, +x: U32, +st: R.Vm) -> R.Sc:
  Pike.observed(st, r, Some{Chr{x}})

def step.observe(st: R.Vm, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, +p: U32, +x: U32, +next: Maybe<&2, Char>,
    seed: Pike.SeedAgrees(start, prog, fuel, p, Some{Chr{x}}, next, any, init)) ->
    {First.scan.vm(R.run.step(st, prog, fuel, init, start, any, p, Chr{x}, next), prog, next, any) ==
      First.scan.vm(R.run.close(First.scan.vm(st, prog, Some{Chr{x}}, any), prog, fuel, init, None{}, p, Some{Chr{x}}, next), prog, next, any) : R.Sc}:
  R.Vm{xs, m} = st
  Pike.scan.close(R.scan(xs, prog, Some{Chr{x}}, any, R.Sc{Nil{}, m, False{}}), start, prog, fuel, p, Some{Chr{x}}, next, any, init, seed)

def step.bytes(+f: Nat, src: Source, r: Pike.Runner, +j: U32, +x: U32, st: R.Vm) -> Answer():
  Source{+whole, +len, _} = src
  Pike.Runner{Pike.Engine{+prog, +fuel, +init, +any}, +start, _, asc} = r
  +bi = Cap.offsets(whole, init)
  R.runb(f, R.rb.step(R.dec(T.reify(U32, Idle.tree(whole)), len, j), j, Cap.vm.state(Cap.Utf8Offsets{whole}, st), x, prog, fuel, bi, start, any),
    len, prog, fuel, bi, start, asc, any)

def linear(+f: Nat, src: Source, r: Pike.Runner, +s: String, +x: U32, +p: U32, +j: U32, +d: R.Dc,
    +st: R.Vm, +ref: R.Vm, below: Goal(f, src, r),
    enough: N.le(1n+String.length(s), f), valid: S.scalars(s),
    at: Idle.Position(source.whole(src), s, (p + 1 : U32), j, x),
    +read: Read(src, j, d), off: {j == Cap.offset(source.whole(src), (p + 1 : U32)) : U32},
    head: {R.Dc.char(d) == String.get(s, 0n) : Maybe<&2, Char>}, cursor: Aligned(src, s, (p + 1 : U32), j, d),
    same: {observe(r, x, st) == observe(r, x, ref) : R.Sc},
    seed: Pike.SeedOK(r, (p + 1 : U32), Some{Chr{x}}, String.get(s, 0n))) ->
    {step.bytes(f, src, r, j, x, st) == output(source.whole(src), Pike.ref(SCon{Chr{x}, s}, r, p, ref)) : Answer()}:
  Source{+whole, +len, +limit} = src
  Pike.Runner{+eng, +start, +lead, +asc} = r
  Pike.Engine{+prog, +fuel, +init, +any} = eng
  -a = T.reify(U32, Idle.tree(whole))
  +r0 = {Pike.Runner{eng, start, lead, asc} : Pike.Runner}
  +p2 = (p + 1 : U32)
  +bi = Cap.offsets(whole, init)
  +cap = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +sc = observe(r0, x, st)
  +st2 = R.run.step(st, prog, fuel, init, start, any, p2, Chr{x}, String.get(s, 0n))
  +ref2 = Pike.next.vm(None{}, sc, eng, p2, x, s)
  %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, j), (a, d), read) :
    {R.runb(f, R.rb.step(_, j, Cap.vm.state(cap, st), x, prog, fuel, bi, start, any), len, prog, fuel, bi, start, asc, any) ==
      output(whole, Pike.ref(SCon{Chr{x}, s}, r0, p, ref)) : Answer()}
  %Equal.sym(R.Rb, R.rb.step((a, d), j, Cap.vm.state(cap, st), x, prog, fuel, bi, start, any),
      R.Rb{a, j, d, Cap.vm.state(cap, st2)}, Run.rb.step(whole, s, a, j, p2, d, x, st, prog, fuel, init, start, any, off, head)) :
    {R.runb(f, _, len, prog, fuel, bi, start, asc, any) == output(whole, Pike.ref(SCon{Chr{x}, s}, r0, p, ref)) : Answer()}
  %Equal.sym(BytePike.Answer(), Pike.ref(SCon{Chr{x}, s}, r0, p, ref), Pike.ref(s, r0, p2, ref2),
      Pike.ref.next(s, x, eng, start, lead, asc, p, ref, sc, same)) :
    {packed(f, whole, len, j, d, r0, st2) == output(whole, _) : Answer()}
  below(s, p2, j, d, st2, ref2, enough, valid, at.idle(whole, s, p2, j, x, at), read, cursor,
    step.observe(st, prog, fuel, init, start, any, p2, x, String.get(s, 0n), seed))

def idle.bytes(+f: Nat, src: Source, r: Pike.Runner, +j: U32, +x: U32) -> Answer():
  Source{+whole, +len, _} = src
  Pike.Runner{Pike.Engine{+prog, +fuel, +init, +any}, +start, _, +asc} = r
  +bi = Cap.offsets(whole, init)
  R.runb(f, R.rb.idle(asc, T.reify(U32, Idle.tree(whole)), len, j, x, prog, fuel, bi, start, any),
    len, prog, fuel, bi, start, asc, any)

def idle.state(src: Source, eng: Pike.Engine, start: Maybe<&2, List<&2, R.Inst>>, m: R.Asc, j: U32, x: U32) -> R.Rb:
  Source{+whole, len, _} = src
  Pike.Engine{prog, fuel, init, any} = eng
  R.rb.idle(Some{m}, T.reify(U32, Idle.tree(whole)), len, j, x, prog, fuel, Cap.offsets(whole, init), start, any)

def source.len(src: Source) -> U32:
  Source{_, len, _} = src
  len

def skip.with(+f: Nat, src: Source, eng: Pike.Engine, +start: Maybe<&2, List<&2, R.Inst>>,
    +sets: List<&2, R.Inst>, +m: R.Asc, +s: String, +x: U32, +p: U32, +j: U32,
    below: Goal(f, src, Pike.Runner{eng, start, Some{sets}, Some{m}}), enough: N.le(1n+String.length(s), f), valid: S.scalars(s),
    seed: @pos:U32 -> @prev:Maybe<&2, Char> -> @next:Maybe<&2, Char> -> Pike.SeedOK(Pike.Runner{eng, start, Some{sets}, Some{m}}, pos, prev, next),
    arrived: Idle.Arrived(source.whole(src), s, source.len(src), p, j, x, eng, start, idle.state(src, eng, start, m, j, x))) ->
    {idle.bytes(f, src, Pike.Runner{eng, start, Some{sets}, Some{m}}, j, x) == output(source.whole(src), Pike.plain.at(s, p, x, eng)) : Answer()}:
  Source{+whole, +len, +limit} = src
  Pike.Engine{+prog, +fuel, +init, +any} = eng
  (+n, (+dc, (dst, (rd, (tail_cursor, (answer, moved)))))) = arrived
  -a = T.reify(U32, Idle.tree(whole))
  +bi = Cap.offsets(whole, init)
  +cap = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +e = {Pike.Engine{prog, fuel, init, any} : Pike.Engine}
  +r = {Pike.Runner{e, start, Some{sets}, Some{m}} : Pike.Runner}
  -rb = R.rb.idle(Some{m}, a, len, j, x, prog, fuel, bi, start, any)
  +tail = String.drop(s, n)
  +p2 = Packed.advance(n, p)
  +i2 = Packed.advance(n, j)
  +q = Skip.last(n, s, x)
  +prev = {Some{Chr{q}} : Maybe<&2, Char>}
  +next = String.get(tail, 0n)
  +st = Pike.seeded(start, prog, fuel, p2, prev, next, init)
  +ref = Pike.seeded(None{}, prog, fuel, p2, prev, next, init)
  %Equal.sym(R.Rb, rb, R.Rb{a, i2, dc, Cap.vm.state(cap, st)}, moved) :
    {R.runb(f, _, len, prog, fuel, bi, start, Some{m}, any) == output(whole, Pike.plain.at(s, p, x, e)) : Answer()}
  %Equal.sym(BytePike.Answer(), Pike.plain.at(s, p, x, e), Pike.plain.at(tail, p2, q, e), answer) :
    {packed(f, whole, len, i2, dc, r, st) == output(whole, _) : Answer()}
  +sl : Nat = 1n+String.length(s)
  +tl : Nat = 1n+String.length(tail)
  below(tail, p2, i2, dc, st, ref, N.le_trans(tl, sl, f, drop.bound(n, s), enough), drop.scalars(n, s, valid),
    at.idle(whole, tail, p2, i2, q, dst), rd, tail_cursor, seed(p2, prev, next))

def skip.next(+f: Nat, src: Source, +eng: Pike.Engine, +start: Maybe<&2, List<&2, R.Inst>>,
    +sets: List<&2, R.Inst>, +m: R.Asc, +s: String, +x: U32, +p: U32, +j: U32, +d: R.Dc, +ok: Bound(src),
    below: Goal(f, src, Pike.Runner{eng, start, Some{sets}, Some{m}}), enough: N.le(1n+String.length(s), f), valid: S.scalars(s),
    +at: Idle.Position(source.whole(src), s, p, j, x), read: Read(src, j, d),
    head: {R.Dc.char(d) == String.get(s, 0n) : Maybe<&2, Char>}, cursor: Aligned(src, s, p, j, d),
    safe: Pike.SafeScan(s, m, sets, p, x, eng),
    seed: @pos:U32 -> @prev:Maybe<&2, Char> -> @next:Maybe<&2, Char> -> Pike.SeedOK(Pike.Runner{eng, start, Some{sets}, Some{m}}, pos, prev, next)) ->
    {idle.bytes(f, src, Pike.Runner{eng, start, Some{sets}, Some{m}}, j, x) == output(source.whole(src), Pike.plain.at(s, p, x, eng)) : Answer()}:
  Source{+whole, +len, +limit} = src
  Pike.Engine{+prog, +fuel, +init, +any} = eng
  (+fit, (+bytes, (code, (size, _)))) = ok
  skip.with(f, Source{whole, len, limit}, Pike.Engine{prog, fuel, init, any}, start, sets, m, s, x, p, j, below, enough, valid, seed,
    Idle.idle(whole, s, len, p, j, x, m, sets, prog, fuel, init, any, start, limit, fit, bytes, code, at, safe,
      within(whole, s, len, p, j, limit, fit, bytes, size, at.idle(whole, s, p, j, x, at)), (d, (read, (head, cursor)))))

def CanSeed(r: Pike.Runner) -> Type:
  @pos:U32 -> @prev:Maybe<&2, Char> -> @next:Maybe<&2, Char> -> Pike.SeedOK(r, pos, prev, next)

def Coherent(r: Pike.Runner) -> Data:
  Pike.Runner{_, _, lead, asc} = r
  {asc == R.asc(lead) : Maybe<&2, R.Asc>}

def idle.ref(+f: Nat, +src: Source, eng: Pike.Engine, +start: Maybe<&2, List<&2, R.Inst>>, +sets: List<&2, R.Inst>,
    +m: R.Asc, +s: String, +x: U32, +p: U32, +j: U32, +ref: R.Vm,
    same: {observe(Pike.Runner{eng, start, Some{sets}, Some{m}}, x, R.Vm{Nil{}, None{}}) ==
      observe(Pike.Runner{eng, start, Some{sets}, Some{m}}, x, ref) : R.Sc},
    moved: {idle.bytes(f, src, Pike.Runner{eng, start, Some{sets}, Some{m}}, j, x) ==
      output(source.whole(src), Pike.plain.at(s, (p + 1 : U32), x, eng)) : Answer()}) ->
    {idle.bytes(f, src, Pike.Runner{eng, start, Some{sets}, Some{m}}, j, x) ==
      output(source.whole(src), Pike.ref(SCon{Chr{x}, s}, Pike.Runner{eng, start, Some{sets}, Some{m}}, p, ref)) : Answer()}:
  Pike.Engine{+prog, +fuel, +init, +any} = eng
  +eng = {Pike.Engine{prog, fuel, init, any} : Pike.Engine}
  +r = {Pike.Runner{eng, start, Some{sets}, Some{m}} : Pike.Runner}
  +old = Pike.ref(SCon{Chr{x}, s}, r, p, ref)
  +new = Pike.plain.at(s, (p + 1 : U32), x, eng)
  %Equal.sym(BytePike.Answer(), old, new, Pike.ref.next(s, x, eng, start, Some{sets}, Some{m}, p, ref, R.Sc{Nil{}, None{}, False{}}, same)) :
    {idle.bytes(f, src, r, j, x) == output(source.whole(src), _) : Answer()}
  moved

def idle.round(lead: Maybe<&2, List<&2, R.Inst>>, asc: Maybe<&2, R.Asc>, +src: Source, +e: Pike.Engine,
    +start: Maybe<&2, List<&2, R.Inst>>, +f: Nat, +s: String, +x: U32, +p: U32, +j: U32, +d: R.Dc, +ref: R.Vm, ok: Bound(src),
    below: Goal(f, src, Pike.Runner{e, start, lead, asc}), enough: N.le(1n+String.length(s), f), valid: S.scalars(s),
    at: Idle.Position(source.whole(src), s, (p + 1 : U32), j, x), read: Read(src, j, d), off: {j == Cap.offset(source.whole(src), (p + 1 : U32)) : U32},
    head: {R.Dc.char(d) == String.get(s, 0n) : Maybe<&2, Char>}, cursor: Aligned(src, s, (p + 1 : U32), j, d),
    same: {observe(Pike.Runner{e, start, lead, asc}, x, R.Vm{Nil{}, None{}}) == observe(Pike.Runner{e, start, lead, asc}, x, ref) : R.Sc},
    seed: CanSeed(Pike.Runner{e, start, lead, asc}), safe: Pike.SafeLead(lead, asc, s, (p + 1 : U32), x, e),
    shape: {asc == R.asc(lead) : Maybe<&2, R.Asc>}) ->
    {idle.bytes(f, src, Pike.Runner{e, start, lead, asc}, j, x) == output(source.whole(src), Pike.ref(SCon{Chr{x}, s}, Pike.Runner{e, start, lead, asc}, p, ref)) : Answer()}:
  match lead asc:
    case +ls None{}:
      Source{+whole, +len, +limit} = src
      Pike.Engine{+prog, +fuel, +init, +any} = e
      +r = {Pike.Runner{Pike.Engine{prog, fuel, init, any}, start, ls, None{}} : Pike.Runner}
      linear(f, Source{whole, len, limit}, r, s, x, p, j, d, R.Vm{Nil{}, None{}}, ref, below, enough, valid,
        at, read, off, head, cursor, same, seed((p + 1 : U32), Some{Chr{x}}, String.get(s, 0n)))
    case None{} Some{+m}:
      +r = {Pike.Runner{e, start, None{}, Some{m}} : Pike.Runner}
      Empty.absurd({idle.bytes(f, src, r, j, x) == output(source.whole(src), Pike.ref(SCon{Chr{x}, s}, r, p, ref)) : Answer()},
        B.true_ne_false()(Equal.cong(Maybe<&2, R.Asc>, Bool, a => Maybe.is_some(&2, R.Asc, a), Some{m}, None{}, shape)))
    case Some{+sets} Some{+m}:
      idle.ref(f, src, e, start, sets, m, s, x, p, j, ref, same,
        skip.next(f, src, e, start, sets, m, s, x, (p + 1 : U32), j, d, ok, below, enough, valid,
          at, read, head, cursor, safe, seed))

def round(+f: Nat, src: Source, r: Pike.Runner, +s: String, +x: U32, +p: U32, +i: U32, +w: U32, +d: R.Dc, st: R.Vm, +ref: R.Vm,
    ok: Bound(src), below: Goal(f, src, r), enough: N.le(1n+String.length(s), f), valid: S.scalars(s),
    at: Idle.Position(source.whole(src), s, (p + 1 : U32), (i + w : U32), x), read: Read(src, (i + w : U32), d),
    off: {(i + w : U32) == Cap.offset(source.whole(src), (p + 1 : U32)) : U32},
    head: {R.Dc.char(d) == String.get(s, 0n) : Maybe<&2, Char>}, cursor: Aligned(src, s, (p + 1 : U32), (i + w : U32), d),
    same: {observe(r, x, st) == observe(r, x, ref) : R.Sc},
    seed: CanSeed(r), safe: Pike.LeadOK(r, s, (p + 1 : U32), x), shape: Coherent(r)) ->
    {packed(1n+f, source.whole(src), source.len(src), i, R.Dc{x, w}, r, st) ==
      output(source.whole(src), Pike.ref(SCon{Chr{x}, s}, r, p, ref)) : Answer()}:
  Source{+whole, +len, +limit} = src
  Pike.Runner{Pike.Engine{+prog, +fuel, +init, +any}, +start, +lead, +asc} = r
  match st:
    case R.Vm{Nil{}, Some{+caps}}:
      +e = {Pike.Engine{prog, fuel, init, any} : Pike.Engine}
      Equal.cong(BytePike.Answer(), Answer(), output(whole), Some{caps},
        Pike.ref(SCon{Chr{x}, s}, Pike.Runner{e, start, lead, asc}, p, ref),
        Pike.ref.saved(s, x, e, start, lead, asc, p, ref, caps, same))
    case R.Vm{Nil{}, None{}}:
      idle.round(lead, asc, Source{whole, len, limit}, Pike.Engine{prog, fuel, init, any}, start, f, s, x, p, (i + w : U32), d, ref,
        ok, below, enough, valid, at, read, off, head, cursor, same, seed, safe, shape)
    case R.Vm{Con{+th, +rest}, +best}:
      +r0 = {Pike.Runner{Pike.Engine{prog, fuel, init, any}, start, lead, asc} : Pike.Runner}
      linear(f, Source{whole, len, limit}, r0, s, x, p, (i + w : U32), d, R.Vm{Con{th, rest}, best}, ref, below,
        enough, valid, at, read, off, head, cursor, same, seed((p + 1 : U32), Some{Chr{x}}, String.get(s, 0n)))

def cons(+f: Nat, src: Source, +r: Pike.Runner, +s: String, +x: U32, +p: U32, +i: U32, +d: R.Dc, +st: R.Vm, +ref: R.Vm,
    +ok: Bound(src), below: Goal(f, src, r), enough: N.le(1n+String.length(s), f), valid: S.scalars(SCon{Chr{x}, s}),
    +at: At(source.whole(src), SCon{Chr{x}, s}, p, i), read: Read(src, i, d), cursor: Aligned(src, SCon{Chr{x}, s}, p, i, d),
    same: {observe(r, x, st) == observe(r, x, ref) : R.Sc},
    seed: CanSeed(r), safe: Pike.LeadOK(r, s, (p + 1 : U32), x), shape: Coherent(r)) ->
    {packed(1n+f, source.whole(src), source.len(src), i, d, r, st) ==
      output(source.whole(src), Pike.ref(SCon{Chr{x}, s}, r, p, ref)) : Answer()}:
  Source{+whole, +len, +limit} = src
  (+fit, (+bytes, (code, (_, packed_input)))) = ok
  (valid_x, +valid_s) = valid
  (+w, (+here, (off, (+dc, (rd, (head, rest)))))) = cursor
  +src0 = {Source{whole, len, limit} : Source}
  +read0 : Read(src0, i, R.Dc{x, w}) = (%here : Read(src0, i, _); read)
  +eq = width(whole, x, s, len, p, i, w, limit, fit, bytes, packed_input, at, (valid_x, valid_s), read0)
  next : Idle.Position(whole, s, (p + 1 : U32), (i + w : U32), x) = (
    %Equal.sym(U32, w, R.u8w(x), eq) : Idle.Position(whole, s, (p + 1 : U32), (i + _ : U32), x)
    advance(whole, x, s, p, i, limit, fit, bytes, code, at))
  %Equal.sym(R.Dc, d, R.Dc{x, w}, here) :
    {packed(1n+f, whole, len, i, _, r, st) == output(whole, Pike.ref(SCon{Chr{x}, s}, r, p, ref)) : Answer()}
  round(f, src0, r, s, x, p, i, w, dc, st, ref, ok, below, enough, valid_s, next, rd, off, head, rest, same, seed, safe, shape)

def step(+f: Nat, +src: Source, +r: Pike.Runner, ok: Bound(src), below: Goal(f, src, r), seed: CanSeed(r),
    lead: @s:String -> @p:U32 -> @q:U32 -> Pike.LeadOK(r, s, p, q), shape: Coherent(r),
    +s: String, +p: U32, +i: U32, +d: R.Dc, +st: R.Vm, +ref: R.Vm,
    enough: N.le(1n+String.length(s), 1n+f), valid: S.scalars(s), at: At(source.whole(src), s, p, i), read: Read(src, i, d),
    cursor: Aligned(src, s, p, i, d), same: {Pike.observed(st, r, String.get(s, 0n)) == Pike.observed(ref, r, String.get(s, 0n)) : R.Sc}) ->
    {packed(1n+f, source.whole(src), source.len(src), i, d, r, st) == output(source.whole(src), Pike.ref(s, r, p, ref)) : Answer()}:
  Source{+whole, +len, +limit} = src
  match s:
    case SNil{}:
      eof(f, whole, len, p, i, d, r, st, ref, cursor, same)
    case SCon{Chr{+x}, +tail}:
      cons(f, Source{whole, len, limit}, r, tail, x, p, i, d, st, ref, ok, below, enough, valid, at, read, cursor, same,
        seed, lead(tail, (p + 1 : U32), x), shape)

def loop(+f: Nat, src: Source, +pat: String, +re: R.Regex, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    +ok: Bound(src), +proved: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    +shape: Coherent(Pike.runner(re, init, any))) -> Goal(f, src, Pike.runner(re, init, any)):
  match f src:
    case 0n Source{+whole, +len, _}:
      +s => +p => +i => +d => +st => +ref => enough => valid => at => rd => cursor => same =>
        Empty.absurd({packed(0n, whole, len, i, d, Pike.runner(re, init, any), st) ==
          output(whole, Pike.ref(s, Pike.runner(re, init, any), p, ref)) : Answer()}, B.false_ne_true()(enough))
    case 1n+g Source{+whole, +len, +lim}:
      step(g, Source{whole, len, lim}, Pike.runner(re, init, any), ok,
        loop(g, Source{whole, len, lim}, pat, re, init, any, ok, proved, shape),
        p => prev => next => Pike.seed.for(pat, re, p, prev, next, init, any, proved),
        s => p => q => Pike.lead.for(pat, re, s, p, q, init, any, proved), shape)

def Compiled(re: Maybe<&2, R.Regex>, +init: List<&2, Maybe<&2, U32>>, +any: Bool) -> Data:
  match re:
    case None{}:
      Unit
    case Some{regex}:
      Coherent(Pike.runner(regex, init, any))

def build(+node: R.Node, +groups: U32, +init: List<&2, Maybe<&2, U32>>, +any: Bool) ->
    Coherent(Pike.runner(R.build(node, groups), init, any)):
  {==}

def compile.fin(st: R.Ps, +init: List<&2, Maybe<&2, U32>>, +any: Bool) -> Compiled(R.compile.fin(st), init, any):
  match st:
    case R.PsFail{}:
      Unit{}
    case R.Ps{groups, _, stack, alts, cur}:
      match stack:
        case Nil{}:
          build(R.alt.go(alts, R.seq(cur)), groups, init, any)
        case Con{_, _}:
          Unit{}

def compile.parse(ts: Maybe<&2, List<&2, R.Tok>>, +init: List<&2, Maybe<&2, U32>>, +any: Bool) ->
    Compiled(R.compile.parse(ts), init, any):
  match ts:
    case None{}:
      Unit{}
    case Some{toks}:
      compile.fin(R.parse(toks, R.Ps{1, False{}, Nil{}, Nil{}, Nil{}}), init, any)

# The whole shipped Pike loop (including its real byte skips and seeds)
# preserves the canonical scalar Pike result for every aligned state.
def compiled.loop(+f: Nat, src: Source, +pat: String, +re: R.Regex, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    ok: Bound(src), +proof: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) -> Goal(f, src, Pike.runner(re, init, any)):
  shape : Coherent(Pike.runner(re, init, any)) = (
    %proof : Compiled(_, init, any)
    compile.parse(R.lex.tokens(pat), init, any))
  loop(f, src, pat, re, init, any, ok, proof, shape)

def entry.fuel(+len: U32) -> Nat:
  Nat.add(U32.to_nat((len - 0 : U32)), 2n)

def entry.bytes(src: Source, r: Pike.Runner) -> Answer():
  Source{+whole, len, _} = src
  Pike.Runner{Pike.Engine{prog, fuel, init, any}, start, _, asc} = r
  R.exec.bytes.go.if(False{}, len, 0, T.reify(U32, Idle.tree(whole)), prog, fuel, Cap.offsets(whole, init), start, asc, any, 0n)

def entry.ref(src: Source, r: Pike.Runner) -> BytePike.Answer():
  Source{+whole, _, _} = src
  Pike.Runner{Pike.Engine{prog, fuel, init, any}, _, _, _} = r
  R.exec.pike(whole, 0, U32.from_nat(String.length(whole)), prog, fuel, init, None{}, None{}, None{}, any)

def entry.seed(+whole: String, r: Pike.Runner) -> R.Vm:
  Pike.Runner{Pike.Engine{prog, fuel, init, _}, _, _, _} = r
  Align.seed.string(whole, prog, fuel, init, None{})

def entry.plain(src: Source, +r: Pike.Runner) -> BytePike.Answer():
  Source{+whole, _, _} = src
  Pike.ref(whole, r, 0, entry.seed(whole, r))

def entry.ref.agrees(+whole: String, +len: U32, +limit: Nat, r: Pike.Runner,
    fits: N.lt(String.length(whole), L.pow2(32n))) ->
    {entry.ref(Source{whole, len, limit}, r) ==
      Pike.ref(whole, r, 0, entry.seed(whole, r)) : BytePike.Answer()}:
  Pike.Runner{Pike.Engine{prog, fuel, init, any}, _, _, _} = r
  Align.run.pike(whole, prog, fuel, init, None{}, any, fits)

def entry.run(src: Source, r: Pike.Runner, ok: Bound(src), valid: S.scalars(source.whole(src)),
    ready: Align.Ready(source.whole(src), source.whole(src), T.reify(U32, Idle.tree(source.whole(src))), source.len(src), 0, 0),
    go: Goal(entry.fuel(source.len(src)), src, r), seed: Pike.SeedOK(r, 0, None{}, String.get(source.whole(src), 0n))) ->
    {entry.bytes(src, r) == output(source.whole(src), entry.plain(src, r)) : Answer()}:
  Source{+whole, +len, +limit} = src
  Pike.Runner{Pike.Engine{+prog, +fuel, +init, +any}, +start, +lead, +asc} = r
  (_, (_, (_, (size, _)))) = ok
  (+d, (+read, (head, cursor))) = ready
  -a = T.reify(U32, Idle.tree(whole))
  +r0 = {Pike.Runner{Pike.Engine{prog, fuel, init, any}, start, lead, asc} : Pike.Runner}
  +f = entry.fuel(len)
  +seeded = Align.seed.string(whole, prog, fuel, init, start)
  +ref = Align.seed.string(whole, prog, fuel, init, None{})
  +bi = Cap.offsets(whole, init)
  %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, 0), (a, d), read) :
    {R.runb(f, R.rb.seed(_, 0, prog, fuel, bi, start), len, prog, fuel, bi, start, asc, any) ==
      output(whole, entry.plain(Source{whole, len, limit}, r0)) : Answer()}
  %Align.seed.agrees(whole, d, prog, fuel, init, start, head) :
    {R.runb(f, R.Rb{a, 0, d, _}, len, prog, fuel, bi, start, asc, any) == output(whole, entry.plain(Source{whole, len, limit}, r0)) : Answer()}
  go(whole, 0, 0, d, seeded, ref, Align.fuel.byte(whole, len, size), valid, (SNil{}, ({==}, ({==}, {==}))), read, cursor, seed)

def input.ready(src: Source, ok: Bound(src), valid: S.scalars(source.whole(src))) ->
    Align.Ready(source.whole(src), source.whole(src), T.reify(U32, Idle.tree(source.whole(src))), source.len(src), 0, 0):
  Source{+whole, +len, +limit} = src
  (fit, (bytes, (code, (_, packed_input)))) = ok
  Align.ready(whole, whole, SNil{}, Idle.tree(whole), len, 0, 0, limit, fit, bytes, code, packed_input, {==}, {==}, {==}, valid)

def entry.cast.with(+src: Source, +r: Pike.Runner, eq: {entry.ref(src, r) == entry.plain(src, r) : BytePike.Answer()},
    agree: {entry.bytes(src, r) == output(source.whole(src), entry.plain(src, r)) : Answer()}) ->
    {entry.bytes(src, r) == output(source.whole(src), entry.ref(src, r)) : Answer()}:
  %Equal.sym(BytePike.Answer(), entry.ref(src, r), entry.plain(src, r), eq) :
    {entry.bytes(src, r) == output(source.whole(src), _) : Answer()}
  agree

def entry.cast(src: Source, +r: Pike.Runner, ok: Bound(src),
    agree: {entry.bytes(src, r) == output(source.whole(src), entry.plain(src, r)) : Answer()}) ->
    {entry.bytes(src, r) == output(source.whole(src), entry.ref(src, r)) : Answer()}:
  Source{+whole, +len, +limit} = src
  (fit, (_, (code, _))) = ok
  +s = {Source{whole, len, limit} : Source}
  entry.cast.with(s, r, entry.ref.agrees(whole, len, limit, r,
    N.lt_of_lt_of_le(String.length(whole), limit, L.pow2(32n), code, fit)), agree)

# The packed Pike entry with production fuel keeps its prefix skips and
# agrees with the canonical String Pike entry on actual encoded input.
def entry(+src: Source, +pat: String, +re: R.Regex, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    +ok: Bound(src), +valid: S.scalars(source.whole(src)), +proof: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) ->
    {entry.bytes(src, Pike.runner(re, init, any)) == output(source.whole(src), entry.ref(src, Pike.runner(re, init, any))) : Answer()}:
  +r = Pike.runner(re, init, any)
  entry.cast(src, r, ok,
    entry.run(src, r, ok, valid, input.ready(src, ok, valid),
      compiled.loop(entry.fuel(source.len(src)), src, pat, re, init, any, ok, proof),
      Pike.seed.for(pat, re, 0, None{}, String.get(source.whole(src), 0n), init, any, proof)))
