import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Packed
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-restart-proof.bend as Restart
import ./byte-position-proof.bend as Position
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Cold
import ./capture-loop-entry-proof.bend as Entry
import ./capture-idle-cache-proof.bend as Idle
import ./capture-idle-step-proof.bend as Loop
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-start-proof.bend as Start
import ./pike-skip-proof.bend as Pike
import ./capture-round-answer-proof.bend as Answer
import ./capture-proof.bend as Cap
import ./utf8-aligned-proof.bend as Align
import ../encoding/utf8-spec.bend as S
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def seeded(+env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +s: String, +p: U32, +prior: Maybe<&2, Char>) -> R.Vm:
  Pike.seeded(start, Cold.program(env), Cold.fuel(env), p, prior, String.get(s, 0n), init)

def canonical(+fix: Loop.Fixed, +s: String, +p: U32, +a: R.Vm, +b: R.Vm, -actual: Input.Answer(),
    ran: {actual == Loop.model(fix, s, p, a) : Input.Answer()},
    seed: {Pike.observed(a, Loop.runner(fix), String.get(s, 0n)) == Pike.observed(b, Loop.runner(fix), String.get(s, 0n)) : R.Sc}) ->
    {actual == Loop.model(fix, s, p, b) : Input.Answer()}:
  +r = Loop.runner(fix)
  Equal.trans(Input.Answer(), actual, Loop.model(fix, s, p, a), Loop.model(fix, s, p, b), ran,
    Equal.cong(Answer.Answer(), Input.Answer(), Input.output(Loop.whole(fix)), Pike.ref(s, r, p, a), Pike.ref(s, r, p, b),
      Answer.congruent(s, r, p, a, b, seed)))

def cached(+src: Input.Source, +i: U32, env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +asc: Maybe<&2, R.Asc>) -> Input.Answer():
  Start.start(Input.source.len(src), i, T.reify(U32, Packed.tree(Input.source.whole(src))), env, Cap.offsets(Input.source.whole(src), init), start, asc)

def begin.decoded(src: Input.Source, env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +lim: Nat, limit: {lim == L.pow2(31n) : Nat}, fits: N.lt(Cold.fuel(env), lim),
    first: Idle.FirstSet(start, Cold.program(env), Cold.fuel(env)), bounds: Input.Bound(src), valid: S.scalars(Input.source.whole(src)),
    decoded: Align.Ready(Input.source.whole(src), Input.source.whole(src), T.reify(U32, Packed.tree(Input.source.whole(src))), Input.source.len(src), 0, 0),
    goal: Induct.Goal(Restart.rounds(Input.source.len(src), 0), Entry.start.fixed(src, env, init, start, lead, asc))) ->
    {cached(src, 0, env, init, start, asc) == Loop.model(Entry.start.fixed(src, env, init, start, lead, asc), Input.source.whole(src), 0,
      seeded(env, init, start, Input.source.whole(src), 0, None{})) : Input.Answer()}:
  Input.Source{+whole, +len, +max} = src
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  (_, (_, (_, (size, _)))) = bounds
  (+d, (+read, (head, aligned))) = decoded
  +x = {Input.Source{whole, len, max} : Input.Source}
  +e = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = Entry.start.fixed(x, e, init, start, lead, asc)
  +st = seeded(e, init, start, whole, 0, None{})
  -a = Entry.buffer(k)
  +bi = Cap.offsets(whole, init)
  -readback = R.rb.seed((a, d), 0, prog, fuel, bi, start)
  link : {R.rb.seed(R.dec(a, len, 0), 0, prog, fuel, bi, start) == Entry.input(k, 0, d, st) : R.Rb} =
    Equal.trans(R.Rb, R.rb.seed(R.dec(a, len, 0), 0, prog, fuel, bi, start), readback, Entry.input(k, 0, d, st),
      Equal.cong(Array<U32> & R.Dc, R.Rb, r => R.rb.seed(r, 0, prog, fuel, bi, start), R.dec(a, len, 0), (a, d), read),
      Equal.cong(R.Vm, R.Rb, v => R.Rb{a, 0, d, v},
        Pike.seeded(start, prog, fuel, 0, None{}, R.Dc.char(d), bi), Cap.vm.state(Cap.Utf8Offsets{whole}, st),
        Equal.sym(R.Vm, Cap.vm.state(Cap.Utf8Offsets{whole}, st), Pike.seeded(start, prog, fuel, 0, None{}, R.Dc.char(d), bi),
          Align.seed.agrees(whole, d, prog, fuel, init, start, head))))
  Entry.started(x, e, init, start, lead, asc, whole, 0, 0, d, st, lim, limit, fits, first, link,
    (Align.fuel.byte(whole, len, size), (valid, ((SNil{}, ({==}, ({==}, {==}))), (read, aligned)))), goal)

# With the real previous scalar, both engines seed the same frontier up to byte offsets.
def after.decoded(src: Input.Source, env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +s: String, +p: U32, +i: U32, +c: U32, +lim: Nat, limit: {lim == L.pow2(31n) : Nat},
    fits: N.lt(Cold.fuel(env), lim), first: Idle.FirstSet(start, Cold.program(env), Cold.fuel(env)),
    bounds: Input.Bound(src), valid: S.scalars(s), +at: Packed.Position(Input.source.whole(src), s, p, i, c),
    decoded: Align.Ready(Input.source.whole(src), s, T.reify(U32, Packed.tree(Input.source.whole(src))), Input.source.len(src), p, i),
    goal: Induct.Goal(Restart.rounds(Input.source.len(src), i), Entry.start.fixed(src, env, init, start, lead, asc))) ->
    {cached(src, i, env, init, start, asc) == Loop.model(Entry.start.fixed(src, env, init, start, lead, asc), s, p,
      Pike.seeded(start, Cold.program(env), Cold.fuel(env), p, Some{Chr{c}}, String.get(s, 0n), init)) : Input.Answer()}:
  Input.Source{+whole, +len, +max} = src
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  (+fit, (+bytes, (code, (size, packed)))) = bounds
  (+d, (+read, (head, aligned))) = decoded
  +x = {Input.Source{whole, len, max} : Input.Source}
  +e = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = Entry.start.fixed(x, e, init, start, lead, asc)
  +st = Pike.seeded(start, prog, fuel, p, Some{Chr{c}}, String.get(s, 0n), init)
  +anchor = Input.at.idle(whole, s, p, i, c, at)
  remaining = Restart.remaining(len, i, String.length(S.encode(s)), Position.counted(x, s, p, i, (fit, (bytes, (code, (size, packed)))), anchor))
  -a = Entry.buffer(k)
  +bi = Cap.offsets(whole, init)
  link : {R.rb.seed(R.dec(a, len, i), i, prog, fuel, bi, start) == Entry.input(k, i, d, st) : R.Rb} =
    (%Equal.sym(Array<U32> & R.Dc, R.dec(a, len, i), (a, d), read) : {R.rb.seed(_, i, prog, fuel, bi, start) == Entry.input(k, i, d, st) : R.Rb};
      Packed.seed.at(whole, s, p, i, c, d, max, fit, bytes, prog, fuel, init, start, head, at))
  Entry.started(x, e, init, start, lead, asc, s, p, i, d, st, lim, limit, fits, first, link,
    (Restart.enough(len, i, s, remaining), (valid, (anchor, (read, aligned)))), goal)

def begin(+src: Input.Source, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +lim: Nat, limit: {lim == L.pow2(31n) : Nat}, fits: N.lt(Cold.fuel(env), lim),
    first: Idle.FirstSet(start, Cold.program(env), Cold.fuel(env)), +bounds: Input.Bound(src), +valid: S.scalars(Input.source.whole(src)),
    seed: Pike.SeedOK(Loop.runner(Entry.start.fixed(src, env, init, start, lead, asc)), 0, None{}, String.get(Input.source.whole(src), 0n)),
    goal: Induct.Goal(Restart.rounds(Input.source.len(src), 0), Entry.start.fixed(src, env, init, start, lead, asc))) ->
    {cached(src, 0, env, init, start, asc) == Input.output(Input.source.whole(src),
      Input.entry.plain(src, Loop.runner(Entry.start.fixed(src, env, init, start, lead, asc)))) : Input.Answer()}:
  Input.Source{+whole, +len, +max} = src
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  +x = {Input.Source{whole, len, max} : Input.Source}
  +e = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = Entry.start.fixed(x, e, init, start, lead, asc)
  canonical(k, whole, 0, seeded(e, init, start, whole, 0, None{}), seeded(e, init, None{}, whole, 0, None{}), cached(x, 0, e, init, start, asc),
    begin.decoded(x, e, init, start, lead, asc, lim, limit, fits, first, bounds, valid, Input.input.ready(x, bounds, valid), goal), seed)

def after(+src: Input.Source, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>,
    +s: String, +p: U32, +i: U32, +c: U32, +lim: Nat, limit: {lim == L.pow2(31n) : Nat}, fits: N.lt(Cold.fuel(env), lim),
    first: Idle.FirstSet(start, Cold.program(env), Cold.fuel(env)),
    +bounds: Input.Bound(src), +valid: S.scalars(s), +at: Packed.Position(Input.source.whole(src), s, p, i, c),
    seed: Pike.SeedOK(Loop.runner(Entry.start.fixed(src, env, init, start, lead, asc)), p, Some{Chr{c}}, String.get(s, 0n)),
    goal: Induct.Goal(Restart.rounds(Input.source.len(src), i), Entry.start.fixed(src, env, init, start, lead, asc))) ->
    {cached(src, i, env, init, start, asc) == Input.output(Input.source.whole(src),
      Restart.model(s, p, c, Loop.runner(Entry.start.fixed(src, env, init, start, lead, asc)))) : Input.Answer()}:
  Input.Source{+whole, +len, +max} = src
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  +x = {Input.Source{whole, len, max} : Input.Source}
  +e = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = Entry.start.fixed(x, e, init, start, lead, asc)
  +prior = {Some{Chr{c}} : Maybe<&2, Char>}
  canonical(k, s, p, seeded(e, init, start, s, p, prior), seeded(e, init, None{}, s, p, prior), cached(x, i, e, init, start, asc),
    after.decoded(x, e, init, start, lead, asc, s, p, i, c, lim, limit, fits, first, bounds, valid, at,
      Restart.ready(x, s, p, i, bounds, valid, Input.at.idle(whole, s, p, i, c, at)), goal), seed)
