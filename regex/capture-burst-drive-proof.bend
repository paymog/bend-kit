import Base
import ./capture-burst-proof.bend as Burst
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-burst-cursor-proof.bend as Walk
import ./capture-cache-table-proof.bend as Cache
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-induct-proof.bend as Induct
import ./capture-proof.bend as Cap
import ./capture-qa-dispatch-proof.bend as Pick
import ./dfa-column-proof.bend as Col
import ./pike-skip-proof.bend as Pike
import ../lemmas/array.bend as T

def resume(+f: Nat, fix: Loop.Fixed, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +c: U32, ar: R.Ar, shift: R.Shift) -> Input.Answer():
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +dep} = fix
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, dep} : Loop.Fixed}
  Live.spin(f, k, R.burst.step(shift, Input.source.len(src), ix, n, row, ar, c, prog, fuel, Cap.offsets(Input.source.whole(src), init), start, any, slots, cap))

def plain(+f: Nat, fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +c: U32,
    +i: U32, +w: U32, +dc: R.Dc, -ar: R.Ar, +flag: Bool, read: Input.Read(Loop.source(fix), (i + w : U32), dc),
    off: {Pick.test(c, row, Live.CacheCap(fix), dc) == False{} : Bool}) ->
    {Loop.iterate(1n+f, fix, Live.live(fix, tab, ix, n, row, i, R.Dc{c, w}, ar, flag)) == Live.once(f, fix, tab, ix, n, row, (i + w : U32), c, ar) : Input.Answer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +dep} = fix
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, dep} : Loop.Fixed}
  +j = (i + w : U32)
  +len = Input.source.len(src)
  -a = Walk.buf(src)
  -t = T.reify(R.Tr, tab)
  -want = Live.once(f, k, tab, ix, n, row, j, c, ar)
  %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, j), (a, dc), Walk.unpack(src, j, dc, read)) :
    {resume(f, k, ix, n, row, c, ar, R.burst(_, t, row, j, len, c, cap, f)) == want : Input.Answer()}
  %Equal.sym(Bool, Pick.test(c, row, cap, dc), False{}, off) :
    {resume(f, k, ix, n, row, c, ar, R.burst.if(_, t, a, row, j, len, c, dc, f)) == want : Input.Answer()}
  {==}

def Below(+f: Nat, +fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +c: U32, -ar: R.Ar, +st: R.Vm) -> Type:
  @+i:U32 -> @+w:U32 -> @+p:U32 -> @+d:U32 -> @+dw:U32 -> @+tail:String ->
    Input.Read(Loop.source(fix), (i + w : U32), R.Dc{d, dw}) ->
    {(i + w : U32) == Cap.offset(Input.source.whole(Loop.source(fix)), (p + 1 : U32)) : U32} ->
    Induct.Cursor(f, Loop.source(fix), SCon{Chr{d}, tail}, (p + 1 : U32), (i + w : U32), R.Dc{d, dw}) ->
    {Live.once(f, fix, tab, ix, n, row, (i + w : U32), c, ar) == Loop.model(fix, SCon{Chr{c}, SCon{Chr{d}, tail}}, p, st) : Input.Answer()}

def found(+f: Nat, fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +c: U32, -ar: R.Ar,
    +st: R.Vm, +want: Warm.LiveAnswer(), -out: Array<U32> & U32, scanned: Walk.Found(f, fix, c, st, want, out),
    below: Below(f, fix, tab, ix, n, row, c, ar, st)) ->
    {resume(f, fix, ix, n, row, c, ar, R.burst.end(out, T.reify(R.Tr, tab))) == Input.output(Loop.whole(fix), want) : Input.Answer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +dep} = fix
  (+i, +w, +p, +d, +dw, +tail, eq, same, read, off, cursor) = scanned
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, dep} : Loop.Fixed}
  +j = (i + w : U32)
  %Equal.sym(Array<U32> & U32, out, (Walk.buf(src), j), eq) :
    {resume(f, k, ix, n, row, c, ar, R.burst.end(_, T.reify(R.Tr, tab))) == Input.output(Loop.whole(k), want) : Input.Answer()}
  %same : {Live.once(f, k, tab, ix, n, row, j, c, ar) == Input.output(Loop.whole(k), _) : Input.Answer()}
  below(i, w, p, d, dw, tail, read, off, cursor)

def cached(+f: Nat, fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +c: U32,
    +i: U32, +w: U32, +p: U32, +d: U32, +dw: U32, +tail: String, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    -ar: R.Ar, +flag: Bool, +tr: R.Tr, dec: Input.Read(Loop.source(fix), (i + w : U32), R.Dc{d, dw}),
    on: {Pick.test(c, row, Live.CacheCap(fix), R.Dc{d, dw}) == True{} : Bool},
    +rd: {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), tr) : Array<R.Tr> & R.Tr},
    +entry: Cache.Entry(tr, rows, n, Live.Engine(fix), row, c), bounds: Input.Bound(Loop.source(fix)),
    here: Walk.At(f, fix, i, w, p, d, tail, R.Dc{d, dw}),
    certify: (Cache.Entry(tr, rows, n, Live.Engine(fix), row, c) -> {R.burst.ok(tr, row) == True{} : Bool} -> Burst.Cert<fix, h, xs, best, c>),
    below: ({Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), tr) : Array<R.Tr> & R.Tr} ->
      Cache.Entry(tr, rows, n, Live.Engine(fix), row, c) -> Below(f, fix, tab, ix, n, row, c, ar, R.Vm{h <> xs, best}))) ->
    {Loop.iterate(1n+f, fix, Live.live(fix, tab, ix, n, row, i, R.Dc{c, w}, ar, flag)) ==
      Loop.model(fix, SCon{Chr{c}, SCon{Chr{d}, tail}}, p, R.Vm{h <> xs, best}) : Input.Answer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +dep} = fix
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, dep} : Loop.Fixed}
  +j = (i + w : U32)
  +len = Input.source.len(src)
  +dc = {R.Dc{d, dw} : R.Dc}
  +st = {R.Vm{h <> xs, best} : R.Vm}
  +s = {SCon{Chr{c}, SCon{Chr{d}, tail}} : String}
  -a = Walk.buf(src)
  -t = T.reify(R.Tr, tab)
  -want = Loop.model(k, s, p, st)
  %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, j), (a, dc), Walk.unpack(src, j, dc, dec)) :
    {resume(f, k, ix, n, row, c, ar, R.burst(_, t, row, j, len, c, cap, f)) == want : Input.Answer()}
  %Equal.sym(Bool, Pick.test(c, row, cap, dc), True{}, on) :
    {resume(f, k, ix, n, row, c, ar, R.burst.if(_, t, a, row, j, len, c, dc, f)) == want : Input.Answer()}
  %Equal.sym(Array<R.Tr> & R.Tr, Array.get(R.Tr, t, Col.offset(row, c)), (t, tr), rd) :
    {resume(f, k, ix, n, row, c, ar, R.burst.read(_, a, row, j, len, c, dc, f)) == want : Input.Answer()}
  found(f, k, tab, ix, n, row, c, ar, st, Pike.ref(s, Loop.runner(k), p, st), R.burst.run(R.burst.ok(tr, row), a, j, len, c, dc, f),
    Walk.select(R.burst.ok(tr, row), f, k, i, w, p, d, tail, dc, c, h, xs, best, bounds, here, certify(entry)), below(rd, entry))
