import Base
import bend-mathlib@0.8.0.0/bool.bend as B
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Packed
import ./byte-pike-run-proof.bend as Input
import ./capture-burst-proof.bend as Burst
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-induct-proof.bend as Induct
import ./capture-proof.bend as Cap
import ./pike-skip-proof.bend as Pike
import ../lemmas/array.bend as T
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/nat.bend as N

def buf(+src: Input.Source) -> Array<U32>:
  T.reify(U32, Packed.tree(Input.source.whole(src)))

def At(+f: Nat, +fix: Loop.Fixed, +i: U32, +w: U32, +p: U32, +d: U32, +tail: String, +dc: R.Dc) -> Type:
  {(i + w : U32) == Cap.offset(Input.source.whole(Loop.source(fix)), (p + 1 : U32)) : U32} &
    Induct.Cursor(f, Loop.source(fix), SCon{Chr{d}, tail}, (p + 1 : U32), (i + w : U32), dc)
def Found(+f: Nat, +fix: Loop.Fixed, +c: U32, +st: R.Vm, +want: Warm.LiveAnswer(), -out: Array<U32> & U32) -> Type:
  &i:U32 -> &w:U32 -> &p:U32 -> &d:U32 -> &dw:U32 -> &tail:String ->
    {out == (buf(Loop.source(fix)), (i + w : U32)) : Array<U32> & U32} &
    {Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(fix), p, st) == want : Warm.LiveAnswer()} &
    Input.Read(Loop.source(fix), (i + w : U32), R.Dc{d, dw}) & At(f, fix, i, w, p, d, tail, R.Dc{d, dw})

def start(+f: Nat, fix: Loop.Fixed, +i: U32, +w: U32, +p: U32, +d: U32, +tail: String, +dc: R.Dc, +c: U32, +st: R.Vm,
    +want: Warm.LiveAnswer(), same: {Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(fix), p, st) == want : Warm.LiveAnswer()},
    here: At(f, fix, i, w, p, d, tail, dc)) -> Found(f, fix, c, st, want, (buf(Loop.source(fix)), (i + w : U32))):
  Loop.Fixed{Input.Source{+whole, +len, +limit}, +env, +init, +first, +lead, +asc, +cap, +dep} = fix
  (off, (budget, (valid, (at, (rd, (+dw, (+eq, rest))))))) = here
  +src = {Input.Source{whole, len, limit} : Input.Source}
  +read : Input.Read(src, (i + w : U32), R.Dc{d, dw}) = (%eq : Input.Read(src, (i + w : U32), _); rd)
  (i, w, p, d, dw, tail, {==}, same, read, off, budget, valid, at, read, dw, {==}, rest)

def run(+n: Nat, +src: Input.Source, +prev: U32, +j: U32, +c: U32, +dc: R.Dc) -> Array<U32> & U32:
  R.burst.scan(1n+n, True{}, (buf(src), dc), prev, j, Input.source.len(src), c)

def end(fuel: Nat, yes: Bool, +src: Input.Source, +j: U32, +k: U32, +c: U32) ->
    {R.burst.scan(fuel, yes, (buf(src), R.DEnd{}), j, k, Input.source.len(src), c) == (buf(src), j) : Array<U32> & U32}:
  match fuel yes:
    case 0n _:
      {==}
    case 1n+_ True{}:
      {==}
    case 1n+_ False{}:
      {==}

def terminal(+n: Nat, +yes: Bool, +src: Input.Source, +j: U32, +k: U32, +c: U32, next: R.Dc,
    head: {R.Dc.char(next) == None{} : Maybe<&2, Char>}) ->
    {R.burst.scan(n, yes, (buf(src), next), j, k, Input.source.len(src), c) == (buf(src), j) : Array<U32> & U32}:
  match next:
    case R.DEnd{}:
      end(n, yes, src, j, k, c)
    case R.Dc{+d, +w}:
      +bad : Empty = B.false_ne_true()((%head : {Maybe.is_some(&2, Char, _) == True{} : Bool}; {==}))
      Empty.absurd({R.burst.scan(n, yes, (buf(src), R.Dc{d, w}), j, k, Input.source.len(src), c) == (buf(src), j) : Array<U32> & U32}, bad)

def halt(+n: Nat, +f: Nat, fix: Loop.Fixed, +prev: U32, +i: U32, +w: U32, +p: U32, +d: U32, +tail: String, +dc: R.Dc, +c: U32, +st: R.Vm,
    +want: Warm.LiveAnswer(), same: {Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(fix), p, st) == want : Warm.LiveAnswer()},
    here: At(f, fix, i, w, p, d, tail, dc),
    done: (@+k:U32 -> @+next:R.Dc -> {R.Dc.char(next) == String.get(tail, 0n) : Maybe<&2, Char>} ->
      {R.burst.scan(n, U32.is_eq(d, c), (buf(Loop.source(fix)), next), (i + w : U32), k, Input.source.len(Loop.source(fix)), c) == (buf(Loop.source(fix)), (i + w : U32)) : Array<U32> & U32})) ->
    Found(f, fix, c, st, want, run(n, Loop.source(fix), prev, (i + w : U32), c, dc)):
  Loop.Fixed{Input.Source{+whole, +len, +lim}, +env, +init, +first, +lead, +asc, +cap, +dep} = fix
  (off, (budget, (valid, (at, (rd, (+dw, (+eq, (offset, (+next, (+read, (+head, rest))))))))))) = here
  +s = {Input.Source{whole, len, lim} : Input.Source}
  +fix0 = {Loop.Fixed{s, env, init, first, lead, asc, cap, dep} : Loop.Fixed}
  +j = (i + w : U32)
  +k = (j + dw : U32)
  +out : {run(n, s, prev, j, c, dc) == (buf(s), j) : Array<U32> & U32} =
    (%Equal.sym(R.Dc, dc, R.Dc{d, dw}, eq) : {run(n, s, prev, j, c, _) == (buf(s), j) : Array<U32> & U32};
     %Equal.sym(Array<U32> & R.Dc, R.dec(buf(s), len, k), (buf(s), next), read) :
       {R.burst.scan(n, U32.is_eq(d, c), _, j, k, len, c) == (buf(s), j) : Array<U32> & U32};
     done(k, next, head))
  %Equal.sym(Array<U32> & U32, run(n, s, prev, j, c, dc), (buf(s), j), out) : Found(f, fix0, c, st, want, _)
  start(f, fix0, i, w, p, d, tail, dc, c, st, want, same, (off, budget, valid, at, rd, dw, eq, offset, next, read, head, rest))

def unpack(src: Input.Source, +k: U32, +next: R.Dc, rd: Input.Read(src, k, next)) ->
    {R.dec(buf(src), Input.source.len(src), k) == (buf(src), next) : Array<U32> & R.Dc}:
  Input.Source{_, _, _} = src
  rd

def forward(+n: Nat, +f: Nat, +fix: Loop.Fixed, +prev: U32, +j: U32, +p: U32, +e: U32, +tail: String, +dc: R.Dc, +c: U32, +st: R.Vm,
    +want: Warm.LiveAnswer(), +test: {U32.is_eq(c, c) == True{} : Bool},
    moved: Induct.Moved(f, Loop.source(fix), SCon{Chr{e}, tail}, c, (p + 1 : U32), j, dc),
    more: (@+w:U32 -> @+next:R.Dc -> At(f, fix, j, w, (p + 1 : U32), e, tail, next) ->
      Found(f, fix, c, st, want, run(n, Loop.source(fix), j, (j + w : U32), c, next)))) ->
    Found(f, fix, c, st, want, run(1n+n, Loop.source(fix), prev, j, c, dc)):
  (+w, (eq, (+next, ((budget, (valid, (at, (+rd, rest)))), (_, (off, _)))))) = moved
  +s = Loop.source(fix)
  +len = Input.source.len(s)
  +k = (j + w : U32)
  %Equal.sym(R.Dc, dc, R.Dc{c, w}, eq) : Found(f, fix, c, st, want, run(1n+n, s, prev, j, c, _))
  %Equal.sym(Bool, U32.is_eq(c, c), True{}, test) : Found(f, fix, c, st, want, R.burst.scan(1n+n, _, R.dec(buf(s), len, k), j, k, len, c))
  %Equal.sym(Array<U32> & R.Dc, R.dec(buf(s), len, k), (buf(s), next), unpack(s, k, next, rd)) : Found(f, fix, c, st, want, R.burst.scan(1n+n, True{}, _, j, k, len, c))
  more(w, next, (off, budget, valid, at, rd, rest))
def shift(+n: Nat, +f: Nat, +fix: Loop.Fixed, +prev: U32, +i: U32, +w: U32, +p: U32, +e: U32, +tail: String, +dc: R.Dc, +c: U32, +st: R.Vm,
    +want: Warm.LiveAnswer(), test: {U32.is_eq(c, c) == True{} : Bool}, bounds: Input.Bound(Loop.source(fix)),
    here: At(f, fix, i, w, p, c, SCon{Chr{e}, tail}, dc),
    more: (@+dw:U32 -> @+next:R.Dc -> At(f, fix, (i + w : U32), dw, (p + 1 : U32), e, tail, next) ->
      Found(f, fix, c, st, want, run(n, Loop.source(fix), (i + w : U32), ((i + w) + dw : U32), c, next)))) ->
    Found(f, fix, c, st, want, run(1n+n, Loop.source(fix), prev, (i + w : U32), c, dc)):
  (_, (budget, (valid, (at, (read, aligned))))) = here
  +s = {SCon{Chr{e}, tail} : String}
  +k : Nat = 1n+String.length(s)
  forward(n, f, fix, prev, (i + w : U32), p, e, tail, dc, c, st, want, test,
    Induct.moved(f, Loop.source(fix), s, c, (p + 1 : U32), (i + w : U32), dc, bounds,
      N.le_trans(k, 1n+k, f, N.le_of_lt(k, 1n+k, N.lt_succ_self(k)), budget), valid, at, read, aligned), more)

def walk(n: Nat, eq: Bool, tail: String, +f: Nat, +fix: Loop.Fixed, +prev: U32, +i: U32, +w: U32, +p: U32, +d: U32, +dc: R.Dc,
    +c: U32, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +want: Warm.LiveAnswer(), +test: {U32.is_eq(d, c) == eq : Bool}, +cert: Burst.Cert<fix, h, xs, best, c>, +bounds: Input.Bound(Loop.source(fix)),
    same: {Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(fix), p, R.Vm{h <> xs, best}) == want : Warm.LiveAnswer()},
    here: At(f, fix, i, w, p, d, tail, dc)) ->
    Found(f, fix, c, R.Vm{h <> xs, best}, want, run(n, Loop.source(fix), prev, (i + w : U32), c, dc)):
  match n eq tail:
    case 0n _ +s:
      halt(0n, f, fix, prev, i, w, p, d, s, dc, c, R.Vm{h <> xs, best}, want, same, here, k => next => head => {==})
    case 1n+ +m False{} +s:
      +src = Loop.source(fix)
      +j = (i + w : U32)
      halt(1n+m, f, fix, prev, i, w, p, d, s, dc, c, R.Vm{h <> xs, best}, want, same, here, k => next => head =>
        (%Equal.sym(Bool, U32.is_eq(d, c), False{}, test) : {R.burst.scan(1n+m, _, (buf(src), next), j, k, Input.source.len(src), c) == (buf(src), j) : Array<U32> & U32}; {==}))
    case 1n+ +m True{} SNil{}:
      halt(1n+m, f, fix, prev, i, w, p, d, SNil{}, dc, c, R.Vm{h <> xs, best}, want, same, here, k => next => head =>
        terminal(1n+m, U32.is_eq(d, c), Loop.source(fix), (i + w : U32), k, c, next, head))
    case 1n+ +m True{} SCon{Chr{+e}, +s}:
      +j = (i + w : U32)
      +q = (p + 1 : U32)
      +st = {R.Vm{h <> xs, best} : R.Vm}
      +runner = Loop.runner(fix)
      +t = {SCon{Chr{e}, s} : String}
      +equal = Word.eq.word(d, c, test)
      +head = Pike.ref(SCon{Chr{c}, SCon{Chr{c}, t}}, runner, p, st)
      +later = Pike.ref(SCon{Chr{c}, t}, runner, q, st)
      +step = Burst.step(fix, h, xs, best, c, cert, p, e, s)
      shift(m, f, fix, prev, i, w, p, e, s, dc, c, st, want,
        (%equal : {U32.is_eq(_, c) == True{} : Bool}; test), bounds, (%equal : At(f, fix, i, w, p, _, t, dc); here),
        dw => next => rest => walk(m, U32.is_eq(e, c), s, f, fix, j, j, dw, q, e, next, c, h, xs, best, want, {==}, cert, bounds,
          Equal.trans(Warm.LiveAnswer(), later, head, want, Equal.sym(Warm.LiveAnswer(), head, later, step),
            (%equal : {Pike.ref(SCon{Chr{c}, SCon{Chr{_}, t}}, runner, p, st) == want : Warm.LiveAnswer()}; same)), rest))

def select(ok: Bool, +f: Nat, +fix: Loop.Fixed, +i: U32, +w: U32, +p: U32, +d: U32, +tail: String, +dc: R.Dc,
    +c: U32, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    bounds: Input.Bound(Loop.source(fix)), here: At(f, fix, i, w, p, d, tail, dc),
    certify: ({ok == True{} : Bool} -> Burst.Cert<fix, h, xs, best, c>)) ->
    Found(f, fix, c, R.Vm{h <> xs, best}, Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(fix), p, R.Vm{h <> xs, best}),
      R.burst.run(ok, buf(Loop.source(fix)), (i + w : U32), Input.source.len(Loop.source(fix)), c, dc, f)):
  match ok:
    case False{}:
      +st = {R.Vm{h <> xs, best} : R.Vm}
      start(f, fix, i, w, p, d, tail, dc, c, st, Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(fix), p, st), {==}, here)
    case True{}:
      +st = {R.Vm{h <> xs, best} : R.Vm}
      +j = (i + w : U32)
      walk(f, U32.is_eq(d, c), tail, f, fix, j, i, w, p, d, dc, c, h, xs, best,
        Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(fix), p, st), {==}, certify({==}), bounds, {==}, here)
