import Base
import ./regex.bend as R
import ./capture-cache-hit-proof.bend as Hit
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Buffer
import ./capture-idle-cache-proof.bend as Idle
import ./capture-idle-step-proof.bend as Loop
import ./capture-learn-proof.bend as Learn
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-terminal-proof.bend as Term
import ./capture-loop-warm-key-proof.bend as Key
import ./capture-same-proof.bend as Same
import ./capture-spin-refine-proof.bend as Refine
import ./dfa-first-proof.bend as First
import ./pike-skip-proof.bend as Pike
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/bool.bend as B

def same.sources(ops: List<&2, R.Op>, +pc: U32, +pc2: U32, +caps: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>, +ys: List<&2, R.Th>,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +ok: {R.burst.sources(ops) == True{} : Bool}) ->
    {R.replay(ops, R.Th{pc, caps} <> xs, init, pos) == R.replay(ops, R.Th{pc2, caps} <> ys, init, pos) : List<&2, R.Th>}:
  match ops:
    case Nil{}:
      {==}
    case R.Op{+src, +dst, +saves} <> +rest:
      +x = {R.Th{pc, caps} <> xs : List<&2, R.Th>}
      +y = {R.Th{pc2, caps} <> ys : List<&2, R.Th>}
      +z = U32.is_eq(src, 0)
      +tail = R.burst.sources(rest)
      %Equal.sym(U32, src, 0, Word.eq.word(src, 0, B.eq_true_of_and_left(z, tail, ok))) :
        {R.replay(R.Op{_, dst, saves} <> rest, x, init, pos) == R.replay(R.Op{_, dst, saves} <> rest, y, init, pos) : List<&2, R.Th>}
      %Equal.sym(List<&2, R.Th>, R.replay(rest, x, init, pos), R.replay(rest, y, init, pos), same.sources(rest, pc, pc2, caps, xs, ys, init, pos, B.eq_true_of_and_right(z, tail, ok))) :
        {R.Th{dst, R.saves.put(saves, caps, pos)} <> _ == R.replay(R.Op{0, dst, saves} <> rest, y, init, pos) : List<&2, R.Th>}
      {==}

def replay(+ops: List<&2, R.Op>, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32) -> R.Vm:
  R.replay.vm(False{}, 0, ops, st, init, pos, None{}, None{})

def absorb(+pc: U32, +ops: List<&2, R.Op>, +head: U32, +caps: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>, +p: U32, +q: U32,
    ok: {R.burst.sources(ops) == True{} : Bool}) ->
    {replay(R.Op{0, pc, Nil{}} <> ops, replay(R.Op{0, pc, Nil{}} <> ops, R.Vm{R.Th{head, caps} <> xs, best}, init, p), init, q) ==
      replay(R.Op{0, pc, Nil{}} <> ops, R.Vm{R.Th{head, caps} <> xs, best}, init, q) : R.Vm}:
  +before = {R.Th{head, caps} <> xs : List<&2, R.Th>}
  +rest = R.replay(ops, before, init, p)
  %Equal.sym(List<&2, R.Th>, R.replay(ops, R.Th{pc, caps} <> rest, init, q), R.replay(ops, before, init, q), same.sources(ops, pc, head, caps, rest, xs, init, q, ok)) :
    {R.Vm{R.Th{pc, caps} <> _, best} == R.Vm{R.Th{pc, caps} <> R.replay(ops, before, init, q), best} : R.Vm}
  {==}

def cover(start: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +next: Maybe<&2, Char>,
    first: Idle.FirstSet(start, prog, fuel)) -> First.RootCover(start, prog, next):
  match start:
    case None{}:
      Unit{}
    case Some{+sets}:
      +seed = {R.Fs{[0], Nil{}, Nil{}} : R.Fs}
      First.root.cover(Some{sets}, prog, next,
        (%first : First.Report(_, prog, next, [0], Nil{}, Nil{}); First.first(fuel, False{}, prog, next, seed)))

def width(k: R.Sk) -> Nat:
  R.Sk{pcs, _} = k
  List.length(&2, U32, pcs)

def count(xs: List<&2, R.Th>) -> {Same.count(xs) == List.length(&2, U32, R.vm.pcs(xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{_, _}, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, Same.count(t), List.length(&2, U32, R.vm.pcs(t)), count(t))

def shape(+st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +d: U32, tr: R.Tr) -> R.Vm:
  match tr:
    case R.Tr{_, hit, ops, fresh}:
      R.replay.vm(fresh, hit, ops, st, init, pos, start, Some{Chr{d}})
    case _:
      st

def normal(lr: R.Lr, +dst: U32, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +d: U32) ->
    {Learn.replay.lr(lr, st, init, pos, start, Some{Chr{d}}) == shape(st, init, pos, start, d, Hit.normal(lr, dst)) : R.Vm}:
  R.Lr{_, _, _, _} = lr
  {==}

def next(+env: Cache.Machine, +st: R.Vm, +c: U32, +p: U32, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +d: U32, +w: U32, +key: R.Sk, +row: U32, +dst: U32, +pc: U32, +ops: List<&2, R.Op>,
    named: {R.vm.key(st) == key : R.Sk}, exact: {Cache.value(env, key, row, c, dst) == R.Tr{row, 0, R.Op{0, pc, Nil{}} <> ops, False{}} : R.Tr}) ->
    {Warm.next(env, st, c, p, init, start, R.Dc{d, w}) == replay(R.Op{0, pc, Nil{}} <> ops, st, init, p) : R.Vm}:
  R.Vm{+ts, +best} = st
  +v = {R.Vm{ts, best} : R.Vm}
  +lr = Round.real.learn(env, v, c)
  +all = {R.Op{0, pc, Nil{}} <> ops : List<&2, R.Op>}
  +eq = Hit.real.normal(env, v, key, row, c, dst, row, 0, all, False{}, named, exact)
  %eq : {Warm.next(env, v, c, p, init, start, R.Dc{d, w}) == shape(v, init, p, start, d, _) : R.Vm}
  normal(lr, dst, v, init, p, start, d)

def destination(tr: R.Tr) -> U32:
  match tr:
    case R.Tr{dst, _, _, _}:
      dst
    case _:
      0

def dst.eq(lr: R.Lr, +dst: U32, +row: U32, +ops: List<&2, R.Op>, exact: {Hit.normal(lr, dst) == R.Tr{row, 0, ops, False{}} : R.Tr}) ->
    {dst == row : U32}:
  R.Lr{+hit, +xs, _, +fresh} = lr
  Equal.cong(R.Tr, U32, destination, R.Tr{dst, hit, xs, fresh}, R.Tr{row, 0, ops, False{}}, exact)

def scalar(fix: Loop.Fixed, +tail: String, +c: U32, +d: U32, +p: U32, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +last: U32, lastEq: {last == R.seed.id() : U32}, fit: N.le(Same.count(xs), U32.to_nat(last)), code: Refine.Code(Live.Engine(fix)),
    tags: Refine.Tags(Live.Engine(fix)), +first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Buffer.fuel(Live.Engine(fix))),
    +key: R.Sk, +row: U32, +pc: U32, +ops: List<&2, R.Op>, named: {R.vm.key(R.Vm{xs, best}) == key : R.Sk},
    exact: {Cache.value(Live.Engine(fix), key, row, c, row) == R.Tr{row, 0, R.Op{0, pc, Nil{}} <> ops, False{}} : R.Tr}) ->
    {Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(fix), p, R.Vm{xs, best}) ==
      Pike.ref(SCon{Chr{d}, tail}, Loop.runner(fix), (p + 1 : U32), replay(R.Op{0, pc, Nil{}} <> ops, R.Vm{xs, best}, Live.Init(fix), (p + 1 : U32))) : Warm.LiveAnswer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +dep} = fix
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, dep} : Loop.Fixed}
  +st = {R.Vm{xs, best} : R.Vm}
  +q = (p + 1 : U32)
  +after = {Some{Chr{d}} : Maybe<&2, Char>}
  %next(env, st, c, q, init, start, d, 1, key, row, row, pc, ops, named, exact) :
    {Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(k), p, st) == Pike.ref(SCon{Chr{d}, tail}, Loop.runner(k), q, _) : Warm.LiveAnswer()}
  Warm.scalar(k, tail, c, d, 1, p, xs, best, st, last, lastEq, fit, code, tags, cover(start, prog, fuel, after, first),
    First.seed.close(start, prog, fuel, q, Some{Chr{c}}, after, any, init, cover(start, prog, fuel, after, first)), {==})

def fits(+xs: List<&2, R.Th>, +ys: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +key: R.Sk, +last: U32,
    before: {R.vm.key(R.Vm{xs, best}) == key : R.Sk}, after: {R.vm.key(R.Vm{ys, best}) == key : R.Sk},
    fit: N.le(Same.count(xs), U32.to_nat(last))) -> N.le(Same.count(ys), U32.to_nat(last)):
  %Equal.sym(Nat, Same.count(ys), width(R.vm.key(R.Vm{ys, best})), count(ys)) : N.le(_, U32.to_nat(last))
  %Equal.sym(R.Sk, R.vm.key(R.Vm{ys, best}), key, after) : N.le(width(_), U32.to_nat(last))
  %before : N.le(width(_), U32.to_nat(last))
  %count(xs) : N.le(_, U32.to_nat(last))
  fit

def right(+a: Nat, +b: Nat, +x: R.Sk, +y: R.Sk, z: N.lt(a, b) & {x == y : R.Sk}) -> {x == y : R.Sk}:
  (_, eq) = z
  eq

def skip(fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +n: U32, +row: U32, +c: U32, +pc: U32, +ops: List<&2, R.Op>,
    h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +last: U32, +lastEq: {last == R.seed.id() : U32},
    +fit: N.le(Same.count(h <> xs), U32.to_nat(last)), +code: Refine.Code(Live.Engine(fix)), +tags: Refine.Tags(Live.Engine(fix)),
    +first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Buffer.fuel(Live.Engine(fix))),
    inside: {U32.is_lt(row, Live.CacheCap(fix)) == True{} : Bool}, max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(last)),
    +named: {R.vm.key(R.Vm{h <> xs, best}) == T.read(R.Sk, rows, row) : R.Sk}, ok: {R.burst.sources(ops) == True{} : Bool},
    known: Cache.Hot(R.Tr{row, 0, R.Op{0, pc, Nil{}} <> ops, False{}}, rows, n, Live.Engine(fix), row, c),
    +p: U32, +d: U32, +tail: String) ->
    {Pike.ref(SCon{Chr{c}, SCon{Chr{c}, SCon{Chr{d}, tail}}}, Loop.runner(fix), p, R.Vm{h <> xs, best}) ==
      Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(fix), (p + 1 : U32), R.Vm{h <> xs, best}) : Warm.LiveAnswer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +dep} = fix
  R.Th{+head, +caps} = h
  (_, (+dst, (+record, target))) = known
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, dep} : Loop.Fixed}
  +ts = {R.Th{head, caps} <> xs : List<&2, R.Th>}
  +st = {R.Vm{ts, best} : R.Vm}
  +q = (p + 1 : U32)
  +r = (q + 1 : U32)
  +ys = {R.Th{pc, caps} <> R.replay(ops, ts, init, q) : List<&2, R.Th>}
  +out = {R.Vm{ys, best} : R.Vm}
  +key = T.read(R.Sk, rows, row)
  +all = {R.Op{0, pc, Nil{}} <> ops : List<&2, R.Op>}
  +eq = dst.eq(Cache.learned(env, key, c), dst, row, all, Hit.cell.normal(Cache.learned(env, key, c), key, row, dst, row, 0, all, False{}, record))
  +exact : {Cache.value(env, key, row, c, row) == R.Tr{row, 0, all, False{}} : R.Tr} =
    (%eq : {Cache.value(env, key, row, c, _) == R.Tr{row, 0, all, False{}} : R.Tr}; record)
  +same = right(U32.to_nat(row), U32.to_nat(n), R.vm.key(out), key, Term.row.cert(rows, n, row, cap, R.vm.key(out), inside, (%lastEq : N.le(U32.to_nat(cap), U32.to_nat(_)); max),
    Key.replay(rows, n, key, row, prog, fuel, slots, any, st, c, c, q, init, start, last, out, fit,
      next(env, st, c, q, init, start, c, 1, key, row, row, pc, ops, named, exact), named,
      (%eq : Cache.Target(rows, n, env, key, c, _); target))))
  +s = {SCon{Chr{d}, tail} : String}
  +t = {SCon{Chr{c}, s} : String}
  +runner = Loop.runner(k)
  +l = Pike.ref(SCon{Chr{c}, t}, runner, p, st)
  +m = Pike.ref(t, runner, q, out)
  +z = Pike.ref(t, runner, q, st)
  +a = Pike.ref(s, runner, r, replay(all, out, init, r))
  +b = Pike.ref(s, runner, r, replay(all, st, init, r))
  Equal.trans(Warm.LiveAnswer(), l, m, z, scalar(k, s, c, c, p, ts, best, last, lastEq, fit, code, tags, first, key, row, pc, ops, named, exact),
    Equal.trans(Warm.LiveAnswer(), m, a, z, scalar(k, tail, c, d, q, ys, best, last, lastEq, fits(ts, ys, best, key, last, named, same, fit), code, tags, first, key, row, pc, ops, same, exact),
      Equal.trans(Warm.LiveAnswer(), a, b, z,
        Equal.cong(R.Vm, Warm.LiveAnswer(), v => Pike.ref(s, runner, r, v), replay(all, out, init, r), replay(all, st, init, r), absorb(pc, ops, head, caps, xs, best, init, q, r, ok)),
        Equal.sym(Warm.LiveAnswer(), z, b, scalar(k, tail, c, d, q, ts, best, last, lastEq, fit, code, tags, first, key, row, pc, ops, named, exact)))))

type Cert<-fix: Loop.Fixed, -h: R.Th, -xs: List<&2, R.Th>, -best: Maybe<&2, List<&2, Maybe<&2, U32>>>, -c: U32> is Data:
  Cert{rows: T.Tree<R.Sk>, n: U32, row: U32, pc: U32, ops: List<&2, R.Op>, last: U32, lastEq: {last == R.seed.id() : U32},
    fit: N.le(Same.count(h <> xs), U32.to_nat(last)), code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix)),
    first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Buffer.fuel(Live.Engine(fix))),
    inside: {U32.is_lt(row, Live.CacheCap(fix)) == True{} : Bool}, max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(last)),
    named: {R.vm.key(R.Vm{h <> xs, best}) == T.read(R.Sk, rows, row) : R.Sk}, ok: {R.burst.sources(ops) == True{} : Bool},
    known: Cache.Hot(R.Tr{row, 0, R.Op{0, pc, Nil{}} <> ops, False{}}, rows, n, Live.Engine(fix), row, c)}

def step(+fix: Loop.Fixed, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +c: U32,
    cert: Cert<fix, h, xs, best, c>, +p: U32, +d: U32, +tail: String) ->
    {Pike.ref(SCon{Chr{c}, SCon{Chr{c}, SCon{Chr{d}, tail}}}, Loop.runner(fix), p, R.Vm{h <> xs, best}) ==
      Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(fix), (p + 1 : U32), R.Vm{h <> xs, best}) : Warm.LiveAnswer()}:
  Cert{rows, n, row, pc, ops, last, lastEq, fit, code, tags, first, inside, max, named, ok, known} = cert
  skip(fix, rows, n, row, c, pc, ops, h, xs, best, last, lastEq, fit, code, tags, first, inside, max, named, ok, known, p, d, tail)

def certify(tr: R.Tr, +fix: Loop.Fixed, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +c: U32,
    +rows: T.Tree<R.Sk>, +n: U32, +row: U32, +last: U32, lastEq: {last == R.seed.id() : U32},
    fit: N.le(Same.count(h <> xs), U32.to_nat(last)), code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix)),
    first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Buffer.fuel(Live.Engine(fix))),
    inside: {U32.is_lt(row, Live.CacheCap(fix)) == True{} : Bool}, max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(last)),
    named: {R.vm.key(R.Vm{h <> xs, best}) == T.read(R.Sk, rows, row) : R.Sk},
    known: Cache.Entry(tr, rows, n, Live.Engine(fix), row, c), +test: {R.burst.ok(tr, row) == True{} : Bool}) -> Cert<fix, h, xs, best, c>:
  match tr:
    case R.Tr{+dst, +hit, Con{R.Op{+src, +pc, Nil{}}, +ops}, False{}}:
      +a = U32.is_eq(dst, row)
      +b = U32.is_eq(hit, 0)
      +z = U32.is_eq(src, 0)
      +o = R.burst.sources(ops)
      +abc = B.eq_true_of_and_left((a && b) && z, o, test)
      +ab = B.eq_true_of_and_left(a && b, z, abc)
      +x = Word.eq.word(dst, row, B.eq_true_of_and_left(a, b, ab))
      +y = Word.eq.word(hit, 0, B.eq_true_of_and_right(a, b, ab))
      +s = Word.eq.word(src, 0, B.eq_true_of_and_right(a && b, z, abc))
      Cert{rows, n, row, pc, ops, last, lastEq, fit, code, tags, first, inside, max, named, B.eq_true_of_and_right((a && b) && z, o, test),
        (%x : Cache.Hot(R.Tr{_, 0, R.Op{0, pc, Nil{}} <> ops, False{}}, rows, n, Live.Engine(fix), row, c);
         %y : Cache.Hot(R.Tr{dst, _, R.Op{0, pc, Nil{}} <> ops, False{}}, rows, n, Live.Engine(fix), row, c);
         %s : Cache.Hot(R.Tr{dst, hit, R.Op{_, pc, Nil{}} <> ops, False{}}, rows, n, Live.Engine(fix), row, c); known)}
    case R.Tr{_, _, Con{R.Op{_, _, Nil{}}, _}, True{}}:
      Empty.absurd(Cert<fix, h, xs, best, c>, B.false_ne_true()(test))
    case R.Tr{_, _, Con{R.Op{_, _, Con{_, _}}, _}, _}:
      Empty.absurd(Cert<fix, h, xs, best, c>, B.false_ne_true()(test))
    case R.Tr{_, _, Nil{}, _}:
      Empty.absurd(Cert<fix, h, xs, best, c>, B.false_ne_true()(test))
    case R.TrSame{}:
      Empty.absurd(Cert<fix, h, xs, best, c>, B.false_ne_true()(test))
    case R.TrNo{}:
      Empty.absurd(Cert<fix, h, xs, best, c>, B.false_ne_true()(test))