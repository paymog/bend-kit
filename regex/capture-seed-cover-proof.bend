import Base
import ./regex.bend as R
import ./dfa-lead-closure-proof.bend as Cover
import ./capture-close-proof.bend as Close
import ./capture-origin-proof.bend as Origin
import ./capture-shape-proof.bend as Shape
import ./capture-saves-proof.bend as Save
import ./capture-symbols-proof.bend as Sym
import ./dfa-search-proof.bend as Context
import ./dfa-first-proof.bend as First
import ./capture-learn-proof.bend as Learn
import ./capture-fresh-proof.bend as Fresh
import ./capture-scan-proof.bend as Scan
import ./capture-same-proof.bend as Same
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def guarded(A: Data, seed: Bool) -> Data:
  match seed:
    case True{}:
      A
    case False{}:
      Unit

def map(-A: Data, -B: Data, seed: Bool, in: guarded(A, seed), f: A -> B) -> guarded(B, seed):
  match seed:
    case True{}:
      f(in)
    case False{}:
      Unit{}

def split(-A: Data, -B: Data, seed: Bool, both: guarded(+Sigma<A, _ => B>, seed)) ->
    guarded(A, seed) & guarded(B, seed):
  match seed:
    case True{}:
      (a, b) = both
      (a, b)
    case False{}:
      (Unit{}, Unit{})

def from.seed(+cs: List<&2, Maybe<&2, U32>>) -> Bool:
  U32.is_eq(R.sym.src(cs), R.seed.id())

def Member(+pc: U32, +cs: List<&2, Maybe<&2, U32>>, +pcs: List<&2, U32>) -> Data:
  guarded(Cover.In(pc, pcs), from.seed(cs))

def Threads(xs: List<&2, R.Th>, +pcs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{R.Th{pc, cs}, tail}:
      +Sigma<Member(pc, cs, pcs), _ => Threads(tail, pcs)>

def Pending(st: R.Cl, +pcs: List<&2, U32>) -> Data:
  R.Cl{todo, _, done} = st
  +Sigma<Threads(todo, pcs), _ => Threads(done, pcs)>

def reverse(xs: List<&2, R.Th>, +acc: List<&2, R.Th>, +pcs: List<&2, U32>, live: Threads(xs, pcs), done: Threads(acc, pcs)) ->
    Threads(List.reverse.go(&2, R.Th, xs, acc), pcs):
  match xs:
    case Nil{}:
      done
    case Con{R.Th{+pc, +cs}, tail}:
      (head, rest) = live
      reverse(tail, R.Th{pc, cs} <> acc, pcs, rest, (head, done))

def assert(ok: Bool, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>,
    +done: List<&2, R.Th>, +pcs: List<&2, U32>, next: Member((pc + 1 : U32), cs, pcs), waiting: Threads(todo, pcs), out: Threads(done, pcs)) ->
    Pending(R.close.assert(ok, pc, cs, todo, seen, done), pcs):
  match ok:
    case True{}:
      ((next, waiting), out)
    case False{}:
      (waiting, out)

def save(+slots: Nat, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +k: Nat, +pcs: List<&2, U32>,
    shape: Shape.Ready(slots, cs), fit: N.lt(k, slots), live: Member(pc, cs, pcs)) -> Member(pc, Save.mark(cs, k), pcs):
  %Equal.sym(U32, R.sym.src(Save.mark(cs, k)), R.sym.src(cs), Origin.mark(slots, cs, k, shape, fit)) :
    guarded(Cover.In(pc, pcs), U32.is_eq(_, R.seed.id()))
  live

def branches(+x: U32, +y: U32, +cs: List<&2, Maybe<&2, U32>>, +waiting: List<&2, R.Th>, +pcs: List<&2, U32>,
    pair: Member(x, cs, pcs) & Member(y, cs, pcs), tail: Threads(waiting, pcs)) ->
    Threads(R.Th{x, cs} <> R.Th{y, cs} <> waiting, pcs):
  (l, r) = pair
  (l, (r, tail))

def inst(i: Maybe<&2, R.Inst>, +slots: Nat, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>,
    +done: List<&2, R.Th>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +bad: Maybe<&2, Char>, +pcs: List<&2, U32>,
    shape: Shape.Ready(slots, cs), fit: Close.Fits(slots, i), head: Member(pc, cs, pcs),
    row: guarded(Cover.Row(i, pc, pcs, bad), from.seed(cs)), waiting: Threads(todo, pcs), out: Threads(done, pcs)) ->
    Pending(R.close.inst(i, pc, cs, todo, seen, done, 0, prev, next), pcs):
  match i:
    case None{}:
      (waiting, out)
    case Some{R.IJmp{_}}:
      ((row, waiting), out)
    case Some{R.ISave{+k}}:
      ((save(slots, (pc + 1 : U32), cs, U32.to_nat(k), pcs, shape, fit, row), waiting), out)
    case Some{R.IAssert{+k}}:
      assert(R.assert.ok(k, prev, next), pc, cs, todo, seen, done, pcs, row, waiting, out)
    case Some{R.ISplit{+x, +y}}:
      (branches(x, y, cs, todo, pcs, split(Cover.In(x, pcs), Cover.In(y, pcs), from.seed(cs), row), waiting), out)
    case Some{R.ISet{_, _}}:
      (waiting, (head, out))
    case Some{R.IMatch{}}:
      (waiting, (head, out))

def visited(hit: Bool, +slots: Nat, +prog: R.Trie<R.Inst>, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>,
    +seen: R.Trie<Unit>, +done: List<&2, R.Th>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +bad: Maybe<&2, Char>,
    +pcs: List<&2, U32>, code: Close.Code(slots, prog), shape: Shape.Ready(slots, cs), +head: Member(pc, cs, pcs),
    rows: Cover.Rows(pcs, pcs, prog, bad), waiting: Threads(todo, pcs), out: Threads(done, pcs)) ->
    Pending(R.close.seen(hit, prog, pc, cs, todo, seen, done, 0, prev, next), pcs):
  match hit:
    case True{}:
      (waiting, out)
    case False{}:
      +i = R.trie.at(R.Inst, prog, pc)
      row = map(Cover.In(pc, pcs), Cover.Row(i, pc, pcs, bad), from.seed(cs), head, m => Cover.row(pcs, pcs, prog, bad, pc, m, rows))
      inst(i, slots, pc, cs, todo, R.trie.set(Unit, seen, pc, Unit{}), done, prev, next, bad, pcs,
        shape, Close.code.at(slots, prog, pc, code), head, row, waiting, out)

def close(fuel: Nat, +slots: Nat, +prog: R.Trie<R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +bad: Maybe<&2, Char>,
    st: R.Cl, +pcs: List<&2, U32>, +code: Close.Code(slots, prog), +rows: Cover.Rows(pcs, pcs, prog, bad),
    shape: Close.Valid(slots, st), live: Pending(st, pcs)) -> Threads(R.close(fuel, prog, 0, prev, next, st), pcs):
  match fuel st:
    case 0n R.Cl{_, _, +out}:
      (_, done) = live
      reverse(out, Nil{}, pcs, done, Unit{})
    case 1n+_ R.Cl{Nil{}, _, +out}:
      (_, done) = live
      reverse(out, Nil{}, pcs, done, Unit{})
    case 1n+f R.Cl{Con{R.Th{+pc, +cs}, +todo}, +seen, +out}:
      ((+cap, rest), out_shape) = shape
      ((h, t), done) = live
      +hit = Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, pc))
      +step = R.close.seen(hit, prog, pc, cs, todo, seen, out, 0, prev, next)
      close(f, slots, prog, prev, next, bad, step, pcs, code, rows,
        Close.seen.valid(hit, slots, prog, pc, cs, todo, seen, out, prev, next, code, cap, rest, out_shape),
        visited(hit, slots, prog, pc, cs, todo, seen, out, prev, next, bad, pcs, code, cap, h, rows, t, done))

def Unseeded(+last: U32, xs: List<&2, R.Th>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{R.Th{_, cs}, tail}:
      +Sigma<N.lt(U32.to_nat(R.sym.src(cs)), U32.to_nat(last)), _ => Unseeded(last, tail)>

def scan.set(hit: Bool, +last: U32, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>,
    +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, h: N.lt(U32.to_nat(R.sym.src(cs)), U32.to_nat(last)), t: Unseeded(last, xs)) ->
    Unseeded(last, Fresh.items(R.scan.set(hit, pc, cs, xs, m))):
  match hit:
    case True{}:
      (h, t)
    case False{}:
      t

def scan.hit(any: Bool, +last: U32, +cs: List<&2, Maybe<&2, U32>>, +xs: List<&2, R.Th>, t: Unseeded(last, xs)) ->
    Unseeded(last, Fresh.items(R.scan.hit(any, cs, xs))):
  match any:
    case True{}:
      Unit{}
    case False{}:
      t

def scan.inst(i: Maybe<&2, R.Inst>, +last: U32, +c: U32, +any: Bool, +pc: U32, +cs: List<&2, Maybe<&2, U32>>,
    +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, h: N.lt(U32.to_nat(R.sym.src(cs)), U32.to_nat(last)), t: Unseeded(last, xs)) ->
    Unseeded(last, Fresh.items(R.scan.inst(i, Some{Chr{c}}, any, pc, cs, xs, m))):
  match i:
    case Some{R.ISet{neg, items}}:
      scan.set(Bool.xor(neg, R.items.has(items, c)), last, pc, cs, xs, m, h, t)
    case Some{R.IMatch{}}:
      scan.hit(any, last, cs, xs, t)
    case None{}:
      t
    case Some{R.IJmp{_}}:
      t
    case Some{R.ISplit{_, _}}:
      t
    case Some{R.ISave{_}}:
      t
    case Some{R.IAssert{_}}:
      t

def scan.step(sc: R.Sc, +last: U32, +prog: R.Trie<R.Inst>, +pc: U32, +cs: List<&2, Maybe<&2, U32>>, +c: U32, +any: Bool,
    h: N.lt(U32.to_nat(R.sym.src(cs)), U32.to_nat(last)), out: Unseeded(last, Fresh.items(sc))) ->
    Unseeded(last, Fresh.items(R.scan.step(sc, R.Th{pc, cs}, prog, Some{Chr{c}}, any))):
  match sc:
    case R.Sc{+xs, m, True{}}:
      out
    case R.Sc{xs, m, False{}}:
      scan.inst(R.trie.at(R.Inst, prog, pc), last, c, any, pc, cs, xs, m, h, out)

def scan(xs: List<&2, R.Th>, +slots: Nat, +last: U32, +prog: R.Trie<R.Inst>, +c: U32, +any: Bool, +sc: R.Sc,
    live: Scan.Live(slots, U32.to_nat(last), xs), out: Unseeded(last, Fresh.items(sc))) ->
    Unseeded(last, Fresh.items(R.scan(xs, prog, Some{Chr{c}}, any, sc))):
  match xs:
    case Nil{}:
      out
    case Con{R.Th{+pc, +cs}, rest}:
      (_, ((_, h), t)) = live
      scan(rest, slots, last, prog, c, any, R.scan.step(sc, R.Th{pc, cs}, prog, Some{Chr{c}}, any), t,
        scan.step(sc, last, prog, pc, cs, c, any, h, out))

def unseeded.member(seed: Bool, +src: U32, +last: U32, +pc: U32, +pcs: List<&2, U32>, fit: N.lt(U32.to_nat(src), U32.to_nat(last)),
    exact: {U32.is_eq(src, last) == seed : Bool}) -> guarded(Cover.In(pc, pcs), seed):
  match seed:
    case False{}:
      Unit{}
    case True{}:
      +e = Word.eq.word(src, last, exact)
      Empty.absurd(Cover.In(pc, pcs),
        N.lt_irrefl(U32.to_nat(src))((%Equal.sym(U32, src, last, e) : N.lt(U32.to_nat(src), U32.to_nat(_)); fit)))

def unseeded.members(xs: List<&2, R.Th>, +last: U32, +pcs: List<&2, U32>, +limit: {last == R.seed.id() : U32},
    owned: Unseeded(last, xs)) -> Threads(xs, pcs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{R.Th{+pc, +cs}, tail}:
      (h, t) = owned
      +src = R.sym.src(cs)
      h0 : Member(pc, cs, pcs) = (%limit : guarded(Cover.In(pc, pcs), U32.is_eq(src, _));
        unseeded.member(U32.is_eq(src, last), src, last, pc, pcs, h, {==}))
      (h0, unseeded.members(tail, last, pcs, limit, t))

def append(xs: List<&2, R.Th>, +tail: List<&2, R.Th>, +pcs: List<&2, U32>, before: Threads(xs, pcs), after: Threads(tail, pcs)) ->
    Threads(List.append(&2, R.Th, xs, tail), pcs):
  match xs:
    case Nil{}:
      after
    case Con{R.Th{_, _}, rest}:
      (h, t) = before
      (h, append(rest, tail, pcs, t, after))

def seed.member(+slots: Nat, +pcs: List<&2, U32>, root: Cover.In(0, pcs)) ->
    Member(0, R.sym.caps(slots, R.seed.id()), pcs):
  %Equal.sym(U32, R.sym.src(R.sym.caps(slots, R.seed.id())), R.seed.id(), Save.origin(Sym.blank(slots), R.seed.id())) :
    guarded(Cover.In(0, pcs), U32.is_eq(_, R.seed.id()))
  root

def seeded(m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +xs: List<&2, R.Th>, +slots: Nat, +pcs: List<&2, U32>,
    root: Cover.In(0, pcs), old: Threads(xs, pcs)) -> Threads(R.seed(m, xs, R.sym.caps(slots, R.seed.id())), pcs):
  match m:
    case None{}:
      append(xs, [R.Th{0, R.sym.caps(slots, R.seed.id())}], pcs, old, (seed.member(slots, pcs, root), Unit{}))
    case Some{_}:
      old

def learned.out(+slots: Nat, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +bad: Maybe<&2, Char>, +pcs: List<&2, U32>,
    +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +last: U32, limit: {last == R.seed.id() : U32}, own: Unseeded(last, xs),
    shape: Close.Ready(slots, xs), code: Close.Code(slots, prog), rows: Cover.Rows(pcs, pcs, prog, bad), root: Cover.In(0, pcs)) ->
    Threads(Learn.closed(fuel, prog, 0, c, m, xs, R.sym.caps(slots, R.seed.id())), pcs):
  +rev = List.reverse(&2, R.Th, xs)
  +st = {R.Cl{R.seed(m, rev, R.sym.caps(slots, R.seed.id())), R.TTip{}, Nil{}} : R.Cl}
  +ctx = {Some{Chr{c}} : Maybe<&2, Char>}
  close(fuel, slots, prog, ctx, ctx, bad, st, pcs, code, rows,
    (Learn.seed.valid(m, slots, rev, Learn.reverse.valid(slots, xs, Nil{}, shape, Unit{})), Unit{}),
    (seeded(m, rev, slots, pcs, root, reverse(xs, Nil{}, pcs, unseeded.members(xs, last, pcs, limit, own), Unit{})), Unit{}))

def fresh.head(seed: Bool, +current: Bool, +pc: U32, +pcs: List<&2, U32>, h: guarded(Cover.In(pc, pcs), seed),
    both: {(seed && current) == True{} : Bool}) -> Cover.In(pc, pcs):
  match seed:
    case True{}:
      h
    case False{}:
      Empty.absurd(Cover.In(pc, pcs), B.false_ne_true()(both))

def fresh.tail(a: Bool, +b: Bool, both: {(a && b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      both
    case False{}:
      Empty.absurd({b == True{} : Bool}, B.false_ne_true()(both))

def replay(xs: List<&2, R.Th>, +ths: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +pcs: List<&2, U32>,
    covered: Threads(xs, pcs), +fresh: {R.sym.fresh(R.sym.outs(xs)) == True{} : Bool}) ->
    Cover.Threads(R.replay(R.sym.outs(xs), ths, init, pos), pcs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{R.Th{+pc, +cs}, +tail}:
      (h, t) = covered
      +f = R.sym.fresh(R.sym.outs(tail))
      +seed = from.seed(cs)
      (fresh.head(seed, f, pc, pcs, h, fresh), replay(tail, ths, init, pos, pcs, t, fresh.tail(seed, f, fresh)))

def scan.vm(st: R.Vm, +prog: R.Trie<R.Inst>, +any: Bool, +c: Maybe<&2, Char>) -> R.Sc:
  R.Vm{xs, m} = st
  R.scan(xs, prog, c, any, R.Sc{Nil{}, m, False{}})

def scan.unpruned(lr: R.Lr, +ths: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>,
    +pos: U32, +c: U32, +prog: R.Trie<R.Inst>, +any: Bool, +bad: Maybe<&2, Char>, +pcs: List<&2, U32>,
    flag: {Fresh.flag(lr) == True{} : Bool}, rows: Cover.Rows(pcs, pcs, prog, bad),
    cover: Cover.Threads(R.replay(Origin.ops(lr), ths, init, pos), pcs)) ->
    {scan.vm(Learn.replay.lr(lr, R.Vm{ths, best}, init, pos, None{}, Some{Chr{c}}), prog, any, bad) == Fresh.empty() : R.Sc}:
  R.Lr{+hit, +ops, _, +fresh} = lr
  %Equal.sym(Bool, fresh, True{}, flag) :
    {scan.vm(R.replay.vm(_, hit, ops, R.Vm{ths, best}, init, pos, None{}, Some{Chr{c}}), prog, any, bad) == Fresh.empty() : R.Sc}
  Cover.scan(R.replay(ops, ths, init, pos), prog, bad, any, pcs, rows, cover)

def scan.closed(+out: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +stop: Bool, +ths: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +c: U32, +prog: R.Trie<R.Inst>,
    +any: Bool, +bad: Maybe<&2, Char>, +pcs: List<&2, U32>, rows: Cover.Rows(pcs, pcs, prog, bad), covered: Threads(out, pcs),
    +fresh: {Fresh.flag(R.sym.lr(R.sym.hit(stop, m), Learn.seen(prior) || stop, R.Vm{out, m})) == True{} : Bool}) ->
    {scan.vm(Learn.replay.lr(R.sym.lr(R.sym.hit(stop, m), Learn.seen(prior) || stop, R.Vm{out, m}),
      R.Vm{ths, prior}, init, pos, None{}, Some{Chr{c}}), prog, any, bad) == Fresh.empty() : R.Sc}:
  +lr = R.sym.lr(R.sym.hit(stop, m), Learn.seen(prior) || stop, R.Vm{out, m})
  +only = fresh.tail(Bool.not(Learn.seen(prior) || stop), R.sym.fresh(R.sym.outs(out)), fresh)
  scan.unpruned(lr, ths, prior, init, pos, c, prog, any, bad, pcs, fresh, rows, replay(out, ths, init, pos, pcs, covered, only))

def scan.closure(sc: R.Sc, +slots: Nat, +last: U32, limit: {last == R.seed.id() : U32}, +prog: R.Trie<R.Inst>,
    +fuel: Nat, +c: U32, +any: Bool, +bad: Maybe<&2, Char>, +pcs: List<&2, U32>, +ths: List<&2, R.Th>, +pos: U32,
    +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>, code: Close.Code(slots, prog),
    +rows: Cover.Rows(pcs, pcs, prog, bad), root: Cover.In(0, pcs), ready: Scan.Valid(slots, U32.to_nat(last), sc),
    own: Unseeded(last, Fresh.items(sc)), fresh: {Fresh.flag(R.sym.close(sc, Learn.seen(prior), prog, fuel, slots, c)) == True{} : Bool}) ->
    {scan.vm(Learn.replay.lr(R.sym.close(sc, Learn.seen(prior), prog, fuel, slots, c), R.Vm{ths, prior}, init, pos, None{}, Some{Chr{c}}),
      prog, any, bad) == Fresh.empty() : R.Sc}:
  R.Sc{+xs, +m, +stop} = sc
  (shape, _) = ready
  +cap = R.sym.caps(slots, R.seed.id())
  +ctx = {Some{Chr{c}} : Maybe<&2, Char>}
  +out = Learn.closed(fuel, prog, 0, c, m, xs, cap)
  +done = Learn.seen(prior) || stop
  +i = R.sym.hit(stop, m)
  +sym = R.run.close(R.Sc{xs, m, stop}, prog, fuel, cap, None{}, 0, ctx, ctx)
  +exact = Learn.close.off(fuel, prog, 0, c, m, xs, cap)
  only : {Fresh.flag(R.sym.lr(i, done, R.Vm{out, m})) == True{} : Bool} =
    (%exact : {Fresh.flag(R.sym.lr(i, done, _)) == True{} : Bool}; fresh)
  %Equal.sym(R.Vm, sym, R.Vm{out, m}, exact) :
    {scan.vm(Learn.replay.lr(R.sym.lr(i, done, _), R.Vm{ths, prior}, init, pos, None{}, ctx), prog, any, bad) == Fresh.empty() : R.Sc}
  scan.closed(out, m, prior, stop, ths, init, pos, c, prog, any, bad, pcs, rows,
    learned.out(slots, prog, fuel, c, bad, pcs, xs, m, last, limit, own, shape, code, rows, root), only)

def learned(+ths: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +last: U32,
    limit: {last == R.seed.id() : U32}, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +pos: U32, +any: Bool, +bad: Maybe<&2, Char>,
    +pcs: List<&2, U32>, +init: List<&2, Maybe<&2, U32>>, +fit: N.le(List.length(&2, R.Th, ths), U32.to_nat(last)),
    code: Close.Code(slots, prog), rows: Cover.Rows(pcs, pcs, prog, bad), root: Cover.In(0, pcs),
    fresh: {Fresh.flag(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any)) == True{} : Bool}) ->
    {scan.vm(Learn.replay.lr(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any), R.Vm{ths, prior}, init, pos, None{}, Some{Chr{c}}),
      prog, any, bad) == Fresh.empty() : R.Sc}:
  +base = {R.Sc{Nil{}, R.sym.best(prior), False{}} : R.Sc}
  +sym = R.sym.ths(ths, slots, 0)
  +sc = R.scan(sym, prog, Some{Chr{c}}, any, base)
  scan.closure(sc, slots, last, limit, prog, fuel, c, any, bad, pcs, ths, pos, prior, init, code, rows, root,
    Scan.learned.valid(ths, slots, last, prog, c, any, prior, fit),
    scan(sym, slots, last, prog, c, any, base, Scan.live(ths, slots, 0, last, Same.span.zero(Same.count(ths), last, fit)), Unit{}), fresh)

def active.context(sc: R.Sc, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +pos: U32,
    +c: U32, +d: U32, +start: Maybe<&2, List<&2, R.Inst>>, keep: Fresh.Active(sc, start, Some{Chr{d}}),
    tags: Context.ContextTags(False{}, prog)) ->
    {R.run.close(sc, prog, fuel, init, start, pos, Some{Chr{c}}, Some{Chr{d}}) ==
      R.run.close(sc, prog, fuel, init, None{}, pos, Some{Chr{c}}, Some{Chr{c}}) : R.Vm}:
  R.Sc{+xs, +m, +stop} = sc
  +p = {Some{Chr{c}} : Maybe<&2, Char>}
  +q = {Some{Chr{d}} : Maybe<&2, Char>}
  +cl = {R.Cl{Learn.seeded(m, xs, init), R.TTip{}, Nil{}} : R.Cl}
  %Equal.sym(Bool, R.seed.skip(xs, m, start, q), False{}, keep) :
    {R.run.seed(_, xs, m, prog, fuel, init, pos, p, q) == R.run.close(R.Sc{xs, m, stop}, prog, fuel, init, None{}, pos, p, p) : R.Vm}
  %Equal.sym(R.Vm, R.run.close(R.Sc{xs, m, stop}, prog, fuel, init, None{}, pos, p, p),
      R.Vm{Learn.closed(fuel, prog, pos, c, m, xs, init), m}, Learn.close.off(fuel, prog, pos, c, m, xs, init)) :
    {R.Vm{R.close(fuel, prog, pos, p, q, cl), m} == _ : R.Vm}
  Equal.cong(List<&2, R.Th>, R.Vm, ts => R.Vm{ts, m}, R.close(fuel, prog, pos, p, q, cl), R.close(fuel, prog, pos, p, p, cl),
    Context.close.with(fuel, False{}, prog, pos, p, p, q, p, cl, tags, {==}, {==}))

def real.scan(+sc: R.Sc, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +c: U32, +d: U32,
    +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, tags: Context.ContextTags(False{}, prog),
    silent: {scan.vm(R.run.close(sc, prog, fuel, init, None{}, pos, Some{Chr{c}}, Some{Chr{c}}), prog, any, Some{Chr{d}}) == Fresh.empty() : R.Sc},
    branch: Fresh.Active(sc, start, Some{Chr{d}}) | Fresh.EmptySkip(sc, start, Some{Chr{d}})) ->
    {scan.vm(R.run.close(sc, prog, fuel, init, start, pos, Some{Chr{c}}, Some{Chr{d}}), prog, any, Some{Chr{d}}) == Fresh.empty() : R.Sc}:
  match branch:
    case Inl{active}:
      +old = R.run.close(sc, prog, fuel, init, start, pos, Some{Chr{c}}, Some{Chr{d}})
      +ref = R.run.close(sc, prog, fuel, init, None{}, pos, Some{Chr{c}}, Some{Chr{c}})
      %Equal.sym(R.Vm, old, ref, active.context(sc, prog, fuel, init, pos, c, d, start, active, tags)) :
        {scan.vm(_, prog, any, Some{Chr{d}}) == Fresh.empty() : R.Sc}
      silent
    case Inr{proof}:
      (same, miss) = proof
      +p = {Some{Chr{c}} : Maybe<&2, Char>}
      +q = {Some{Chr{d}} : Maybe<&2, Char>}
      %Equal.sym(R.Sc, sc, Fresh.empty(), same) :
        {scan.vm(R.run.close(_, prog, fuel, init, start, pos, p, q), prog, any, q) == Fresh.empty() : R.Sc}
      %Equal.sym(Bool, R.seed.skip(Nil{}, None{}, start, q), True{}, miss) :
        {scan.vm(R.run.seed(_, Nil{}, None{}, prog, fuel, init, pos, p, q), prog, any, q) == Fresh.empty() : R.Sc}
      {==}

def replay.pruned(lr: R.Lr, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>,
    +next: Maybe<&2, Char>, flag: {Fresh.flag(lr) == True{} : Bool}, miss: {R.seed.skip(Nil{}, None{}, start, next) == True{} : Bool}) ->
    {Learn.replay.lr(lr, st, init, pos, start, next) == R.Vm{Nil{}, None{}} : R.Vm}:
  R.Lr{+win, +ops, _, +fresh} = lr
  R.Vm{+ths, +best} = st
  %Equal.sym(Bool, fresh, True{}, flag) : {R.replay.vm(_, win, ops, R.Vm{ths, best}, init, pos, start, next) == R.Vm{Nil{}, None{}} : R.Vm}
  %Equal.sym(Bool, R.seed.skip(Nil{}, None{}, start, next), True{}, miss) :
    {R.replay.fresh(_, ops, ths, init, pos) == R.Vm{Nil{}, None{}} : R.Vm}
  {==}

def plain.scan(+ths: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +last: U32, +limit: {last == R.seed.id() : U32},
    +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +d: U32, +pos: U32, +any: Bool, +pcs: List<&2, U32>,
    +init: List<&2, Maybe<&2, U32>>, +fit: N.le(Same.count(ths), U32.to_nat(last)), +code: Close.Code(slots, prog),
    rows: Cover.Rows(pcs, pcs, prog, Some{Chr{d}}), root: Cover.In(0, pcs),
    fresh: {Fresh.flag(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any)) == True{} : Bool}) ->
    {scan.vm(R.run.step(R.Vm{ths, prior}, prog, fuel, init, None{}, any, pos, Chr{c}, Some{Chr{c}}), prog, any, Some{Chr{d}}) ==
      Fresh.empty() : R.Sc}:
  %Learn.learn.no_skip(R.Vm{ths, prior}, slots, last, limit, prog, fuel, c, pos, init, any, code, fit) :
    {scan.vm(_, prog, any, Some{Chr{d}}) == Fresh.empty() : R.Sc}
  learned(ths, prior, slots, last, limit, prog, fuel, c, pos, any, Some{Chr{d}}, pcs, init, fit, code, rows, root, fresh)

def rejecting.next(+ths: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +last: U32, limit: {last == R.seed.id() : U32},
    +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +d: U32, +pos: U32, +any: Bool, +pcs: List<&2, U32>,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, fit: N.le(Same.count(ths), U32.to_nat(last)),
    code: Close.Code(slots, prog), rows: Cover.Rows(pcs, pcs, prog, Some{Chr{d}}), root: Cover.In(0, pcs), tags: Context.ContextTags(False{}, prog),
    fresh: {Fresh.flag(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any)) == True{} : Bool}) ->
    {scan.vm(R.run.step(R.Vm{ths, prior}, prog, fuel, init, start, any, pos, Chr{c}, Some{Chr{d}}), prog, any, Some{Chr{d}}) ==
      Fresh.empty() : R.Sc}:
  +sc = scan.vm(R.Vm{ths, prior}, prog, any, Some{Chr{c}})
  +p = {R.Sc{Nil{}, prior, False{}} : R.Sc}
  real.scan(sc, prog, fuel, init, pos, c, d, start, any, tags,
    plain.scan(ths, prior, slots, last, limit, prog, fuel, c, d, pos, any, pcs, init, fit, code, rows, root, fresh),
    Fresh.classify(sc, Learn.seen(prior), start, Some{Chr{d}}, Learn.pending.scan(ths, Learn.seen(prior), p, prog, c, any, Fresh.pending.real(prior))))

def Agreement(+ths: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +prog: R.Trie<R.Inst>,
    +fuel: Nat, +c: U32, +d: U32, +pos: U32, +any: Bool, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) -> Data:
  {scan.vm(Learn.replay.lr(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any), R.Vm{ths, prior}, init, pos, start, Some{Chr{d}}), prog, any, Some{Chr{d}}) ==
    scan.vm(R.run.step(R.Vm{ths, prior}, prog, fuel, init, start, any, pos, Chr{c}, Some{Chr{d}}), prog, any, Some{Chr{d}}) : R.Sc}

def rejecting(+ths: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +last: U32, limit: {last == R.seed.id() : U32},
    +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +d: U32, +pos: U32, +any: Bool, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, fit: N.le(Same.count(ths), U32.to_nat(last)), code: Close.Code(slots, prog),
    tags: Context.ContextTags(False{}, prog), +fresh: {Fresh.flag(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any)) == True{} : Bool},
    miss: {R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == True{} : Bool},
    cover: &pcs: List<&2, U32> -> Cover.In(0, pcs) & Cover.Rows(pcs, pcs, prog, Some{Chr{d}})) ->
    Agreement(ths, prior, slots, prog, fuel, c, d, pos, any, init, start):
  (+pcs, (root, rows)) = cover
  +st = {R.Vm{ths, prior} : R.Vm}
  +q = {Some{Chr{d}} : Maybe<&2, Char>}
  +lr = R.learn(st, c, prog, fuel, slots, any)
  %Equal.sym(R.Vm, Learn.replay.lr(lr, st, init, pos, start, q), R.Vm{Nil{}, None{}}, replay.pruned(lr, st, init, pos, start, q, fresh, miss)) :
    {scan.vm(_, prog, any, q) == scan.vm(R.run.step(st, prog, fuel, init, start, any, pos, Chr{c}, q), prog, any, q) : R.Sc}
  +vm = R.run.step(st, prog, fuel, init, start, any, pos, Chr{c}, q)
  Equal.sym(R.Sc, scan.vm(vm, prog, any, q), Fresh.empty(),
    rejecting.next(ths, prior, slots, last, limit, prog, fuel, c, d, pos, any, pcs, init, start, fit, code, rows, root, tags, fresh))

# The real first-set builder supplies the cover; the rejecting seed test
# exposes it. Clearing the cached VM is safe for the next scan, even when
# the direct Pike VM still contains seed-origin threads.
def fresh.reject(start: Maybe<&2, List<&2, R.Inst>>, +ths: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat,
    +last: U32, limit: {last == R.seed.id() : U32}, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +d: U32, +pos: U32, +any: Bool,
    +init: List<&2, Maybe<&2, U32>>, fit: N.le(Same.count(ths), U32.to_nat(last)), code: Close.Code(slots, prog),
    tags: Context.ContextTags(False{}, prog), fresh: {Fresh.flag(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any)) == True{} : Bool},
    +miss: {R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == True{} : Bool}, cover: First.RootCover(start, prog, Some{Chr{d}})) ->
    Agreement(ths, prior, slots, prog, fuel, c, d, pos, any, init, start):
  match start:
    case None{}:
      Empty.absurd(Agreement(ths, prior, slots, prog, fuel, c, d, pos, any, init, None{}), B.false_ne_true()(miss))
    case Some{+sets}:
      rejecting(ths, prior, slots, last, limit, prog, fuel, c, d, pos, any, init, Some{sets}, fit, code, tags, fresh, miss,
        cover(First.seed.miss(R.starts(sets, d), miss)))

def keep.active(+ths: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +last: U32,
    limit: {last == R.seed.id() : U32}, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +d: U32, +pos: U32, +any: Bool,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    fit: N.le(Same.count(ths), U32.to_nat(last)), code: Close.Code(slots, prog),
    ordinary: {Fresh.flag(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any)) == False{} : Bool},
    branch: Fresh.Active(scan.vm(R.Vm{ths, prior}, prog, any, Some{Chr{c}}), start, Some{Chr{d}}) |
      Fresh.EmptySkip(scan.vm(R.Vm{ths, prior}, prog, any, Some{Chr{c}}), start, Some{Chr{d}})) ->
    Fresh.Active(scan.vm(R.Vm{ths, prior}, prog, any, Some{Chr{c}}), start, Some{Chr{d}}):
  match branch:
    case Inl{active}:
      active
    case Inr{proof}:
      (same, _) = proof
      +tag = Fresh.flag(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any))
      +all = Fresh.learned.empty(ths, prior, slots, last, limit, prog, fuel, c, any, pos, init, fit, code, same)
      Empty.absurd(Fresh.Active(scan.vm(R.Vm{ths, prior}, prog, any, Some{Chr{c}}), start, Some{Chr{d}}),
        B.false_ne_true()(Equal.trans(Bool, False{}, tag, True{}, Equal.sym(Bool, tag, False{}, ordinary), all)))

def ordinary.context(lr: R.Lr, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>,
    +c: U32, +d: U32, flag: {Fresh.flag(lr) == False{} : Bool}) ->
    {Learn.replay.lr(lr, st, init, pos, start, Some{Chr{d}}) == Learn.replay.lr(lr, st, init, pos, None{}, Some{Chr{c}}) : R.Vm}:
  R.Lr{+hit, +ops, _, +fresh} = lr
  R.Vm{+ths, +prior} = st
  %Equal.sym(Bool, fresh, False{}, flag) :
    {R.replay.vm(_, hit, ops, R.Vm{ths, prior}, init, pos, start, Some{Chr{d}}) ==
      R.replay.vm(_, hit, ops, R.Vm{ths, prior}, init, pos, None{}, Some{Chr{c}}) : R.Vm}
  {==}

def ordinary.step(+ths: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +last: U32,
    +limit: {last == R.seed.id() : U32}, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +d: U32, +pos: U32, +any: Bool,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +fit: N.le(Same.count(ths), U32.to_nat(last)),
    +code: Close.Code(slots, prog), tags: Context.ContextTags(False{}, prog), +flag: {Fresh.flag(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any)) == False{} : Bool}) ->
    {Learn.replay.lr(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any), R.Vm{ths, prior}, init, pos, start, Some{Chr{d}}) ==
      R.run.step(R.Vm{ths, prior}, prog, fuel, init, start, any, pos, Chr{c}, Some{Chr{d}}) : R.Vm}:
  +st = {R.Vm{ths, prior} : R.Vm}
  +p = {Some{Chr{c}} : Maybe<&2, Char>}
  +q = {Some{Chr{d}} : Maybe<&2, Char>}
  +lr = R.learn(st, c, prog, fuel, slots, any)
  +sc = scan.vm(st, prog, any, p)
  +pending = Learn.pending.scan(ths, Learn.seen(prior), R.Sc{Nil{}, prior, False{}}, prog, c, any, Fresh.pending.real(prior))
  keep = keep.active(ths, prior, slots, last, limit, prog, fuel, c, d, pos, any, init, start, fit, code, flag,
    Fresh.classify(sc, Learn.seen(prior), start, q, pending))
  +without = Learn.replay.lr(lr, st, init, pos, None{}, p)
  +plain = R.run.close(sc, prog, fuel, init, None{}, pos, p, p)
  %Equal.sym(R.Vm, Learn.replay.lr(lr, st, init, pos, start, q), without, ordinary.context(lr, st, init, pos, start, c, d, flag)) :
    {_ == R.run.close(sc, prog, fuel, init, start, pos, p, q) : R.Vm}
  %Equal.sym(R.Vm, without, plain, Learn.learn.no_skip(st, slots, last, limit, prog, fuel, c, pos, init, any, code, fit)) :
    {_ == R.run.close(sc, prog, fuel, init, start, pos, p, q) : R.Vm}
  Equal.sym(R.Vm, R.run.close(sc, prog, fuel, init, start, pos, p, q), R.run.close(sc, prog, fuel, init, None{}, pos, p, p),
    active.context(sc, prog, fuel, init, pos, c, d, start, keep, tags))

def same.scan(+left: R.Vm, +right: R.Vm, +prog: R.Trie<R.Inst>, +any: Bool, +d: U32, eq: {left == right : R.Vm}) ->
    {scan.vm(left, prog, any, Some{Chr{d}}) == scan.vm(right, prog, any, Some{Chr{d}}) : R.Sc}:
  Equal.cong(R.Vm, R.Sc, v => scan.vm(v, prog, any, Some{Chr{d}}), left, right, eq)

def reject.if(fresh: Bool, +ths: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +last: U32,
    limit: {last == R.seed.id() : U32}, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +d: U32, +pos: U32, +any: Bool,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, fit: N.le(Same.count(ths), U32.to_nat(last)),
    code: Close.Code(slots, prog), tags: Context.ContextTags(False{}, prog), cover: First.RootCover(start, prog, Some{Chr{d}}),
    flag: {Fresh.flag(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any)) == fresh : Bool},
    miss: {R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == True{} : Bool}) ->
    Agreement(ths, prior, slots, prog, fuel, c, d, pos, any, init, start):
  match fresh:
    case True{}:
      fresh.reject(start, ths, prior, slots, last, limit, prog, fuel, c, d, pos, any, init, fit, code, tags, flag, miss, cover)
    case False{}:
      +st = {R.Vm{ths, prior} : R.Vm}
      +q = {Some{Chr{d}} : Maybe<&2, Char>}
      same.scan(Learn.replay.lr(R.learn(st, c, prog, fuel, slots, any), st, init, pos, start, q),
        R.run.step(st, prog, fuel, init, start, any, pos, Chr{c}, q), prog, any, d,
        ordinary.step(ths, prior, slots, last, limit, prog, fuel, c, d, pos, any, init, start, fit, code, tags, flag))

def agrees(skip: Bool, +ths: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +last: U32,
    limit: {last == R.seed.id() : U32}, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +d: U32, +pos: U32, +any: Bool,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, fit: N.le(Same.count(ths), U32.to_nat(last)),
    code: Close.Code(slots, prog), tags: Context.ContextTags(False{}, prog), cover: First.RootCover(start, prog, Some{Chr{d}}),
    test: {R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == skip : Bool}) ->
    Agreement(ths, prior, slots, prog, fuel, c, d, pos, any, init, start):
  match skip:
    case True{}:
      +lr = R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any)
      reject.if(Fresh.flag(lr), ths, prior, slots, last, limit, prog, fuel, c, d, pos, any, init, start, fit, code, tags, cover, {==}, test)
    case False{}:
      +st = {R.Vm{ths, prior} : R.Vm}
      +q = {Some{Chr{d}} : Maybe<&2, Char>}
      same.scan(Learn.replay.lr(R.learn(st, c, prog, fuel, slots, any), st, init, pos, start, q),
        R.run.step(st, prog, fuel, init, start, any, pos, Chr{c}, q), prog, any, d,
        Learn.learn.step(st, slots, last, limit, prog, fuel, c, d, pos, init, start, any, code, fit, tags, test))
