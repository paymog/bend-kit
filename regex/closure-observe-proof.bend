import Base
import ./regex.bend as R
import ./bit-step-proof.bend as Bit
import ./bit-projection-proof.bend as P
import ./lead-bit-proof.bend as Packed
import ./closure-union-proof.bend as Union
import ./closure-graph-proof.bend as G
import ./closure-coverage-proof.bend as C
import ./closure-drain-proof.bend as Drain
import ./closure-reach-proof.bend as In
import ./dfa-lead-closure-proof.bend as Cover
import ./dfa-first-proof.bend as Member
import ./dfa-search-proof.bend as Search
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

type Query is Data:
  Accept{}
  Consume{index: Nat}

def Fit(q: Query) -> Data:
  match q:
    case Accept{}:
      Unit
    case Consume{index}:
      N.lt(index, 32n)

def read(q: Query, state: R.Ew) -> Bool:
  match q:
    case Accept{}:
      R.Ew.hit(state)
    case Consume{index}:
      P.observed(index, R.Ew.mask(state))

def probe.inst(q: Query, inst: Maybe<&2, R.Inst>, pc: U32) -> Bool:
  match q inst:
    case Accept{} Some{R.IMatch{}}:
      True{}
    case Consume{index} Some{R.ISet{_, _}}:
      Nat.is_eq(index, U32.to_nat(pc))
    case _ _:
      False{}

def probe(+q: Query, +prog: R.Trie<R.Inst>, +pc: U32) -> Bool:
  probe.inst(q, R.trie.at(R.Inst, prog, pc), pc)

def observed(xs: List<&2, U32>, +prog: R.Trie<R.Inst>, +q: Query) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{pc, tail}:
      probe(q, prog, pc) || observed(tail, prog, q)

def right.false(b: Bool) -> {(b || False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def assoc(a: Bool, +b: Bool, +c: Bool) -> {((a || b) || c) == (a || (b || c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def accept.step(inst: Maybe<&2, R.Inst>, +pc: U32, +w: R.Ew) ->
    {R.Ew.hit(R.eps.pack.inst(inst, pc, w)) == (R.Ew.hit(w) || probe.inst(Accept{}, inst, pc)) : Bool}:
  match inst w:
    case Some{R.IMatch{}} R.Ew{_, +old}:
      match old:
        case True{}:
          {==}
        case False{}:
          {==}
    case Some{R.ISet{_, _}} R.Ew{_, old}:
      Equal.sym(Bool, (old || False{}), old, right.false(old))
    case Some{R.IJmp{_}} R.Ew{_, old}:
      Equal.sym(Bool, (old || False{}), old, right.false(old))
    case Some{R.ISplit{_, _}} R.Ew{_, old}:
      Equal.sym(Bool, (old || False{}), old, right.false(old))
    case Some{R.ISave{_}} R.Ew{_, old}:
      Equal.sym(Bool, (old || False{}), old, right.false(old))
    case Some{R.IAssert{_}} R.Ew{_, old}:
      Equal.sym(Bool, (old || False{}), old, right.false(old))
    case None{} R.Ew{_, old}:
      Equal.sym(Bool, (old || False{}), old, right.false(old))

def consume.step(inst: Maybe<&2, R.Inst>, +pc: U32, +j: Nat, +w: R.Ew, fit: N.lt(j, 32n)) ->
    {P.observed(j, R.Ew.mask(R.eps.pack.inst(inst, pc, w))) == (P.observed(j, R.Ew.mask(w)) || probe.inst(Consume{j}, inst, pc)) : Bool}:
  match inst:
    case Some{R.ISet{neg, set}}:
      P.mask.inst(Some{R.ISet{neg, set}}, pc, j, w, fit)
    case Some{R.IMatch{}}:
      R.Ew{+m, _} = w
      Equal.sym(Bool, (P.observed(j, m) || False{}), P.observed(j, m), right.false(P.observed(j, m)))
    case Some{R.IJmp{_}}:
      Equal.sym(Bool, (P.observed(j, R.Ew.mask(w)) || False{}), P.observed(j, R.Ew.mask(w)), right.false(P.observed(j, R.Ew.mask(w))))
    case Some{R.ISplit{_, _}}:
      Equal.sym(Bool, (P.observed(j, R.Ew.mask(w)) || False{}), P.observed(j, R.Ew.mask(w)), right.false(P.observed(j, R.Ew.mask(w))))
    case Some{R.ISave{_}}:
      Equal.sym(Bool, (P.observed(j, R.Ew.mask(w)) || False{}), P.observed(j, R.Ew.mask(w)), right.false(P.observed(j, R.Ew.mask(w))))
    case Some{R.IAssert{_}}:
      Equal.sym(Bool, (P.observed(j, R.Ew.mask(w)) || False{}), P.observed(j, R.Ew.mask(w)), right.false(P.observed(j, R.Ew.mask(w))))
    case None{}:
      Equal.sym(Bool, (P.observed(j, R.Ew.mask(w)) || False{}), P.observed(j, R.Ew.mask(w)), right.false(P.observed(j, R.Ew.mask(w))))

def pack.step(q: Query, +inst: Maybe<&2, R.Inst>, +pc: U32, +w: R.Ew, fit: Fit(q)) ->
    {read(q, R.eps.pack.inst(inst, pc, w)) == (read(q, w) || probe.inst(q, inst, pc)) : Bool}:
  match q:
    case Accept{}:
      accept.step(inst, pc, w)
    case Consume{j}:
      consume.step(inst, pc, j, w, fit)

def pack(ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +q: Query, +w: R.Ew, +fit: Fit(q)) ->
    {read(q, R.eps.pack(ready, prog, w)) == (read(q, w) || observed(R.vm.pcs(ready), prog, q)) : Bool}:
  match ready:
    case Nil{}:
      Equal.sym(Bool, (read(q, w) || False{}), read(q, w), right.false(read(q, w)))
    case Con{R.Th{+pc, _}, +tail}:
      +op = R.trie.at(R.Inst, prog, pc)
      +w1 = R.eps.pack.inst(op, pc, w)
      +p = probe(q, prog, pc)
      +t = observed(R.vm.pcs(tail), prog, q)
      %Equal.sym(Bool, read(q, R.eps.pack(tail, prog, w1)), (read(q, w1) || t), pack(tail, prog, q, w1, fit)) :
        {_ == (read(q, w) || (p || t)) : Bool}
      %Equal.sym(Bool, read(q, w1), (read(q, w) || p), pack.step(q, op, pc, w, fit)) :
        {(_ || t) == (read(q, w) || (p || t)) : Bool}
      assoc(read(q, w), p, t)

def init(q: Query) -> {read(q, R.Ew{0, False{}}) == False{} : Bool}:
  match q:
    case Accept{}:
      {==}
    case Consume{j}:
      Packed.zero(32n, j)

def packed(+ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +q: Query, fit: Fit(q)) ->
    {read(q, R.eps.pack(ready, prog, R.Ew{0, False{}})) == observed(R.vm.pcs(ready), prog, q) : Bool}:
  %Equal.sym(Bool, read(q, R.eps.pack(ready, prog, R.Ew{0, False{}})),
    (read(q, R.Ew{0, False{}}) || observed(R.vm.pcs(ready), prog, q)), pack(ready, prog, q, R.Ew{0, False{}}, fit)) :
    {_ == observed(R.vm.pcs(ready), prog, q) : Bool}
  %Equal.sym(Bool, read(q, R.Ew{0, False{}}), False{}, init(q)) :
    {(_ || observed(R.vm.pcs(ready), prog, q)) == observed(R.vm.pcs(ready), prog, q) : Bool}
  {==}

def scan.hit(+ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>) ->
    {P.hit(R.scan(ready, prog, c, True{}, R.Sc{Nil{}, None{}, False{}})) == observed(R.vm.pcs(ready), prog, Accept{}) : Bool}:
  +w : R.Ew = R.Ew{0, False{}}
  +sc : R.Sc = R.Sc{Nil{}, None{}, False{}}
  %P.scan(ready, prog, c, sc, w, {==}) : {_ == observed(R.vm.pcs(ready), prog, Accept{}) : Bool}
  packed(ready, prog, Accept{}, Unit{})

def singleton(+fuel: Nat, +prog: R.Trie<R.Inst>, +pc: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +q: Query,
    fit: Fit(q), tags: Search.TagsWith(2n, prog)) ->
    {read(q, R.eps(fuel, prog, pc, Maybe.is_none(&2, Char, prev), Maybe.is_none(&2, Char, next))) ==
      observed(R.vm.pcs(R.close(fuel, prog, 0, prev, next, R.Cl{[R.Th{pc, Nil{}}], R.TTip{}, Nil{}})), prog, q) : Bool}:
  +ready = R.close(fuel, prog, 0, prev, next, R.Cl{[R.Th{pc, Nil{}}], R.TTip{}, Nil{}})
  %Equal.sym(R.Ew, R.eps(fuel, prog, pc, Maybe.is_none(&2, Char, prev), Maybe.is_none(&2, Char, next)),
    R.eps.pack(ready, prog, R.Ew{0, False{}}), Bit.closure(fuel, prog, pc, prev, next, tags)) :
    {read(q, _) == observed(R.vm.pcs(ready), prog, q) : Bool}
  packed(ready, prog, q, fit)

def Witness(+xs: List<&2, U32>, +prog: R.Trie<R.Inst>, +q: Query) -> Data:
  +Sigma<U32, pc => +Sigma<Cover.In(pc, xs), _ => {probe(q, prog, pc) == True{} : Bool}>>

def witness.cons(+h: U32, +xs: List<&2, U32>, +prog: R.Trie<R.Inst>, +q: Query, w: Witness(xs, prog, q)) ->
    Witness(h <> xs, prog, q):
  (+pc, (found, ok)) = w
  (pc, (In.skip(h, pc, xs, found), ok))

def witness.head(hit: Bool, +h: U32, +xs: List<&2, U32>, +prog: R.Trie<R.Inst>, +q: Query,
    exact: {probe(q, prog, h) == hit : Bool}, some: {(hit || observed(xs, prog, q)) == True{} : Bool},
    later: {observed(xs, prog, q) == True{} : Bool} -> Witness(xs, prog, q)) -> Witness(h <> xs, prog, q):
  match hit:
    case True{}:
      (h, (Member.ref.head(h, xs), exact))
    case False{}:
      witness.cons(h, xs, prog, q, later(some))

def witness(xs: List<&2, U32>, +prog: R.Trie<R.Inst>, +q: Query, some: {observed(xs, prog, q) == True{} : Bool}) ->
    Witness(xs, prog, q):
  match xs:
    case Nil{}:
      Empty.absurd(Witness(Nil{}, prog, q), B.false_ne_true()(some))
    case Con{+h, +tail}:
      witness.head(probe(q, prog, h), h, tail, prog, q, {==}, some, later => witness(tail, prog, q, later))

def first.true(+a: Bool, +b: Bool, yes: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, yes) : {(_ || b) == True{} : Bool}
  {==}

def later.true(a: Bool, +b: Bool, yes: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      yes

def sound.head(+h: U32, +xs: List<&2, U32>, +prog: R.Trie<R.Inst>, +q: Query, +pc: U32, ok: {probe(q, prog, pc) == True{} : Bool},
    side: {h == pc : U32} | Cover.In(pc, xs), later: Cover.In(pc, xs) -> {observed(xs, prog, q) == True{} : Bool}) ->
    {observed(h <> xs, prog, q) == True{} : Bool}:
  match side:
    case Inl{eq}:
      first.true(probe(q, prog, h), observed(xs, prog, q), (%Equal.sym(U32, h, pc, eq) : {probe(q, prog, _) == True{} : Bool}; ok))
    case Inr{tail}:
      later.true(probe(q, prog, h), observed(xs, prog, q), later(tail))

def sound(xs: List<&2, U32>, +prog: R.Trie<R.Inst>, +q: Query, +pc: U32, member: Cover.In(pc, xs), +ok: {probe(q, prog, pc) == True{} : Bool}) ->
    {observed(xs, prog, q) == True{} : Bool}:
  match xs:
    case Nil{}:
      member
    case Con{+h, +tail}:
      sound.head(h, tail, prog, q, pc, ok, In.split(U32.is_eq(h, pc), h, pc, tail, {==}, member), rest => sound(tail, prog, q, pc, rest, ok))

def pcs(ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>) -> List<&2, U32>:
  C.Context{+xs, +prev, +next} = ctx
  R.vm.pcs(R.close(Nat.add(Nat.mul(3n, C.size(C.Context{xs, prev, next})), 2n), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next,
    R.Cl{seeds, R.TTip{}, Nil{}}))

def prog(ctx: C.Context) -> R.Trie<R.Inst>:
  C.Context{xs, _, _} = ctx
  R.trie.from(R.Inst, xs, 0, R.TTip{})

def AtClosure(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: Query) -> Data:
  {observed(pcs(ctx, pos, seeds), prog(ctx), q) == True{} : Bool}

def AtSeed(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: Query) -> Data:
  +Sigma<U32, pc => +Sigma<Cover.In(pc, R.vm.pcs(seeds)), _ => AtClosure(ctx, pos, [R.Th{pc, Nil{}}], q)>>

def real.witness(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: Query, w: Witness(pcs(ctx, pos, seeds), prog(ctx), q)) ->
    +Sigma<U32, pc => +Sigma<Union.Real(ctx, pos, seeds, pc), _ => {probe(q, prog(ctx), pc) == True{} : Bool}>>:
  match ctx:
    case C.Context{_, _, _}:
      w

def real.observe(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: Query, +pc: U32, m: Union.Real(ctx, pos, seeds, pc),
    ok: {probe(q, prog(ctx), pc) == True{} : Bool}) -> AtClosure(ctx, pos, seeds, q):
  match ctx:
    case C.Context{+xs, +prev, +next}:
      +here : C.Context = C.Context{xs, prev, next}
      sound(pcs(here, pos, seeds), prog(here), q, pc, m, ok)

def seed.observe(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: Query, +pc: U32, chosen: Union.RealUnion(ctx, pos, seeds, pc),
    ok: {probe(q, prog(ctx), pc) == True{} : Bool}) -> AtSeed(ctx, pos, seeds, q):
  (+seed, (member, found)) = chosen
  (seed, (member, real.observe(ctx, pos, [R.Th{seed, Nil{}}], q, pc, found, ok)))

def multi.to.single.witness(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: Query,
    code: C.Code(ctx), live: Drain.Live(seeds, C.size(ctx)),
    w: +Sigma<U32, pc => +Sigma<Union.Real(ctx, pos, seeds, pc), _ => {probe(q, prog(ctx), pc) == True{} : Bool}>>) ->
    AtSeed(ctx, pos, seeds, q):
  (+pc, (member, ok)) = w
  seed.observe(ctx, pos, seeds, q, pc, Union.multi.to.single(ctx, pos, seeds, pc, code, live, member), ok)

def multi.to.single(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: Query, code: C.Code(ctx), live: Drain.Live(seeds, C.size(ctx)),
    yes: AtClosure(ctx, pos, seeds, q)) -> AtSeed(ctx, pos, seeds, q):
  multi.to.single.witness(ctx, pos, seeds, q, code, live, real.witness(ctx, pos, seeds, q, witness(pcs(ctx, pos, seeds), prog(ctx), q, yes)))

def single.to.multi.witness(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: Query, +seed: U32,
    code: C.Code(ctx), live: Drain.Live(seeds, C.size(ctx)), budget: N.le(Drain.count(seeds), Nat.add(C.size(ctx), 2n)),
    member: Cover.In(seed, R.vm.pcs(seeds)),
    w: +Sigma<U32, pc => +Sigma<Union.Real(ctx, pos, [R.Th{seed, Nil{}}], pc), _ => {probe(q, prog(ctx), pc) == True{} : Bool}>>) ->
    AtClosure(ctx, pos, seeds, q):
  (+pc, (found, ok)) = w
  real.observe(ctx, pos, seeds, q, pc, Union.single.to.multi(ctx, pos, seeds, pc, code, live, budget, (seed, (member, found))), ok)

def single.to.multi(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: Query, code: C.Code(ctx), live: Drain.Live(seeds, C.size(ctx)),
    budget: N.le(Drain.count(seeds), Nat.add(C.size(ctx), 2n)), chosen: AtSeed(ctx, pos, seeds, q)) -> AtClosure(ctx, pos, seeds, q):
  (+seed, (member, yes)) = chosen
  +one : List<&2, R.Th> = [R.Th{seed, Nil{}}]
  single.to.multi.witness(ctx, pos, seeds, q, seed, code, live, budget, member,
    real.witness(ctx, pos, one, q, witness(pcs(ctx, pos, one), prog(ctx), q, yes)))

def row(+ctx: C.Context, +seed: U32) -> R.Ew:
  C.Context{+xs, +prev, +next} = ctx
  R.eps(Union.Fuel(C.Context{xs, prev, next}), R.trie.from(R.Inst, xs, 0, R.TTip{}), seed,
    Maybe.is_none(&2, Char, prev), Maybe.is_none(&2, Char, next))

def same.position(+ctx: C.Context, +p: U32, +r: U32, +seeds: List<&2, R.Th>) ->
    {pcs(ctx, p, seeds) == pcs(ctx, r, seeds) : List<&2, U32>}:
  match ctx:
    case C.Context{+xs, +prev, +next}:
      +here : C.Context = C.Context{xs, prev, next}
      +walk = Union.walk(here, R.vm.pcs(seeds))
      +a = pcs(here, p, seeds)
      +b = pcs(here, r, seeds)
      +mid = G.emitted(walk)
      Equal.trans(List<&2, U32>, a, mid, b,
        Equal.sym(List<&2, U32>, mid, a, Union.runtime(xs, p, prev, next, seeds)), Union.runtime(xs, r, prev, next, seeds))

def row.agrees(+ctx: C.Context, +pos: U32, +seed: U32, +q: Query, fit: Fit(q), tags: Search.TagsWith(2n, prog(ctx))) ->
    {read(q, row(ctx, seed)) == observed(pcs(ctx, pos, [R.Th{seed, Nil{}}]), prog(ctx), q) : Bool}:
  match ctx:
    case C.Context{+xs, +prev, +next}:
      +here : C.Context = C.Context{xs, prev, next}
      +seeds : List<&2, R.Th> = [R.Th{seed, Nil{}}]
      %same.position(here, 0, pos, seeds) : {read(q, row(here, seed)) == observed(_, prog(here), q) : Bool}
      singleton(Union.Fuel(here), prog(here), seed, prev, next, q, fit, tags)

def AtPackedSeed(+ctx: C.Context, +seeds: List<&2, R.Th>, +q: Query) -> Data:
  +Sigma<U32, seed => +Sigma<Cover.In(seed, R.vm.pcs(seeds)), _ => {read(q, row(ctx, seed)) == True{} : Bool}>>

# A Boolean Pike hit or a live consuming PC is witnessed by a packed row of one seed.
def to.packed(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: Query, fit: Fit(q), tags: Search.TagsWith(2n, prog(ctx)),
    w: AtSeed(ctx, pos, seeds, q)) -> AtPackedSeed(ctx, seeds, q):
  (+seed, (member, ok)) = w
  (seed, (member, Equal.trans(Bool, read(q, row(ctx, seed)), observed(pcs(ctx, pos, [R.Th{seed, Nil{}}]), prog(ctx), q), True{},
    row.agrees(ctx, pos, seed, q, fit, tags), ok)))

def from.packed(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: Query, fit: Fit(q), tags: Search.TagsWith(2n, prog(ctx)),
    w: AtPackedSeed(ctx, seeds, q)) -> AtSeed(ctx, pos, seeds, q):
  (+seed, (member, ok)) = w
  (seed, (member, Equal.trans(Bool, observed(pcs(ctx, pos, [R.Th{seed, Nil{}}]), prog(ctx), q), read(q, row(ctx, seed)), True{},
    Equal.sym(Bool, read(q, row(ctx, seed)), observed(pcs(ctx, pos, [R.Th{seed, Nil{}}]), prog(ctx), q), row.agrees(ctx, pos, seed, q, fit, tags)), ok)))
