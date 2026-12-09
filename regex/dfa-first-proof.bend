import Base
import ./regex.bend as R
import ./dfa-lead-closure-proof.bend as C
import ../bytes/decimal-proof.bend as D
import ../encoding/utf8-arithmetic-proof.bend as U
import bend-mathlib@0.8.0.0/bool.bend as B

def Refs(xs: List<&2, U32>, +all: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{k, t}:
      +Sigma<C.In(k, all), _ => Refs(t, all)>

def ref.head(+k: U32, +xs: List<&2, U32>) -> C.In(k, k <> xs):
  %Equal.sym(Bool, U32.is_eq(k, k), True{}, D.eq_refl(k)) :
    {List.any.if(_ => List.contains(~U32, ~U32.is_eq, xs, k), _) == True{} : Bool}
  {==}

def ref.tail(hit: Bool, +v: U32, +xs: List<&2, U32>, member: C.In(v, xs)) ->
    {List.any.if(_ => List.contains(~U32, ~U32.is_eq, xs, v), hit) == True{} : Bool}:
  match hit:
    case False{}:
      member
    case True{}:
      {==}

def refs.weaken(xs: List<&2, U32>, +all: List<&2, U32>, +k: U32, inside: Refs(xs, all)) -> Refs(xs, k <> all):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+v, t}:
      (head, tail) = inside
      (ref.tail(U32.is_eq(k, v), v, all, head), refs.weaken(t, all, k, tail))

def refs.self(+xs: List<&2, U32>) -> Refs(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+k, +t}:
      (ref.head(k, t), refs.weaken(t, t, k, refs.self(t)))

def ref.at(hit: Bool, +k: U32, +v: U32, +xs: List<&2, U32>, +all: List<&2, U32>, eq: {U32.is_eq(k, v) == hit : Bool},
    member: {List.any.if(_ => List.contains(~U32, ~U32.is_eq, xs, v), hit) == True{} : Bool},
    head: C.In(k, all), rest: C.In(v, xs) -> C.In(v, all)) -> C.In(v, all):
  match hit:
    case False{}:
      rest(member)
    case True{}:
      %U.eq.word(k, v, eq) : C.In(_, all)
      head

def ref.get(xs: List<&2, U32>, +all: List<&2, U32>, +v: U32, member: C.In(v, xs), inside: Refs(xs, all)) -> C.In(v, all):
  match xs:
    case Nil{}:
      Empty.absurd(C.In(v, all), B.false_ne_true()(member))
    case Con{+k, +t}:
      (head, tail) = inside
      ref.at(U32.is_eq(k, v), k, v, t, all, {==}, member, head, m => ref.get(t, all, v, m, tail))

# On success, every pending PC will be covered. Rows visited before this round
# are supplied by the caller after the recursive call reveals the final cover.
def Filled(+prog: R.Trie<R.Inst>, +c: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>) -> Type:
  &all: List<&2, U32> ->
  Refs(todo, all) & Refs(seen, all) & {R.starts(sets, c) == False{} : Bool} &
    (C.Rows(seen, all, prog, c) -> C.Rows(all, all, prog, c))

def Report(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +c: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>) -> Type:
  match out:
    case None{}:
      Unit
    case Some{got}:
      {R.starts(got, c) == False{} : Bool} -> Filled(prog, c, todo, seen, sets)

def State(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +c: U32, st: R.Fs) -> Type:
  match st:
    case R.FsAny{}:
      Unit
    case R.Fs{todo, seen, sets}:
      Report(out, prog, c, todo, seen, sets)

def nil(+prog: R.Trie<R.Inst>, +c: U32, +seen: List<&2, U32>, +sets: List<&2, R.Inst>, nope: {R.starts(sets, c) == False{} : Bool}) ->
    Filled(prog, c, Nil{}, seen, sets):
  (seen, (Unit{}, (refs.self(seen), (nope, rows => rows))))

def skip.fill(+prog: R.Trie<R.Inst>, +c: U32, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    member: C.In(pc, seen), inner: Filled(prog, c, todo, seen, sets)) -> Filled(prog, c, pc <> todo, seen, sets):
  (+all, (todoOk, (+seenOk, (nope, extend)))) = inner
  (all, ((ref.get(seen, all, pc, member, seenOk), todoOk), (seenOk, (nope, extend))))

def skip(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +c: U32, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    member: C.In(pc, seen), inner: Report(out, prog, c, todo, seen, sets)) -> Report(out, prog, c, pc <> todo, seen, sets):
  match out:
    case None{}:
      Unit{}
    case Some{_}:
      no => skip.fill(prog, c, pc, todo, seen, sets, member, inner(no))

def Derive(+inst: Maybe<&2, R.Inst>, +pc: U32, +c: U32, +todo: List<&2, U32>, +sets: List<&2, R.Inst>, +next: List<&2, U32>, +more: List<&2, R.Inst>) -> Type:
  @+all:List<&2, U32> -> Refs(next, all) -> {R.starts(more, c) == False{} : Bool} ->
    Refs(todo, all) & {R.starts(sets, c) == False{} : Bool} & C.Row(inst, pc, all, c)

def add.pack(+prog: R.Trie<R.Inst>, +c: U32, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    +all: List<&2, U32>, head: C.In(pc, all), tail: Refs(seen, all), extend: C.Rows(pc <> seen, all, prog, c) -> C.Rows(all, all, prog, c),
    facts: Refs(todo, all) & {R.starts(sets, c) == False{} : Bool} & C.Row(R.trie.at(R.Inst, prog, pc), pc, all, c)) ->
    Filled(prog, c, pc <> todo, seen, sets):
  (pending, no, row) = facts
  (all, ((head, pending), (tail, (no, old => extend((row, old))))))

def add.fill(+prog: R.Trie<R.Inst>, +c: U32, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    +next: List<&2, U32>, +more: List<&2, R.Inst>, derive: Derive(R.trie.at(R.Inst, prog, pc), pc, c, todo, sets, next, more),
    inner: Filled(prog, c, next, pc <> seen, more)) -> Filled(prog, c, pc <> todo, seen, sets):
  (+all, (todoOk, ((head, tail), (nope, extend)))) = inner
  add.pack(prog, c, pc, todo, seen, sets, all, head, tail, extend, derive(all, todoOk, nope))

def add(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +c: U32, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    +next: List<&2, U32>, +more: List<&2, R.Inst>, derive: Derive(R.trie.at(R.Inst, prog, pc), pc, c, todo, sets, next, more),
    inner: Report(out, prog, c, next, pc <> seen, more)) -> Report(out, prog, c, pc <> todo, seen, sets):
  match out:
    case None{}:
      Unit{}
    case Some{_}:
      no => add.fill(prog, c, pc, todo, seen, sets, next, more, derive, inner(no))

def derive.one(+dst: U32, +todo: List<&2, U32>, +c: U32, +sets: List<&2, R.Inst>, +all: List<&2, U32>,
    pending: Refs(dst <> todo, all), no: {R.starts(sets, c) == False{} : Bool}) ->
    Refs(todo, all) & {R.starts(sets, c) == False{} : Bool} & C.In(dst, all):
  (d, rest) = pending
  (rest, (no, d))

def derive.two(+x: U32, +y: U32, +todo: List<&2, U32>, +c: U32, +sets: List<&2, R.Inst>, +all: List<&2, U32>,
    pending: Refs(x <> y <> todo, all), no: {R.starts(sets, c) == False{} : Bool}) ->
    Refs(todo, all) & {R.starts(sets, c) == False{} : Bool} & (+Sigma<C.In(x, all), _ => C.In(y, all)>):
  (a, (b, rest)) = pending
  (rest, (no, (a, b)))

def or.left(flag: Bool, +b: Bool, no: {(flag || b) == False{} : Bool}) -> {flag == False{} : Bool}:
  match flag:
    case False{}:
      {==}
    case True{}:
      no

def or.right(flag: Bool, +b: Bool, no: {(flag || b) == False{} : Bool}) -> {b == False{} : Bool}:
  match flag:
    case False{}:
      no
    case True{}:
      Empty.absurd({b == False{} : Bool}, B.false_ne_true()(Equal.sym(Bool, True{}, False{}, no)))

def derive.set(+neg: Bool, +items: List<&2, R.Item>, +todo: List<&2, U32>, +c: U32, +sets: List<&2, R.Inst>, +all: List<&2, U32>,
    pending: Refs(todo, all), +no: {R.starts(R.ISet{neg, items} <> sets, c) == False{} : Bool}) ->
    Refs(todo, all) & {R.starts(sets, c) == False{} : Bool} & {Bool.xor(neg, R.items.has(items, c)) == False{} : Bool}:
  +a = Bool.xor(neg, R.items.has(items, c))
  +b = R.starts(sets, c)
  (pending, (or.right(a, b, no), or.left(a, b, no)))

def dead(f: Nat, +prog: R.Trie<R.Inst>, +thru: Bool, +c: U32, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>) ->
    Report(R.first(f, thru, prog, R.FsAny{}), prog, c, pc <> todo, seen, sets):
  match f:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

def apply.add(+f: Nat, +prog: R.Trie<R.Inst>, +thru: Bool, +c: U32, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    +next: List<&2, U32>, +more: List<&2, R.Inst>, derive: Derive(R.trie.at(R.Inst, prog, pc), pc, c, todo, sets, next, more),
    inner: State(R.first(f, thru, prog, R.Fs{next, pc <> seen, more}), prog, c, R.Fs{next, pc <> seen, more})) ->
    Report(R.first(f, thru, prog, R.Fs{next, pc <> seen, more}), prog, c, pc <> todo, seen, sets):
  add(R.first(f, thru, prog, R.Fs{next, pc <> seen, more}), prog, c, pc, todo, seen, sets, next, more, derive, inner)

def add.row(+inst: Maybe<&2, R.Inst>, +f: Nat, +prog: R.Trie<R.Inst>, +thru: Bool, +c: U32, +pc: U32,
    +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>, +next: List<&2, U32>, +more: List<&2, R.Inst>,
    exact: {R.trie.at(R.Inst, prog, pc) == inst : Maybe<&2, R.Inst>}, derive: Derive(inst, pc, c, todo, sets, next, more),
    inner: State(R.first(f, thru, prog, R.Fs{next, pc <> seen, more}), prog, c, R.Fs{next, pc <> seen, more})) ->
    Report(R.first(f, thru, prog, R.Fs{next, pc <> seen, more}), prog, c, pc <> todo, seen, sets):
  apply.add(f, prog, thru, c, pc, todo, seen, sets, next, more,
    (%Equal.sym(Maybe<&2, R.Inst>, R.trie.at(R.Inst, prog, pc), inst, exact) : Derive(_, pc, c, todo, sets, next, more); derive), inner)

def visit.assert(thru: Bool, +k: U32, +f: Nat, +prog: R.Trie<R.Inst>, +c: U32, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    exact: {R.trie.at(R.Inst, prog, pc) == Some{R.IAssert{k}} : Maybe<&2, R.Inst>},
    inner: State(R.first(f, thru, prog, R.first.inst(thru, Some{R.IAssert{k}}, pc, todo, pc <> seen, sets)), prog, c,
      R.first.inst(thru, Some{R.IAssert{k}}, pc, todo, pc <> seen, sets))) ->
    Report(R.first(f, thru, prog, R.first.inst(thru, Some{R.IAssert{k}}, pc, todo, pc <> seen, sets)), prog, c, pc <> todo, seen, sets):
  match thru:
    case False{}:
      dead(f, prog, False{}, c, pc, todo, seen, sets)
    case True{}:
      +dst = (pc + 1 : U32)
      add.row(Some{R.IAssert{k}}, f, prog, True{}, c, pc, todo, seen, sets, dst <> todo, sets, exact, derive.one(dst, todo, c, sets), inner)

def visit(inst: Maybe<&2, R.Inst>, +thru: Bool, +f: Nat, +prog: R.Trie<R.Inst>, +c: U32, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    exact: {R.trie.at(R.Inst, prog, pc) == inst : Maybe<&2, R.Inst>},
    inner: State(R.first(f, thru, prog, R.first.inst(thru, inst, pc, todo, pc <> seen, sets)), prog, c, R.first.inst(thru, inst, pc, todo, pc <> seen, sets))) ->
    Report(R.first(f, thru, prog, R.first.inst(thru, inst, pc, todo, pc <> seen, sets)), prog, c, pc <> todo, seen, sets):
  match inst:
    case None{}:
      dead(f, prog, thru, c, pc, todo, seen, sets)
    case Some{R.IMatch{}}:
      dead(f, prog, thru, c, pc, todo, seen, sets)
    case Some{R.IAssert{+k}}:
      visit.assert(thru, k, f, prog, c, pc, todo, seen, sets, exact, inner)
    case Some{R.IJmp{+x}}:
      add.row(Some{R.IJmp{x}}, f, prog, thru, c, pc, todo, seen, sets, x <> todo, sets, exact, derive.one(x, todo, c, sets), inner)
    case Some{R.ISplit{+x, +y}}:
      add.row(Some{R.ISplit{x, y}}, f, prog, thru, c, pc, todo, seen, sets, x <> y <> todo, sets, exact, derive.two(x, y, todo, c, sets), inner)
    case Some{R.ISave{k}}:
      +dst = (pc + 1 : U32)
      add.row(Some{R.ISave{k}}, f, prog, thru, c, pc, todo, seen, sets, dst <> todo, sets, exact, derive.one(dst, todo, c, sets), inner)
    case Some{R.ISet{+neg, +items}}:
      +inst : R.Inst = R.ISet{neg, items}
      add.row(Some{inst}, f, prog, thru, c, pc, todo, seen, sets, todo, inst <> sets, exact,
        +all => pending => no => derive.set(neg, items, todo, c, sets, all, pending, no), inner)

def expand(hit: Bool, +f: Nat, +thru: Bool, +prog: R.Trie<R.Inst>, +c: U32, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    seenEq: {List.contains(~U32, ~U32.is_eq, seen, pc) == hit : Bool},
    inner: State(R.first(f, thru, prog, R.first.seen(thru, hit, prog, pc, todo, seen, sets)), prog, c, R.first.seen(thru, hit, prog, pc, todo, seen, sets))) ->
    Report(R.first(f, thru, prog, R.first.seen(thru, hit, prog, pc, todo, seen, sets)), prog, c, pc <> todo, seen, sets):
  match hit:
    case False{}:
      visit(R.trie.at(R.Inst, prog, pc), thru, f, prog, c, pc, todo, seen, sets, {==}, inner)
    case True{}:
      skip(R.first(f, thru, prog, R.Fs{todo, seen, sets}), prog, c, pc, todo, seen, sets, seenEq, inner)

def first(+f: Nat, +thru: Bool, +prog: R.Trie<R.Inst>, +c: U32, +st: R.Fs) ->
    State(R.first(f, thru, prog, st), prog, c, st):
  match f:
    case 0n:
      match st:
        case R.FsAny{}:
          Unit{}
        case R.Fs{_, _, _}:
          Unit{}
    case 1n+g:
      match st:
        case R.FsAny{}:
          Unit{}
        case R.Fs{Nil{}, +seen, +sets}:
          nil(prog, c, seen, sets)
        case R.Fs{Con{+pc, +todo}, +seen, +sets}:
          +seenNow = List.contains(~U32, ~U32.is_eq, seen, pc)
          +next = R.first.seen(thru, seenNow, prog, pc, todo, seen, sets)
          expand(seenNow, g, thru, prog, c, pc, todo, seen, sets, {==}, first(g, thru, prog, c, next))

def NoStart(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +kind: U32, +c: U32) -> Type:
  match out:
    case None{}:
      Unit
    case Some{sets}:
      {R.starts(sets, c) == False{} : Bool} ->
        {R.dfa.go(prog, fuel, R.dk.key(kind, Nil{}), Some{Chr{c}}) == R.Dt{Nil{}, False{}} : R.Dt}

def run.from(+prog: R.Trie<R.Inst>, +fuel: Nat, +kind: U32, +c: U32, +all: List<&2, U32>, found: Refs([0], all),
    rows: C.Rows(all, all, prog, c)) ->
    {R.dfa.go(prog, fuel, R.dk.key(kind, Nil{}), Some{Chr{c}}) == R.Dt{Nil{}, False{}} : R.Dt}:
  (root, _) = found
  C.idle(prog, fuel, kind, c, all, root, rows)

def run.cover(+prog: R.Trie<R.Inst>, +fuel: Nat, +kind: U32, +c: U32, cover: Filled(prog, c, [0], Nil{}, Nil{})) ->
    {R.dfa.go(prog, fuel, R.dk.key(kind, Nil{}), Some{Chr{c}}) == R.Dt{Nil{}, False{}} : R.Dt}:
  (+all, (found, (_, (_, fill)))) = cover
  run.from(prog, fuel, kind, c, all, found, fill(Unit{}))

def run.first(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +kind: U32, +c: U32,
    certificate: Report(out, prog, c, [0], Nil{}, Nil{})) -> NoStart(out, prog, fuel, kind, c):
  match out:
    case None{}:
      Unit{}
    case Some{_}:
      no => run.cover(prog, fuel, kind, c, certificate(no))

def lead.from(start: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +kind: U32, +c: U32,
    no: NoStart(start, prog, fuel, kind, c)) -> NoStart(R.lead.of(start, fuel, prog), prog, fuel, kind, c):
  match start:
    case None{}:
      +seed : R.Fs = R.Fs{[0], Nil{}, Nil{}}
      run.first(R.first(fuel, True{}, prog, seed), prog, fuel, kind, c, first(fuel, True{}, prog, c, seed))
    case Some{_}:
      no

def lead(+prog: R.Trie<R.Inst>, +fuel: Nat, +kind: U32, +c: U32) ->
    NoStart(R.lead.of(R.first(fuel, False{}, prog, R.Fs{[0], Nil{}, Nil{}}), fuel, prog), prog, fuel, kind, c):
  +seed : R.Fs = R.Fs{[0], Nil{}, Nil{}}
  +start = R.first(fuel, False{}, prog, seed)
  lead.from(start, prog, fuel, kind, c, run.first(start, prog, fuel, kind, c, first(fuel, False{}, prog, c, seed)))

def BuiltSafe(re: R.Regex, +kind: U32, +c: U32) -> Type:
  R.Regex{prog, fuel, _, _, starts, _, _, _, _, _, _, _, _} = re
  NoStart(starts, prog, fuel, kind, c)

def build(+node: R.Node, groups: U32, +kind: U32, +c: U32) -> BuiltSafe(R.build(node, groups), kind, c):
  +insts = {R.ISave{0} <> R.emit(node, 1, [R.ISave{1}, R.IMatch{}]) : List<&2, R.Inst>}
  +fuel = Nat.add(Nat.mul(3n, List.length(&2, R.Inst, insts)), 2n)
  lead(R.trie.from(R.Inst, insts, 0, R.TTip{}), fuel, kind, c)

def CompiledSafe(re: Maybe<&2, R.Regex>, +kind: U32, +c: U32) -> Type:
  match re:
    case None{}:
      Unit
    case Some{r}:
      BuiltSafe(r, kind, c)

def compile.fin(st: R.Ps, +kind: U32, +c: U32) -> CompiledSafe(R.compile.fin(st), kind, c):
  match st:
    case R.PsFail{}:
      Unit{}
    case R.Ps{n, _, stack, alts, cur}:
      match stack:
        case Nil{}:
          build(R.alt.go(alts, R.seq(cur)), n, kind, c)
        case Con{_, _}:
          Unit{}

def compile.parse(toks: Maybe<&2, List<&2, R.Tok>>, +kind: U32, +c: U32) -> CompiledSafe(R.compile.parse(toks), kind, c):
  match toks:
    case None{}:
      Unit{}
    case Some{ts}:
      compile.fin(R.parse(ts, R.Ps{1, False{}, Nil{}, Nil{}, Nil{}}), kind, c)

# This is the set predicate. The packed ASCII table has a separate obligation.
def compile(pat: String, +kind: U32, +c: U32) -> CompiledSafe(R.compile(pat), kind, c):
  compile.parse(R.lex.tokens(pat), kind, c)
