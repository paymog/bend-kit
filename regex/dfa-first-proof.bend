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

def terminal(inst: Maybe<&2, R.Inst>, +pc: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match inst:
    case Some{R.ISet{_, _}}:
      pc <> rest
    case _:
      rest

def terminals(xs: List<&2, U32>, +prog: R.Trie<R.Inst>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+pc, t}:
      terminal(R.trie.at(R.Inst, prog, pc), pc, terminals(t, prog))

def Width(+prog: R.Trie<R.Inst>, +xs: List<&2, U32>, +sets: List<&2, R.Inst>) -> Data:
  {List.length(&2, U32, terminals(xs, prog)) == List.length(&2, R.Inst, sets) : Nat}

def bump(i: Maybe<&2, R.Inst>, n: Nat) -> Nat:
  match i:
    case Some{R.ISet{_, _}}:
      1n+n
    case _:
      n

def bumped(i: Maybe<&2, R.Inst>, +p: U32, +t: List<&2, U32>) ->
    {List.length(&2, U32, terminal(i, p, t)) == bump(i, List.length(&2, U32, t)) : Nat}:
  match i:
    case Some{R.ISet{_, _}}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.IAssert{_}}:
      {==}
    case Some{R.IMatch{}}:
      {==}
    case None{}:
      {==}

def counted(+prog: R.Trie<R.Inst>, +pc: U32, +seen: List<&2, U32>, +sets: List<&2, R.Inst>, +more: List<&2, R.Inst>,
    +i: Maybe<&2, R.Inst>, exact: {R.trie.at(R.Inst, prog, pc) == i : Maybe<&2, R.Inst>},
    charge: {bump(i, List.length(&2, R.Inst, sets)) == List.length(&2, R.Inst, more) : Nat}, prior: Width(prog, seen, sets)) ->
    Width(prog, pc <> seen, more):
  +t = terminals(seen, prog)
  +n = List.length(&2, U32, t)
  +m = List.length(&2, R.Inst, sets)
  %Equal.sym(Maybe<&2, R.Inst>, R.trie.at(R.Inst, prog, pc), i, exact) :
    {List.length(&2, U32, terminal(_, pc, t)) == List.length(&2, R.Inst, more) : Nat}
  %Equal.sym(Nat, List.length(&2, U32, terminal(i, pc, t)), bump(i, n), bumped(i, pc, t)) :
    {_ == List.length(&2, R.Inst, more) : Nat}
  Equal.trans(Nat, bump(i, n), bump(i, m), List.length(&2, R.Inst, more), Equal.cong(Nat, Nat, n0 => bump(i, n0), n, m, prior), charge)

# On success, every pending PC will be covered. Rows visited before this round
# are supplied by the caller after the recursive call reveals the final cover.
def Filled(+prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>, +got: List<&2, R.Inst>) -> Type:
  &all: List<&2, U32> ->
  Refs(todo, all) & Refs(seen, all) & {C.starts.at(sets, c) == False{} : Bool} &
    (C.Rows(seen, all, prog, c) -> C.Rows(all, all, prog, c)) & (Width(prog, seen, sets) -> Width(prog, all, got))

def Report(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>) -> Type:
  match out:
    case None{}:
      Unit
    case Some{got}:
      {C.starts.at(got, c) == False{} : Bool} -> Filled(prog, c, todo, seen, sets, got)

def State(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, st: R.Fs) -> Type:
  match st:
    case R.FsAny{}:
      Unit
    case R.Fs{todo, seen, sets}:
      Report(out, prog, c, todo, seen, sets)

def nil(+prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>, nope: {C.starts.at(sets, c) == False{} : Bool}) ->
    Filled(prog, c, Nil{}, seen, sets, sets):
  (seen, (Unit{}, (refs.self(seen), (nope, (rows => rows, size => size)))))

def skip.fill(+prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>, +got: List<&2, R.Inst>,
    member: C.In(pc, seen), inner: Filled(prog, c, todo, seen, sets, got)) -> Filled(prog, c, pc <> todo, seen, sets, got):
  (+all, (todoOk, (+seenOk, (nope, extend)))) = inner
  (all, ((ref.get(seen, all, pc, member, seenOk), todoOk), (seenOk, (nope, extend))))

def skip(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    member: C.In(pc, seen), inner: Report(out, prog, c, todo, seen, sets)) -> Report(out, prog, c, pc <> todo, seen, sets):
  match out:
    case None{}:
      Unit{}
    case Some{+got}:
      no => skip.fill(prog, c, pc, todo, seen, sets, got, member, inner(no))

def Derive(+inst: Maybe<&2, R.Inst>, +pc: U32, +c: Maybe<&2, Char>, +todo: List<&2, U32>, +sets: List<&2, R.Inst>, +next: List<&2, U32>, +more: List<&2, R.Inst>) -> Type:
  @+all:List<&2, U32> -> Refs(next, all) -> {C.starts.at(more, c) == False{} : Bool} ->
    Refs(todo, all) & {C.starts.at(sets, c) == False{} : Bool} & C.Row(inst, pc, all, c)

def add.pack(+prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    +got: List<&2, R.Inst>, +all: List<&2, U32>, head: C.In(pc, all), tail: Refs(seen, all), extend: C.Rows(pc <> seen, all, prog, c) -> C.Rows(all, all, prog, c),
    facts: Refs(todo, all) & {C.starts.at(sets, c) == False{} : Bool} & C.Row(R.trie.at(R.Inst, prog, pc), pc, all, c),
    width: Width(prog, seen, sets) -> Width(prog, all, got)) ->
    Filled(prog, c, pc <> todo, seen, sets, got):
  (pending, no, row) = facts
  (all, ((head, pending), (tail, (no, (old => extend((row, old)), width)))))

def add.fill(+prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    +next: List<&2, U32>, +more: List<&2, R.Inst>, +got: List<&2, R.Inst>, derive: Derive(R.trie.at(R.Inst, prog, pc), pc, c, todo, sets, next, more),
    account: Width(prog, seen, sets) -> Width(prog, pc <> seen, more),
    inner: Filled(prog, c, next, pc <> seen, more, got)) -> Filled(prog, c, pc <> todo, seen, sets, got):
  (+all, (todoOk, ((head, tail), (nope, (extend, width))))) = inner
  add.pack(prog, c, pc, todo, seen, sets, got, all, head, tail, extend, derive(all, todoOk, nope), proof => width(account(proof)))

def add(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    +next: List<&2, U32>, +more: List<&2, R.Inst>, derive: Derive(R.trie.at(R.Inst, prog, pc), pc, c, todo, sets, next, more),
    account: Width(prog, seen, sets) -> Width(prog, pc <> seen, more),
    inner: Report(out, prog, c, next, pc <> seen, more)) -> Report(out, prog, c, pc <> todo, seen, sets):
  match out:
    case None{}:
      Unit{}
    case Some{+got}:
      no => add.fill(prog, c, pc, todo, seen, sets, next, more, got, derive, account, inner(no))

def derive.one(+dst: U32, +todo: List<&2, U32>, +c: Maybe<&2, Char>, +sets: List<&2, R.Inst>, +all: List<&2, U32>,
    pending: Refs(dst <> todo, all), no: {C.starts.at(sets, c) == False{} : Bool}) ->
    Refs(todo, all) & {C.starts.at(sets, c) == False{} : Bool} & C.In(dst, all):
  (d, rest) = pending
  (rest, (no, d))

def derive.two(+x: U32, +y: U32, +todo: List<&2, U32>, +c: Maybe<&2, Char>, +sets: List<&2, R.Inst>, +all: List<&2, U32>,
    pending: Refs(x <> y <> todo, all), no: {C.starts.at(sets, c) == False{} : Bool}) ->
    Refs(todo, all) & {C.starts.at(sets, c) == False{} : Bool} & (+Sigma<C.In(x, all), _ => C.In(y, all)>):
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

def derive.set(c: Maybe<&2, Char>, +neg: Bool, +items: List<&2, R.Item>, +todo: List<&2, U32>, +sets: List<&2, R.Inst>, +all: List<&2, U32>,
    pending: Refs(todo, all), +no: {C.starts.at(R.ISet{neg, items} <> sets, c) == False{} : Bool}) ->
    Refs(todo, all) & {C.starts.at(sets, c) == False{} : Bool} & {C.set.hits(c, neg, items) == False{} : Bool}:
  match c:
    case None{}:
      (pending, ({==}, {==}))
    case Some{Chr{+x}}:
      +a = C.set.hits(Some{Chr{x}}, neg, items)
      +b = C.starts.at(sets, Some{Chr{x}})
      (pending, (or.right(a, b, no), or.left(a, b, no)))

def dead(f: Nat, +prog: R.Trie<R.Inst>, +thru: Bool, +c: Maybe<&2, Char>, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>) ->
    Report(R.first(f, thru, prog, R.FsAny{}), prog, c, pc <> todo, seen, sets):
  match f:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

def apply.add(+f: Nat, +prog: R.Trie<R.Inst>, +thru: Bool, +c: Maybe<&2, Char>, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    +next: List<&2, U32>, +more: List<&2, R.Inst>, derive: Derive(R.trie.at(R.Inst, prog, pc), pc, c, todo, sets, next, more),
    account: Width(prog, seen, sets) -> Width(prog, pc <> seen, more),
    inner: State(R.first(f, thru, prog, R.Fs{next, pc <> seen, more}), prog, c, R.Fs{next, pc <> seen, more})) ->
    Report(R.first(f, thru, prog, R.Fs{next, pc <> seen, more}), prog, c, pc <> todo, seen, sets):
  add(R.first(f, thru, prog, R.Fs{next, pc <> seen, more}), prog, c, pc, todo, seen, sets, next, more, derive, account, inner)

def add.row(+inst: Maybe<&2, R.Inst>, +f: Nat, +prog: R.Trie<R.Inst>, +thru: Bool, +c: Maybe<&2, Char>, +pc: U32,
    +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>, +next: List<&2, U32>, +more: List<&2, R.Inst>,
    +exact: {R.trie.at(R.Inst, prog, pc) == inst : Maybe<&2, R.Inst>}, derive: Derive(inst, pc, c, todo, sets, next, more),
    charge: {bump(inst, List.length(&2, R.Inst, sets)) == List.length(&2, R.Inst, more) : Nat},
    inner: State(R.first(f, thru, prog, R.Fs{next, pc <> seen, more}), prog, c, R.Fs{next, pc <> seen, more})) ->
    Report(R.first(f, thru, prog, R.Fs{next, pc <> seen, more}), prog, c, pc <> todo, seen, sets):
  apply.add(f, prog, thru, c, pc, todo, seen, sets, next, more,
    (%Equal.sym(Maybe<&2, R.Inst>, R.trie.at(R.Inst, prog, pc), inst, exact) : Derive(_, pc, c, todo, sets, next, more); derive),
    size => counted(prog, pc, seen, sets, more, inst, exact, charge, size), inner)

def visit.assert(thru: Bool, +k: U32, +f: Nat, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    exact: {R.trie.at(R.Inst, prog, pc) == Some{R.IAssert{k}} : Maybe<&2, R.Inst>},
    inner: State(R.first(f, thru, prog, R.first.inst(thru, Some{R.IAssert{k}}, pc, todo, pc <> seen, sets)), prog, c,
      R.first.inst(thru, Some{R.IAssert{k}}, pc, todo, pc <> seen, sets))) ->
    Report(R.first(f, thru, prog, R.first.inst(thru, Some{R.IAssert{k}}, pc, todo, pc <> seen, sets)), prog, c, pc <> todo, seen, sets):
  match thru:
    case False{}:
      dead(f, prog, False{}, c, pc, todo, seen, sets)
    case True{}:
      +dst = (pc + 1 : U32)
      add.row(Some{R.IAssert{k}}, f, prog, True{}, c, pc, todo, seen, sets, dst <> todo, sets, exact, derive.one(dst, todo, c, sets), {==}, inner)

def visit(inst: Maybe<&2, R.Inst>, +thru: Bool, +f: Nat, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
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
      add.row(Some{R.IJmp{x}}, f, prog, thru, c, pc, todo, seen, sets, x <> todo, sets, exact, derive.one(x, todo, c, sets), {==}, inner)
    case Some{R.ISplit{+x, +y}}:
      add.row(Some{R.ISplit{x, y}}, f, prog, thru, c, pc, todo, seen, sets, x <> y <> todo, sets, exact, derive.two(x, y, todo, c, sets), {==}, inner)
    case Some{R.ISave{k}}:
      +dst = (pc + 1 : U32)
      add.row(Some{R.ISave{k}}, f, prog, thru, c, pc, todo, seen, sets, dst <> todo, sets, exact, derive.one(dst, todo, c, sets), {==}, inner)
    case Some{R.ISet{+neg, +items}}:
      +inst : R.Inst = R.ISet{neg, items}
      add.row(Some{inst}, f, prog, thru, c, pc, todo, seen, sets, todo, inst <> sets, exact,
        (+all => pending => no => derive.set(c, neg, items, todo, sets, all, pending, no)), {==}, inner)

def expand(hit: Bool, +f: Nat, +thru: Bool, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>, +sets: List<&2, R.Inst>,
    seenEq: {List.contains(~U32, ~U32.is_eq, seen, pc) == hit : Bool},
    inner: State(R.first(f, thru, prog, R.first.seen(thru, hit, prog, pc, todo, seen, sets)), prog, c, R.first.seen(thru, hit, prog, pc, todo, seen, sets))) ->
    Report(R.first(f, thru, prog, R.first.seen(thru, hit, prog, pc, todo, seen, sets)), prog, c, pc <> todo, seen, sets):
  match hit:
    case False{}:
      visit(R.trie.at(R.Inst, prog, pc), thru, f, prog, c, pc, todo, seen, sets, {==}, inner)
    case True{}:
      skip(R.first(f, thru, prog, R.Fs{todo, seen, sets}), prog, c, pc, todo, seen, sets, seenEq, inner)

def first(+f: Nat, +thru: Bool, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +st: R.Fs) ->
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

def RootCover(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>) -> Type:
  match out:
    case None{}:
      Unit
    case Some{sets}:
      {C.starts.at(sets, c) == False{} : Bool} ->
        &pcs: List<&2, U32> -> C.In(0, pcs) & C.Rows(pcs, pcs, prog, c)

def root.unpack(+prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +got: List<&2, R.Inst>, proof: Filled(prog, c, [0], Nil{}, Nil{}, got)) ->
    &pcs: List<&2, U32> -> C.In(0, pcs) & C.Rows(pcs, pcs, prog, c):
  (+pcs, ((root, _), (_, (_, (fill, _))))) = proof
  (pcs, (root, fill(Unit{})))

def root.cover(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>,
    proof: Report(out, prog, c, [0], Nil{}, Nil{})) -> RootCover(out, prog, c):
  match out:
    case None{}:
      Unit{}
    case Some{+got}:
      no => root.unpack(prog, c, got, proof(no))

def Sized(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>) -> Type:
  match out:
    case None{}:
      Unit
    case Some{sets}:
      &pcs: List<&2, U32> -> C.In(0, pcs) & C.Rows(pcs, pcs, prog, None{}) & Width(prog, pcs, sets)

def root.sized.fill(+prog: R.Trie<R.Inst>, +got: List<&2, R.Inst>, proof: Filled(prog, None{}, [0], Nil{}, Nil{}, got)) ->
    Sized(Some{got}, prog):
  (+pcs, ((root, _), (_, (_, (fill, width))))) = proof
  (pcs, (root, (fill(Unit{}), width({==}))))

def root.sized(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, proof: Report(out, prog, None{}, [0], Nil{}, Nil{})) ->
    Sized(out, prog):
  match out:
    case None{}:
      Unit{}
    case Some{+got}:
      root.sized.fill(prog, got, proof({==}))

# The cover contains one terminal PC for each set collected by the real walk.
def sized(+fuel: Nat, +prog: R.Trie<R.Inst>) -> Sized(R.first(fuel, False{}, prog, R.Fs{[0], Nil{}, Nil{}}), prog):
  +seed = {R.Fs{[0], Nil{}, Nil{}} : R.Fs}
  root.sized(R.first(fuel, False{}, prog, seed), prog, first(fuel, False{}, prog, None{}, seed))

def chosen(only: Bool, +out: Maybe<&2, List<&2, R.Inst>>, +fuel: Nat, +prog: R.Trie<R.Inst>) -> Maybe<&2, List<&2, R.Inst>>:
  Bool.pick(Maybe<&2, List<&2, R.Inst>>, only, out, R.lead.of(out, fuel, prog))

def root.chosen(only: Bool, +out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: Maybe<&2, Char>,
    proof: RootCover(out, prog, c)) -> RootCover(chosen(only, out, fuel, prog), prog, c):
  match only:
    case True{}:
      proof
    case False{}:
      match out:
        case Some{_}:
          proof
        case None{}:
          +seed : R.Fs = R.Fs{[0], Nil{}, Nil{}}
          root.cover(R.first(fuel, True{}, prog, seed), prog, c, first(fuel, True{}, prog, c, seed))

def sets(only: Bool, re: R.Regex) -> Maybe<&2, List<&2, R.Inst>>:
  R.Regex{_, _, _, start, lead, _, _, _, _, _, _, _, _} = re
  Bool.pick(Maybe<&2, List<&2, R.Inst>>, only, start, lead)

def Covered(r: Maybe<&2, R.Regex>, +only: Bool, +c: Maybe<&2, Char>) -> Type:
  match r:
    case None{}:
      Unit
    case Some{+re}:
      R.Regex{prog, _, _, _, _, _, _, _, _, _, _, _, _} = re
      RootCover(sets(only, re), prog, c)

def build.cover(only: Bool, +node: R.Node, +groups: U32, +c: Maybe<&2, Char>) ->
    Covered(Some{R.build(node, groups)}, only, c):
  +insts = {R.ISave{0} <> R.emit(node, 1, [R.ISave{1}, R.IMatch{}]) : List<&2, R.Inst>}
  +fuel = Nat.add(Nat.mul(3n, List.length(&2, R.Inst, insts)), 2n)
  +prog = R.trie.from(R.Inst, insts, 0, R.TTip{})
  +seed : R.Fs = R.Fs{[0], Nil{}, Nil{}}
  +start = R.first(fuel, False{}, prog, seed)
  root.chosen(only, start, prog, fuel, c, root.cover(start, prog, c, first(fuel, False{}, prog, c, seed)))

def compile.fin(st: R.Ps, +only: Bool, +c: Maybe<&2, Char>) -> Covered(R.compile.fin(st), only, c):
  match st:
    case R.PsFail{}:
      Unit{}
    case R.Ps{n, _, stack, alts, cur}:
      match stack:
        case Nil{}:
          build.cover(only, R.alt.go(alts, R.seq(cur)), n, c)
        case Con{_, _}:
          Unit{}

def compile.parse(toks: Maybe<&2, List<&2, R.Tok>>, +only: Bool, +c: Maybe<&2, Char>) -> Covered(R.compile.parse(toks), only, c):
  match toks:
    case None{}:
      Unit{}
    case Some{ts}:
      compile.fin(R.parse(ts, R.Ps{1, False{}, Nil{}, Nil{}, Nil{}}), only, c)

def compile.cover(pat: String, +only: Bool, +c: Maybe<&2, Char>) -> Covered(R.compile(pat), only, c):
  compile.parse(R.lex.tokens(pat), only, c)

def NoScan(+prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>, +any: Bool, +init: List<&2, Maybe<&2, U32>>) -> Data:
  {R.scan(R.close(fuel, prog, pos, prev, c, R.Cl{[R.Th{0, init}], R.TTip{}, Nil{}}), prog, c, any, R.Sc{Nil{}, None{}, False{}}) ==
    R.Sc{Nil{}, None{}, False{}} : R.Sc}

def scan.from(+prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>, +any: Bool, +init: List<&2, Maybe<&2, U32>>,
    cover: &pcs: List<&2, U32> -> C.In(0, pcs) & C.Rows(pcs, pcs, prog, c)) ->
    NoScan(prog, fuel, pos, prev, c, any, init):
  (all, (root, rows)) = cover
  C.seed(prog, fuel, pos, prev, c, any, init, all, root, rows)

def NoStart(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +kind: U32, +c: U32) -> Type:
  match out:
    case None{}:
      Unit
    case Some{sets}:
      {R.starts(sets, c) == False{} : Bool} ->
        {R.dfa.go(prog, fuel, R.dk.key(kind, Nil{}), Some{Chr{c}}) == R.Dt{Nil{}, False{}} : R.Dt}

def no.start(out: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +kind: U32, +c: U32,
    cover: RootCover(out, prog, Some{Chr{c}})) -> NoStart(out, prog, fuel, kind, c):
  match out:
    case None{}:
      Unit{}
    case Some{_}:
      no =>
        %Equal.sym(R.Sc, R.scan(R.close(fuel, prog, 0, R.dk.prev(kind), Some{Chr{c}}, R.Cl{[R.Th{0, Nil{}}], R.TTip{}, Nil{}}),
          prog, Some{Chr{c}}, True{}, R.Sc{Nil{}, None{}, False{}}), R.Sc{Nil{}, None{}, False{}},
          scan.from(prog, fuel, 0, R.dk.prev(kind), Some{Chr{c}}, True{}, Nil{}, cover(no))) :
          {R.dt.of(_) == R.Dt{Nil{}, False{}} : R.Dt}
        {==}

def CompiledSafe(re: Maybe<&2, R.Regex>, +kind: U32, +c: U32) -> Type:
  match re:
    case None{}:
      Unit
    case Some{R.Regex{prog, fuel, _, _, lead, _, _, _, _, _, _, _, _}}:
      NoStart(lead, prog, fuel, kind, c)

def no.lead(re: Maybe<&2, R.Regex>, +kind: U32, +c: U32, cover: Covered(re, False{}, Some{Chr{c}})) -> CompiledSafe(re, kind, c):
  match re:
    case None{}:
      Unit{}
    case Some{R.Regex{prog, fuel, _, _, lead, _, _, _, _, _, _, _, _}}:
      no.start(lead, prog, fuel, kind, c, cover)

def BuiltSafe(re: R.Regex, +kind: U32, +c: U32) -> Type:
  CompiledSafe(Some{re}, kind, c)

def build(+node: R.Node, +groups: U32, +kind: U32, +c: U32) -> BuiltSafe(R.build(node, groups), kind, c):
  no.lead(Some{R.build(node, groups)}, kind, c, build.cover(False{}, node, groups, Some{Chr{c}}))

# This is the set predicate. The packed ASCII table has a separate obligation.
def compile(+pat: String, +kind: U32, +c: U32) -> CompiledSafe(R.compile(pat), kind, c):
  no.lead(R.compile(pat), kind, c, compile.cover(pat, False{}, Some{Chr{c}}))

def scan.vm(st: R.Vm, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +any: Bool) -> R.Sc:
  R.Vm{xs, best} = st
  R.scan(xs, prog, c, any, R.Sc{Nil{}, best, False{}})

def seed.skips(c: Maybe<&2, Char>, +sets: List<&2, R.Inst>) ->
    {R.seed.skip(Nil{}, None{}, Some{sets}, c) == Bool.not(C.starts.at(sets, c)) : Bool}:
  match c:
    case None{}:
      {==}
    case Some{Chr{_}}:
      {==}

def seed.scan(miss: Bool, +prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>, +any: Bool,
    +init: List<&2, Maybe<&2, U32>>, prove: {miss == True{} : Bool} -> NoScan(prog, fuel, pos, prev, c, any, init)) ->
    {scan.vm(R.run.seed(miss, Nil{}, None{}, prog, fuel, init, pos, prev, c), prog, c, any) ==
      scan.vm(R.run.seed(False{}, Nil{}, None{}, prog, fuel, init, pos, prev, c), prog, c, any) : R.Sc}:
  match miss:
    case False{}:
      {==}
    case True{}:
      Equal.sym(R.Sc, scan.vm(R.run.seed(False{}, Nil{}, None{}, prog, fuel, init, pos, prev, c), prog, c, any),
        R.Sc{Nil{}, None{}, False{}}, prove({==}))

def seed.miss(hit: Bool, h: {Bool.not(hit) == True{} : Bool}) -> {hit == False{} : Bool}:
  match hit:
    case False{}:
      {==}
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)

def seed.close(start: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>,
    +any: Bool, +init: List<&2, Maybe<&2, U32>>, cover: RootCover(start, prog, c)) ->
    {scan.vm(R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, fuel, init, start, pos, prev, c), prog, c, any) ==
      scan.vm(R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, fuel, init, None{}, pos, prev, c), prog, c, any) : R.Sc}:
  match start:
    case None{}:
      {==}
    case Some{+sets}:
      +hit = C.starts.at(sets, c)
      %Equal.sym(Bool, R.seed.skip(Nil{}, None{}, Some{sets}, c), Bool.not(hit), seed.skips(c, sets)) :
        {scan.vm(R.run.seed(_, Nil{}, None{}, prog, fuel, init, pos, prev, c), prog, c, any) ==
          scan.vm(R.run.seed(False{}, Nil{}, None{}, prog, fuel, init, pos, prev, c), prog, c, any) : R.Sc}
      seed.scan(Bool.not(hit), prog, fuel, pos, prev, c, any, init,
        miss => scan.from(prog, fuel, pos, prev, c, any, init, cover(seed.miss(hit, miss))))

def StartScan(re: Maybe<&2, R.Regex>, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>, +any: Bool,
    +init: List<&2, Maybe<&2, U32>>) -> Data:
  match re:
    case None{}:
      Unit
    case Some{R.Regex{+prog, +fuel, _, start, _, _, _, _, _, _, _, _, _}}:
      {scan.vm(R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, fuel, init, start, pos, prev, c), prog, c, any) ==
        scan.vm(R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, fuel, init, None{}, pos, prev, c), prog, c, any) : R.Sc}

def compile.seed.use(re: Maybe<&2, R.Regex>, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>, +any: Bool,
    +init: List<&2, Maybe<&2, U32>>, cover: Covered(re, True{}, c)) -> StartScan(re, pos, prev, c, any, init):
  match re:
    case None{}:
      Unit{}
    case Some{R.Regex{prog, fuel, _, start, _, _, _, _, _, _, _, _, _}}:
      seed.close(start, prog, fuel, pos, prev, c, any, init, cover)

# Omitting a fresh Pike seed preserves the next scan, including EOF and captures.
def compile.seed(+pat: String, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>, +any: Bool,
    +init: List<&2, Maybe<&2, U32>>) -> StartScan(R.compile(pat), pos, prev, c, any, init):
  compile.seed.use(R.compile(pat), pos, prev, c, any, init, compile.cover(pat, True{}, c))
