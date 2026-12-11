import Base
import ./regex.bend as R
import ./closure-coverage-proof.bend as C
import ./closure-graph-proof.bend as G
import ./closure-union-proof.bend as U
import ./closure-sound-proof.bend as Sound
import ./closure-reach-proof.bend as In
import ./closure-range-proof.bend as Range
import ./dfa-lead-closure-proof.bend as Cover
import ./dfa-first-proof.bend as Member
import ./pike-scan-mask-proof.bend as S
import ./pike-closure-mask-proof.bend as M
import ./pike-mask-stable-proof.bend as Stable
import ./pike-mask-build-proof.bend as Build
import ./pike-proof-table.bend as T
import ./pike-seen-proof.bend as Seen
import ./closure-budget-proof.bend as Budget
import ./emit-target-proof.bend as Target
import ./emit-width-proof.bend as W
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/nat.bend as N

type Where is Data:
  Where{ctx: C.Context, after: R.Trie<Unit>}

def context(e: Where) -> C.Context:
  Where{ctx, _} = e
  ctx

def qualifying(+e: Where, +p: U32) -> Bool:
  Where{C.Context{xs, _, c}, after} = e
  S.matters(R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), p), c, p, after)

def any(xs: List<&2, U32>, +e: Where) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{p, t}:
      Bool.or(qualifying(e, p), any(t, e))

def yes.cons(+e: Where, +p: U32, +q: U32, +t: List<&2, U32>, loc: {q == p : U32} | Cover.In(p, t),
    good: {qualifying(e, p) == True{} : Bool}, rest: Cover.In(p, t) -> {qualifying(e, p) == True{} : Bool} -> {Bool.or(qualifying(e, q), any(t, e)) == True{} : Bool}) ->
    {Bool.or(qualifying(e, q), any(t, e)) == True{} : Bool}:
  match loc:
    case Inl{eq}:
      +same = Equal.trans(Bool, qualifying(e, q), qualifying(e, p), True{}, Equal.cong(U32, Bool, x => qualifying(e, x), q, p, eq), good)
      %Equal.sym(Bool, qualifying(e, q), True{}, same) : {Bool.or(_, any(t, e)) == True{} : Bool}
      {==}
    case Inr{found}:
      rest(found, good)

def yes(+xs: List<&2, U32>, +e: Where, +p: U32, member: Cover.In(p, xs), good: {qualifying(e, p) == True{} : Bool}) ->
    {any(xs, e) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Budget.impossible(Equal.sym(Bool, False{}, True{}, member)))
    case Con{+q, +t}:
      yes.cons(e, p, q, t, In.split(U32.is_eq(q, p), q, p, t, {==}, member), good,
        tail => accepted => C.or.yes(qualifying(e, q), any(t, e), yes(t, e, p, tail, accepted)))

def Hit(+xs: List<&2, U32>, +e: Where) -> Data:
  +Sigma<U32, p => +Sigma<Cover.In(p, xs), _ => {qualifying(e, p) == True{} : Bool}>>

def lift(+e: Where, +p: U32, +t: List<&2, U32>, hit: Hit(t, e)) -> Hit(p <> t, e):
  (+q, (found, good)) = hit
  (q, (In.skip(p, q, t, found), good))

def some.case(flag: Bool, +e: Where, +p: U32, +t: List<&2, U32>, eq: {qualifying(e, p) == flag : Bool},
    good: {Bool.or(flag, any(t, e)) == True{} : Bool}, again: {any(t, e) == True{} : Bool} -> Hit(t, e)) -> Hit(p <> t, e):
  match flag:
    case True{}:
      (p, (Member.ref.head(p, t), eq))
    case False{}:
      lift(e, p, t, again(good))

def some(xs: List<&2, U32>, +e: Where, good: {any(xs, e) == True{} : Bool}) -> Hit(xs, e):
  match xs:
    case Nil{}:
      Empty.absurd(Hit(Nil{}, e), Budget.impossible(Equal.sym(Bool, False{}, True{}, good)))
    case Con{+p, +t}:
      some.case(qualifying(e, p), e, p, t, {==}, good, next => some(t, e, next))

def terminals(e: Where, +p: U32) -> List<&2, U32>:
  G.emitted(U.walk(context(e), [p]))

def accepts(+e: Where, +p: U32) -> Bool:
  any(terminals(e, p), e)

def path.root(+g: G.Graph, +p: U32) -> Sound.Reach(g, [p], p):
  (Sound.Root{}, Member.ref.head(p, Nil{}))

def path.base(+g: G.Graph, +p: U32, +k: U32, +q: U32, edge: Cover.In(k, G.succ(g, p)), either: {k == q : U32} | Cover.In(q, Nil{})) ->
    Sound.Reach(g, [p], q):
  match either:
    case Inl{eq}:
      %eq : Sound.Reach(g, [p], _)
      Sound.follow(g, [p], p, k, path.root(g, p), edge)
    case Inr{absent}:
      Empty.absurd(Sound.Reach(g, [p], q), Budget.impossible(Equal.sym(Bool, False{}, True{}, absent)))

def path.prepend(route: Sound.Route, +g: G.Graph, +p: U32, +k: U32, +q: U32, +edge: Cover.In(k, G.succ(g, p)),
    path: Sound.Path(route, g, [k], q)) -> Sound.Reach(g, [p], q):
  match route:
    case Sound.Root{}:
      path.base(g, p, k, q, edge, In.split(U32.is_eq(k, q), k, q, Nil{}, {==}, path))
    case Sound.Hop{+i, prev}:
      (pr, step) = path
      Sound.follow(g, [p], i, q, path.prepend(prev, g, p, k, i, edge, pr), step)

def pre(+g: G.Graph, +p: U32, +k: U32, +q: U32, edge: Cover.In(k, G.succ(g, p)), path: Sound.Reach(g, [k], q)) -> Sound.Reach(g, [p], q):
  (route, proof) = path
  path.prepend(route, g, p, k, q, edge, proof)

def emits(+i: Maybe<&2, R.Inst>, +c: Maybe<&2, Char>, +q: U32, +after: R.Trie<Unit>,
    proof: {S.matters(i, c, q, after) == True{} : Bool}) -> {G.terminal(i) == True{} : Bool}:
  match i:
    case Some{R.IMatch{}}:
      {==}
    case Some{R.ISet{_, _}}:
      {==}
    case Some{R.IAssert{_}}:
      proof
    case Some{R.ISplit{_, _}}:
      proof
    case Some{R.IJmp{_}}:
      proof
    case Some{R.ISave{_}}:
      proof
    case None{}:
      proof

def hit.path(e: Where, +p: U32, +q: U32, +code: C.Bounded<C.instructions(context(e))>, +inrange: Target.At(C.size(context(e)), p),
    path: Sound.Reach(C.graph(context(e)), [p], q), +good: {qualifying(e, q) == True{} : Bool}) -> {accepts(e, p) == True{} : Bool}:
  Where{C.Context{+xs, +prev, +c}, +after} = e
  +ctx : C.Context = C.Context{xs, prev, c}
  +v : Where = Where{ctx, after}
  +op = R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), q)
  yes(terminals(v, p), v, q, U.complete.bounded(ctx, [p], q, code, (inrange, Unit{}), U.one.drains.bounded(ctx, p, code, inrange), path,
    emits(op, c, q, after, good)), good)

def via(+e: Where, +p: U32, +k: U32, +code: C.Bounded<C.instructions(context(e))>, +valid: Target.At(C.size(context(e)), p),
    edge: Cover.In(k, G.succ(C.graph(context(e)), p)), witness: Hit(terminals(e, k), e)) -> {accepts(e, p) == True{} : Bool}:
  (+q, (found, good)) = witness
  +ctx = context(e)
  hit.path(e, p, q, code, valid, pre(C.graph(ctx), p, k, q, edge, U.pc.list(ctx, [k], q, found)), good)

type Stage is Data:
  Stage{xs: List<&2, R.Inst>, prev: Maybe<&2, Char>, c: Maybe<&2, Char>, after: R.Trie<Unit>, code: C.Bounded<xs>}

def location(env: Stage) -> Where:
  Stage{xs, prev, c, after, _} = env
  Where{C.Context{xs, prev, c}, after}

def limit(env: Stage) -> Nat:
  Stage{xs, _, _, _, _} = env
  W.length(xs)

def mask(+env: Stage) -> R.Trie<Unit>:
  Build.make(Where, accepts, limit(env), location(env))

def setting(env: Stage) -> Stable.Setting:
  Stage{+xs, +prev, +c, +after, +code} = env
  Stable.Setting{C.graph(C.Context{xs, prev, c}), mask(Stage{xs, prev, c, after, code})}

def transfer(env: Stage) -> S.Transition:
  Stage{+xs, +prev, +c, +after, +code} = env
  S.Transition{R.trie.from(R.Inst, xs, 0, R.TTip{}), c, mask(Stage{xs, prev, c, after, code}), after}

def exact(+env: Stage, +p: U32, valid: Target.At(limit(env), p)) -> {Budget.marked(mask(env), p) == accepts(location(env), p) : Bool}:
  Stage{+xs, prev, c, after, code} = env
  Build.found(Where, accepts, xs, Where{C.Context{xs, prev, c}, after}, p, code, valid)

def negate(flag: Bool, contradict: {flag == True{} : Bool} -> Empty) -> {flag == False{} : Bool}:
  match flag:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, contradict({==}))
    case False{}:
      {==}

def no.kid(+env: Stage, +p: U32, +q: U32, parent: Target.At(limit(env), p), +child: Target.At(limit(env), q),
    edge: Cover.In(q, G.succ(C.graph(context(location(env))), p)), off: {accepts(location(env), p) == False{} : Bool}) ->
    {Budget.marked(mask(env), q) == False{} : Bool}:
  Stage{+xs, +prev, +c, +after, +code} = env
  +e : Stage = Stage{xs, prev, c, after, code}
  +place = location(e)
  +b = accepts(place, q)
  Equal.trans(Bool, Budget.marked(mask(e), q), b, False{}, exact(e, q, child), negate(b,
    yes => Budget.impossible(Equal.trans(Bool, True{}, accepts(place, p), False{},
      Equal.sym(Bool, accepts(place, p), True{}, via(place, p, q, code, parent, edge, some(terminals(place, q), place, yes))), off))))

def no.kids(kids: List<&2, U32>, +env: Stage, +p: U32, +parent: Target.At(limit(env), p), +off: {accepts(location(env), p) == False{} : Bool},
    inrange: Range.Live(kids, limit(env)), every: Member.Refs(kids, G.succ(C.graph(context(location(env))), p))) -> M.EmptyMask(kids, mask(env)):
  match kids:
    case Nil{}:
      Unit{}
    case Con{+q, +t}:
      (child, rest) = inrange
      (head, tail) = every
      (no.kid(env, p, q, parent, child, head, off), no.kids(t, env, p, parent, off, rest, tail))

def word.at(env: Stage, +k: Nat, proof: N.lt(k, limit(env))) -> Target.At(limit(env), U32.from_nat(k)):
  Stage{xs, _, _, _, code} = env
  Seen.word.at(xs, code, k, proof)

def no.succ(+env: Stage, +p: U32, +valid: Target.At(limit(env), p), off: {Budget.marked(mask(env), p) == False{} : Bool}) ->
    M.EmptyMask(G.succ(C.graph(context(location(env))), p), mask(env)):
  Stage{+xs, +prev, +c, +after, +code} = env
  +e : Stage = Stage{xs, prev, c, after, code}
  +ctx = context(location(e))
  +children = G.succ(C.graph(ctx), p)
  +hit = accepts(location(e), p)
  no.kids(children, e, p, valid,
    Equal.trans(Bool, hit, Budget.marked(mask(e), p), False{}, Equal.sym(Bool, Budget.marked(mask(e), p), hit, exact(e, p, valid)), off),
    C.children.bounded(ctx, p, code, valid), Member.refs.self(children))

def stable.if(on: Bool, +env: Stage, +p: U32, +same: {Budget.marked(mask(env), p) == on : Bool}, valid: Target.At(limit(env), p)) ->
    Stable.Cell(setting(env), p):
  match on env:
    case True{} Stage{+xs, +prev, +c, +after, +code}:
      +e : Stage = Stage{xs, prev, c, after, code}
      %Equal.sym(Bool, Budget.marked(mask(e), p), True{}, same) : Stable.CellAt(_, C.graph(C.Context{xs, prev, c}), mask(e), p)
      Unit{}
    case False{} Stage{+xs, +prev, +c, +after, +code}:
      +e : Stage = Stage{xs, prev, c, after, code}
      %Equal.sym(Bool, Budget.marked(mask(e), p), False{}, same) : Stable.CellAt(_, C.graph(C.Context{xs, prev, c}), mask(e), p)
      no.succ(e, p, valid, same)

def stable.cell(+env: Stage, +k: Nat, valid: N.lt(k, limit(env))) -> Stable.Cell(setting(env), U32.from_nat(k)):
  +p = U32.from_nat(k)
  stable.if(Budget.marked(mask(env), p), env, p, {==}, word.at(env, k, valid))

def stable(+env: Stage) -> Stable.Closed(limit(env), C.graph(context(location(env))), mask(env)):
  Stage{+xs, +prev, +c, +after, +code} = env
  +n = W.length(xs)
  T.make(Stage, Stable.Setting, Stable.Cell, setting, limit, stable.cell, n, Stage{xs, prev, c, after, code}, N.le_refl(n))

def no.emit(+env: Stage, +p: U32, +valid: Target.At(limit(env), p), off: {Budget.marked(mask(env), p) == False{} : Bool}) ->
    {qualifying(location(env), p) == False{} : Bool}:
  Stage{+xs, +prev, +c, +after, +code} = env
  +e : Stage = Stage{xs, prev, c, after, code}
  +loc = location(e)
  +ctx = context(loc)
  +q = qualifying(loc, p)
  +hit = accepts(loc, p)
  negate(q, good => Budget.impossible(Equal.trans(Bool, True{}, hit, False{},
    Equal.sym(Bool, hit, True{}, hit.path(loc, p, p, code, valid, path.root(C.graph(ctx), p), good)),
    Equal.trans(Bool, hit, Budget.marked(mask(e), p), False{}, Equal.sym(Bool, Budget.marked(mask(e), p), hit, exact(e, p, valid)), off))))

def emits.if(on: Bool, +env: Stage, +p: U32, +same: {Budget.marked(mask(env), p) == on : Bool}, valid: Target.At(limit(env), p)) ->
    S.Cell(transfer(env), p):
  match on env:
    case True{} Stage{+xs, +prev, +c, +after, +code}:
      +e : Stage = Stage{xs, prev, c, after, code}
      +op = R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), p)
      %Equal.sym(Bool, Budget.marked(mask(e), p), True{}, same) : S.CellAt(_, op, c, p, after)
      Unit{}
    case False{} Stage{+xs, +prev, +c, +after, +code}:
      +e : Stage = Stage{xs, prev, c, after, code}
      +op = R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), p)
      %Equal.sym(Bool, Budget.marked(mask(e), p), False{}, same) : S.CellAt(_, op, c, p, after)
      no.emit(e, p, valid, same)

def emits.cell(+env: Stage, +k: Nat, valid: N.lt(k, limit(env))) -> S.Cell(transfer(env), U32.from_nat(k)):
  +p = U32.from_nat(k)
  emits.if(Budget.marked(mask(env), p), env, p, {==}, word.at(env, k, valid))

def safe(+env: Stage) -> S.Safe(limit(env), transfer(env)):
  +n = limit(env)
  T.make(Stage, S.Transition, S.Cell, transfer, limit, emits.cell, n, env, N.le_refl(n))
