import Base
import ./regex.bend as R
import ./backtrack-model.bend as Model
import ./pike-priority-scan-proof.bend as O
import ./pike-priority-prefix-proof.bend as P

type Env is Data:
  At{text: String, budget: Nat, prog: R.Trie<R.Inst>, pos: U32, prev: Maybe<&2, Char>}

def next(+e: Env, th: R.Th) -> Model.Answer():
  match e:
    case At{SNil{}, _, _, _, _}:
      None{}
    case At{SCon{+c, tail}, f, prog, +p, _}:
      Model.anchored(tail, f, prog, (p + 1 : U32), Some{c}, th)

def fallback(+e: Env, f: Nat, todo: List<&2, R.Th>, seen: R.Trie<Unit>) -> Model.Answer():
  At{text, budget, prog, p, prev} = e
  Model.run(text, f, budget, prog, p, prev, todo, seen)

def read(+e: Env, xs: List<&2, R.Th>) -> Model.Answer():
  At{+s, +f, +prog, +p, +prev} = e
  O.interpret(Env, next, At{s, f, prog, p, prev}, List.reverse(&2, R.Th, xs), prog, String.get(s, 0n), None{})

def value(+e: Env, f: Nat, st: R.Cl) -> Model.Answer():
  R.Cl{todo, seen, out} = st
  O.prefer(read(e, out), fallback(e, f, todo, seen))

def result(+e: Env, f: Nat, st: R.Cl) -> Model.Answer():
  At{+s, +budget, +prog, +p, +prev} = e
  O.interpret(Env, next, At{s, budget, prog, p, prev}, R.close(f, prog, p, prev, String.get(s, 0n), st), prog, String.get(s, 0n), None{})

def chosen(+e: Env, f: Nat, choice: Model.Choice, seen: R.Trie<Unit>) -> Model.Answer():
  Model.resolve(choice, th => next(e, th), todo => fallback(e, f, todo, seen))

def right.none(a: Model.Answer()) -> {O.prefer(a, None{}) == a : Model.Answer()}:
  match a:
    case None{}:
      {==}
    case Some{_}:
      {==}

def or_else(a: Model.Answer(), +b: Model.Answer()) -> {Model.or_else(a, _ => b) == O.prefer(a, b) : Model.Answer()}:
  match a:
    case None{}:
      {==}
    case Some{_}:
      {==}

def terminal(+e: Env, +p: U32, caps: List<&2, Maybe<&2, U32>>) -> Model.Answer():
  At{+s, +f, +prog, +pos, +prev} = e
  O.terminal(Env, next, At{s, f, prog, pos, prev}, R.trie.at(R.Inst, prog, p), p, caps, String.get(s, 0n))
def snoc(+e: Env, +out: List<&2, R.Th>, +p: U32, +caps: List<&2, Maybe<&2, U32>>) ->
    {read(e, R.Th{p, caps} <> out) == O.prefer(read(e, out), terminal(e, p, caps)) : Model.Answer()}:
  At{+s, +fuel, +prog, +pos, +prev} = e
  +env : Env = At{s, fuel, prog, pos, prev}
  +h : R.Th = R.Th{p, caps}
  +c = String.get(s, 0n)
  %Equal.sym(List<&2, R.Th>, List.reverse.go(&2, R.Th, out, [h]), List.append(&2, R.Th, List.reverse(&2, R.Th, out), [h]),
    P.reverse.acc(out, Nil{}, [h])) : {O.interpret(Env, next, env, _, prog, c, None{}) == O.prefer(read(env, out), terminal(env, p, caps)) : Model.Answer()}
  +old = read(env, out)
  +tick = terminal(env, p, caps)
  Equal.trans(Model.Answer(), O.interpret(Env, next, env, List.append(&2, R.Th, List.reverse(&2, R.Th, out), [h]), prog, c, None{}),
    O.prefer(old, O.prefer(tick, None{})), O.prefer(old, tick),
    O.interpret.append(Env, next, env, List.reverse(&2, R.Th, out), [h], prog, c, None{}),
    Equal.cong(Model.Answer(), Model.Answer(), ans => O.prefer(old, ans), O.prefer(tick, None{}), tick, right.none(tick)))


def after.hit(+e: Env, +f: Nat, hit: Bool, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>, +seen: R.Trie<Unit>) ->
    {chosen(e, f, Model.advance(hit, p, caps, tail), seen) ==
      O.prefer(Bool.pick(Model.Answer(), hit, next(e, R.Th{(p + 1 : U32), caps}), None{}), fallback(e, f, tail, seen)) : Model.Answer()}:
  match hit:
    case False{}:
      {==}
    case True{}:
      or_else(next(e, R.Th{(p + 1 : U32), caps}), fallback(e, f, tail, seen))

def after.assert(+e: Env, +f: Nat, ok: Bool, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>) ->
    {value(e, f, R.close.assert(ok, p, caps, tail, seen, out)) == O.prefer(read(e, out), chosen(e, f, Model.select(ok, p, caps, tail), seen)) : Model.Answer()}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

def after.emit(+e: Env, +f: Nat, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    +choice: Model.Choice, eq: {chosen(e, f, choice, seen) == O.prefer(terminal(e, p, caps), fallback(e, f, tail, seen)) : Model.Answer()}) ->
    {value(e, f, R.Cl{tail, seen, R.Th{p, caps} <> out}) == O.prefer(read(e, out), chosen(e, f, choice, seen)) : Model.Answer()}:
  +later = fallback(e, f, tail, seen)
  %Equal.sym(Model.Answer(), chosen(e, f, choice, seen), O.prefer(terminal(e, p, caps), later), eq) : {value(e, f, R.Cl{tail, seen, R.Th{p, caps} <> out}) == O.prefer(read(e, out), _) : Model.Answer()}
  %Equal.sym(Model.Answer(), read(e, R.Th{p, caps} <> out), O.prefer(read(e, out), terminal(e, p, caps)), snoc(e, out, p, caps)) :
    {O.prefer(_, later) == O.prefer(read(e, out), O.prefer(terminal(e, p, caps), later)) : Model.Answer()}
  Equal.sym(Model.Answer(), O.prefer(read(e, out), O.prefer(terminal(e, p, caps), later)),
    O.prefer(O.prefer(read(e, out), terminal(e, p, caps)), later), O.prefer.assoc(read(e, out), terminal(e, p, caps), later))

def after.consume(+e: Env, +f: Nat, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>, +seen: R.Trie<Unit>,
    +neg: Bool, +items: List<&2, R.Item>, c: Maybe<&2, Char>, pos: U32, prev: Maybe<&2, Char>) ->
    {chosen(e, f, Model.choose(Some{R.ISet{neg, items}}, p, caps, tail, pos, prev, c), seen) ==
      O.prefer(O.terminal(Env, next, e, Some{R.ISet{neg, items}}, p, caps, c), fallback(e, f, tail, seen)) : Model.Answer()}:
  match c:
    case None{}:
      {==}
    case Some{Chr{+x}}:
      after.hit(e, f, Bool.xor(neg, R.items.has(items, x)), p, caps, tail, seen)

def emit.witness(+e: Env, +f: Nat, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    +choice: Model.Choice, +r: Model.Answer(), eq: {terminal(e, p, caps) == r : Model.Answer()},
    hit: {chosen(e, f, choice, seen) == O.prefer(r, fallback(e, f, tail, seen)) : Model.Answer()}) ->
    {value(e, f, R.Cl{tail, seen, R.Th{p, caps} <> out}) == O.prefer(read(e, out), chosen(e, f, choice, seen)) : Model.Answer()}:
  +b = fallback(e, f, tail, seen)
  +a = terminal(e, p, caps)
  after.emit(e, f, p, caps, tail, seen, out, choice,
    Equal.trans(Model.Answer(), chosen(e, f, choice, seen), O.prefer(r, b), O.prefer(a, b), hit,
      Equal.cong(Model.Answer(), Model.Answer(), x => O.prefer(x, b), r, a, Equal.sym(Model.Answer(), a, r, eq))))

def inst(op: Maybe<&2, R.Inst>, +s: String, +budget: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>,
    +f: Nat, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    eq: {R.trie.at(R.Inst, prog, p) == op : Maybe<&2, R.Inst>}) ->
    {value(At{s, budget, prog, pos, prev}, f, R.close.inst(op, p, caps, tail, seen, out, pos, prev, String.get(s, 0n))) ==
      O.prefer(read(At{s, budget, prog, pos, prev}, out),
        chosen(At{s, budget, prog, pos, prev}, f, Model.choose(op, p, caps, tail, pos, prev, String.get(s, 0n)), seen)) : Model.Answer()}:
  match op:
    case None{}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.IAssert{k}}:
      after.assert(At{s, budget, prog, pos, prev}, f, R.assert.ok(k, prev, String.get(s, 0n)), p, caps, tail, seen, out)
    case Some{R.ISet{+neg, +items}}:
      +e : Env = At{s, budget, prog, pos, prev}
      +o : Maybe<&2, R.Inst> = Some{R.ISet{neg, items}}
      +c = String.get(s, 0n)
      emit.witness(e, f, p, caps, tail, seen, out, Model.choose(o, p, caps, tail, pos, prev, c), O.terminal(Env, next, e, o, p, caps, c),
        Equal.cong(Maybe<&2, R.Inst>, Model.Answer(), i => O.terminal(Env, next, e, i, p, caps, c), R.trie.at(R.Inst, prog, p), o, eq),
        after.consume(e, f, p, caps, tail, seen, neg, items, c, pos, prev))
    case Some{R.IMatch{}}:
      +e : Env = At{s, budget, prog, pos, prev}
      emit.witness(e, f, p, caps, tail, seen, out, Model.Accept{caps}, Some{caps},
        Equal.cong(Maybe<&2, R.Inst>, Model.Answer(), i => O.terminal(Env, next, e, i, p, caps, String.get(s, 0n)),
          R.trie.at(R.Inst, prog, p), Some{R.IMatch{}}, eq), {==})

def visited(hit: Bool, +s: String, +budget: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>,
    +f: Nat, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>) ->
    {value(At{s, budget, prog, pos, prev}, f, R.close.seen(hit, prog, p, caps, tail, seen, out, pos, prev, String.get(s, 0n))) ==
      O.prefer(read(At{s, budget, prog, pos, prev}, out),
        chosen(At{s, budget, prog, pos, prev}, f, Model.visit(hit, prog, p, caps, tail, pos, prev, String.get(s, 0n)), Model.mark(hit, seen, p))) : Model.Answer()}:
  match hit:
    case True{}:
      {==}
    case False{}:
      inst(R.trie.at(R.Inst, prog, p), s, budget, prog, pos, prev, f, p, caps, tail, R.trie.set(Unit, seen, p, Unit{}), out, {==})

def unpack(s: String, +budget: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>,
    +f: Nat, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>, +seen: R.Trie<Unit>) ->
    {chosen(At{s, budget, prog, pos, prev}, f, Model.visit(Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, p)), prog, p, caps, tail, pos, prev, String.get(s, 0n)),
      Model.mark(Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, p)), seen, p)) ==
      Model.run(s, 1n+f, budget, prog, pos, prev, R.Th{p, caps} <> tail, seen) : Model.Answer()}:
  match s:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

def stopped(s: String, f: Nat, budget: Nat, prog: R.Trie<R.Inst>, pos: U32, prev: Maybe<&2, Char>, seen: R.Trie<Unit>) ->
    {Model.run(s, f, budget, prog, pos, prev, Nil{}, seen) == None{} : Model.Answer()}:
  match s f:
    case SNil{} 0n:
      {==}
    case SNil{} 1n+_:
      {==}
    case SCon{_, _} 0n:
      {==}
    case SCon{_, _} 1n+_:
      {==}

def spent(s: String, budget: Nat, prog: R.Trie<R.Inst>, pos: U32, prev: Maybe<&2, Char>, stack: List<&2, R.Th>, seen: R.Trie<Unit>) ->
    {Model.run(s, 0n, budget, prog, pos, prev, stack, seen) == None{} : Model.Answer()}:
  match s:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

def equivalence(f: Nat, +s: String, +budget: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +st: R.Cl) ->
    {result(At{s, budget, prog, pos, prev}, f, st) == value(At{s, budget, prog, pos, prev}, f, st) : Model.Answer()}:
  match f st:
    case 0n R.Cl{+work, +seen, +out}:
      +e : Env = At{s, budget, prog, pos, prev}
      %Equal.sym(Model.Answer(), Model.run(s, 0n, budget, prog, pos, prev, work, seen), None{}, spent(s, budget, prog, pos, prev, work, seen)) :
        {read(e, out) == O.prefer(read(e, out), _) : Model.Answer()}
      Equal.sym(Model.Answer(), O.prefer(read(e, out), None{}), read(e, out), right.none(read(e, out)))
    case 1n+ +g R.Cl{Nil{}, +seen, +out}:
      +e : Env = At{s, budget, prog, pos, prev}
      %Equal.sym(Model.Answer(), Model.run(s, 1n+g, budget, prog, pos, prev, Nil{}, seen), None{}, stopped(s, 1n+g, budget, prog, pos, prev, seen)) :
        {read(e, out) == O.prefer(read(e, out), _) : Model.Answer()}
      Equal.sym(Model.Answer(), O.prefer(read(e, out), None{}), read(e, out), right.none(read(e, out)))
    case 1n+ +g R.Cl{Con{R.Th{+p, +caps}, +tail}, +seen, +out}:
      +e : Env = At{s, budget, prog, pos, prev}
      +updated = R.close.step(R.Th{p, caps}, tail, seen, out, prog, pos, prev, String.get(s, 0n))
      %unpack(s, budget, prog, pos, prev, g, p, caps, tail, seen) : {result(e, g, updated) == O.prefer(read(e, out), _) : Model.Answer()}
      Equal.trans(Model.Answer(), result(e, g, updated), value(e, g, updated),
        O.prefer(read(e, out), chosen(e, g, Model.visit(Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, p)), prog, p, caps, tail, pos, prev, String.get(s, 0n)),
          Model.mark(Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, p)), seen, p))),
        equivalence(g, s, budget, prog, pos, prev, updated),
        visited(Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, p)), s, budget, prog, pos, prev, g, p, caps, tail, seen, out))

def agrees(+s: String, +fuel: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +seeds: List<&2, R.Th>) ->
    {result(At{s, fuel, prog, pos, prev}, fuel, R.Cl{seeds, R.TTip{}, Nil{}}) ==
      Model.run(s, fuel, fuel, prog, pos, prev, seeds, R.TTip{}) : Model.Answer()}:
  equivalence(fuel, s, fuel, prog, pos, prev, R.Cl{seeds, R.TTip{}, Nil{}})
