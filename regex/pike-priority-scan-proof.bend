import Base
import ./regex.bend as R
import ./backtrack-model.bend as Model

# Earlier successful continuations beat later ones, irrespective of match length.
def prefer(first: Model.Answer(), later: Model.Answer()) -> Model.Answer():
  match first:
    case None{}:
      later
    case Some{x}:
      Some{x}

def first(~E: Data, ~answer: @+env:E -> R.Th -> Model.Answer(), +env: E, xs: List<&2, R.Th>, fallback: Model.Answer()) -> Model.Answer():
  match xs:
    case Nil{}:
      fallback
    case Con{h, t}:
      prefer(answer(env, h), first(E, answer, env, t, fallback))

def ordered(~E: Data, ~answer: @+env:E -> R.Th -> Model.Answer(), +env: E, st: R.Sc) -> Model.Answer():
  R.Sc{xs, fallback, _} = st
  first(E, answer, env, List.reverse(&2, R.Th, xs), fallback)

def terminal(~E: Data, ~answer: @+env:E -> R.Th -> Model.Answer(), +env: E, op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, c: Maybe<&2, Char>) -> Model.Answer():
  match op:
    case Some{R.IMatch{}}:
      Some{caps}
    case Some{R.ISet{neg, items}}:
      match c:
        case None{}:
          None{}
        case Some{Chr{+x}}:
          Bool.pick(Model.Answer(), Bool.xor(neg, R.items.has(items, x)), answer(env, R.Th{(pc + 1 : U32), caps}), None{})
    case _:
      None{}

def interpret(~E: Data, ~answer: @+env:E -> R.Th -> Model.Answer(), +env: E, xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>,
    fallback: Model.Answer()) -> Model.Answer():
  match xs:
    case Nil{}:
      fallback
    case Con{R.Th{+pc, +caps}, tail}:
      prefer(terminal(E, answer, env, R.trie.at(R.Inst, prog, pc), pc, caps, c), interpret(E, answer, env, tail, prog, c, fallback))

def pending(~E: Data, ~answer: @+env:E -> R.Th -> Model.Answer(), +env: E, xs: List<&2, R.Th>, fallback: Model.Answer()) -> Model.Answer():
  match xs:
    case Nil{}:
      fallback
    case Con{h, t}:
      pending(E, answer, env, t, prefer(answer(env, h), fallback))

def reverse.pending(~E: Data, ~answer: @+env:E -> R.Th -> Model.Answer(), +env: E, xs: List<&2, R.Th>, +acc: List<&2, R.Th>, +fallback: Model.Answer()) ->
    {first(E, answer, env, List.reverse.go(&2, R.Th, xs, acc), fallback) ==
      pending(E, answer, env, xs, first(E, answer, env, acc, fallback)) : Model.Answer()}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      reverse.pending(E, answer, env, t, h <> acc, fallback)

def value(~E: Data, ~answer: @+env:E -> R.Th -> Model.Answer(), +env: E, st: R.Sc, +xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>) -> Model.Answer():
  match st:
    case R.Sc{items, best, True{}}:
      pending(E, answer, env, items, best)
    case R.Sc{items, best, False{}}:
      pending(E, answer, env, items, interpret(E, answer, env, xs, prog, c, best))

def set.step(~E: Data, ~answer: @+env:E -> R.Th -> Model.Answer(), +env: E, hit: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +items: List<&2, R.Th>,
    +best: Model.Answer(), +xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>) ->
    {value(E, answer, env, R.scan.set(hit, pc, caps, items, best), xs, prog, c) ==
      pending(E, answer, env, items, prefer(Bool.pick(Model.Answer(), hit, answer(env, R.Th{(pc + 1 : U32), caps}), None{}),
        interpret(E, answer, env, xs, prog, c, best))) : Model.Answer()}:
  match hit:
    case False{}:
      {==}
    case True{}:
      {==}

def instruction(~E: Data, ~answer: @+env:E -> R.Th -> Model.Answer(), +env: E, op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +items: List<&2, R.Th>,
    +best: Model.Answer(), +xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, c: Maybe<&2, Char>) ->
    {value(E, answer, env, R.scan.inst(op, c, False{}, pc, caps, items, best), xs, prog, c) ==
      pending(E, answer, env, items, prefer(terminal(E, answer, env, op, pc, caps, c), interpret(E, answer, env, xs, prog, c, best))) : Model.Answer()}:
  match op:
    case Some{R.IMatch{}}:
      {==}
    case Some{R.ISet{neg, set}}:
      match c:
        case None{}:
          {==}
        case Some{Chr{+x}}:
          set.step(E, answer, env, Bool.xor(neg, R.items.has(set, x)), pc, caps, items, best, xs, prog, Some{Chr{x}})
    case None{}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.IAssert{_}}:
      {==}

def step(~E: Data, ~answer: @+env:E -> R.Th -> Model.Answer(), +env: E, +h: R.Th, +xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, st: R.Sc) ->
    {value(E, answer, env, R.scan.step(st, h, prog, c, False{}), xs, prog, c) ==
      value(E, answer, env, st, h <> xs, prog, c) : Model.Answer()}:
  match h st:
    case R.Th{_, _} R.Sc{_, _, True{}}:
      {==}
    case R.Th{+pc, +caps} R.Sc{+items, +best, False{}}:
      instruction(E, answer, env, R.trie.at(R.Inst, prog, pc), pc, caps, items, best, xs, prog, c)

def scan(~E: Data, ~answer: @+env:E -> R.Th -> Model.Answer(), +env: E, xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +st: R.Sc) ->
    {ordered(E, answer, env, R.scan(xs, prog, c, False{}, st)) == value(E, answer, env, st, xs, prog, c) : Model.Answer()}:
  match xs:
    case Nil{}:
      match st:
        case R.Sc{items, best, True{}}:
          reverse.pending(E, answer, env, items, Nil{}, best)
        case R.Sc{items, best, False{}}:
          reverse.pending(E, answer, env, items, Nil{}, best)
    case Con{+h, +t}:
      +next = R.scan.step(st, h, prog, c, False{})
      Equal.trans(Model.Answer(), ordered(E, answer, env, R.scan(t, prog, c, False{}, next)),
        value(E, answer, env, next, t, prog, c), value(E, answer, env, st, h <> t, prog, c),
        scan(E, answer, env, t, prog, c, next), step(E, answer, env, h, t, prog, c, st))

def prefer.assoc(a: Model.Answer(), +b: Model.Answer(), +c: Model.Answer()) ->
    {prefer(a, prefer(b, c)) == prefer(prefer(a, b), c) : Model.Answer()}:
  match a:
    case None{}:
      {==}
    case Some{_}:
      {==}

def interpret.append(~E: Data, ~answer: @+env:E -> R.Th -> Model.Answer(), +env: E, xs: List<&2, R.Th>, +ys: List<&2, R.Th>, +prog: R.Trie<R.Inst>,
    +c: Maybe<&2, Char>, +fallback: Model.Answer()) ->
    {interpret(E, answer, env, List.append(&2, R.Th, xs, ys), prog, c, fallback) ==
      prefer(interpret(E, answer, env, xs, prog, c, None{}), interpret(E, answer, env, ys, prog, c, fallback)) : Model.Answer()}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+pc, +caps}, +tail}:
      +a = terminal(E, answer, env, R.trie.at(R.Inst, prog, pc), pc, caps, c)
      +b = interpret(E, answer, env, tail, prog, c, None{})
      +z = interpret(E, answer, env, ys, prog, c, fallback)
      %Equal.sym(Model.Answer(), interpret(E, answer, env, List.append(&2, R.Th, tail, ys), prog, c, fallback), prefer(b, z),
        interpret.append(E, answer, env, tail, ys, prog, c, fallback)) : {prefer(a, _) == prefer(prefer(a, b), z) : Model.Answer()}
      prefer.assoc(a, b, z)
