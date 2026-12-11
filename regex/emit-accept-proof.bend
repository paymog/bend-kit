import Base
import ./regex.bend as R
import ./emit-width-proof.bend as W
import ./trie-from-proof.bend as Trie
import ./dfa-plain-trace-proof.bend as Plain
import bend-mathlib@0.8.0.0/nat.bend as N

def is.match(op: R.Inst) -> Bool:
  match op:
    case R.IMatch{}:
      True{}
    case _:
      False{}

def LastIf(hit: Bool, tail: List<&2, R.Inst>) -> Data:
  match hit:
    case False{}:
      Unit
    case True{}:
      {tail == Nil{} : List<&2, R.Inst>}

def OnlyLast(xs: List<&2, R.Inst>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+i, +tail}:
      +Sigma<LastIf(is.match(i), tail), _ => OnlyLast(tail)>

def prepend(+i: R.Inst, +tail: List<&2, R.Inst>, h: {is.match(i) == False{} : Bool}, good: OnlyLast(tail)) -> OnlyLast(i <> tail):
  ((%Equal.sym(Bool, is.match(i), False{}, h) : LastIf(_, tail); Unit{}), good)

# No node emits an accepting instruction of its own. The closing Save is
# followed by the only Match, even for empty nodes and empty repeat bodies.
def emit(n: R.Node, +pc: U32, +tail: List<&2, R.Inst>, good: OnlyLast(tail)) -> OnlyLast(R.emit(n, pc, tail)):
  match n:
    case R.NEmpty{}:
      good
    case R.NSet{neg, items}:
      prepend(R.ISet{neg, items}, tail, {==}, good)
    case R.NAssert{k}:
      prepend(R.IAssert{k}, tail, {==}, good)
    case R.NCat{+a, +b}:
      +p = (pc + R.size(a) : U32)
      emit(a, pc, R.emit(b, p, tail), emit(b, p, tail, good))
    case R.NAlt{+a, +b}:
      +l = (pc + 1 : U32)
      +r = (l + R.size(a) + 1 : U32)
      +i = {R.IJmp{(r + R.size(b) : U32)} : R.Inst}
      +right = R.emit(b, r, tail)
      prepend(R.ISplit{l, r}, R.emit(a, l, i <> right), {==}, emit(a, l, i <> right, prepend(i, right, {==}, emit(b, r, tail, good))))
    case R.NPlus{+g, +a}:
      +end = (pc + 1 + R.size(a) : U32)
      +i = {R.ISplit{Bool.pick(U32, g, pc, end), Bool.pick(U32, g, end, pc)} : R.Inst}
      emit(a, pc, i <> tail, prepend(i, tail, {==}, good))
    case R.NQuest{+g, +a}:
      +l = (pc + 1 : U32)
      +end = (l + R.size(a) : U32)
      prepend(R.ISplit{Bool.pick(U32, g, l, end), Bool.pick(U32, g, end, l)}, R.emit(a, l, tail), {==}, emit(a, l, tail, good))
    case R.NGroup{+k, +a}:
      +i = {R.ISave{(2 * k + 1 : U32)} : R.Inst}
      prepend(R.ISave{(2 * k : U32)}, R.emit(a, (pc + 1 : U32), i <> tail), {==},
        emit(a, (pc + 1 : U32), i <> tail, prepend(i, tail, {==}, good)))

def is.some(op: Maybe<&2, R.Inst>) -> Data:
  match op:
    case None{}:
      Empty
    case Some{_}:
      Unit

def get(op: Maybe<&2, R.Inst>) -> R.Inst:
  match op:
    case None{}:
      R.IMatch{}
    case Some{i}:
      i

def last(xs: List<&2, R.Inst>, p: Nat, good: OnlyLast(xs), at: {List.get(&2, R.Inst, xs, p) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}) ->
    {W.length(xs) == 1n+p : Nat}:
  match xs p:
    case Nil{} _:
      Empty.absurd({0n == 1n+p : Nat}, (%Equal.sym(Maybe<&2, R.Inst>, None{}, Some{R.IMatch{}}, at) : is.some(_); Unit{}))
    case Con{+i, +tail} 0n:
      (finish, _) = good
      +same = Equal.cong(Maybe<&2, R.Inst>, R.Inst, get, Some{i}, Some{R.IMatch{}}, at)
      +eq : {tail == Nil{} : List<&2, R.Inst>} = (%same : LastIf(is.match(_), tail); finish)
      %Equal.sym(List<&2, R.Inst>, tail, Nil{}, eq) : {1n+W.length(_) == 1n : Nat}
      {==}
    case Con{_, +tail} 1n+k:
      (_, lower) = good
      Equal.cong(Nat, Nat, n => 1n+n, W.length(tail), 1n+k, last(tail, k, lower, at))

def compiled(+n: R.Node, +pc: U32, +limit: Nat, high: N.le(limit, U32.to_nat(4294967295)), fit: N.le(W.length(Plain.insts(n)), limit),
    inside: N.lt(U32.to_nat(pc), limit), at: {R.trie.at(R.Inst, R.trie.from(R.Inst, Plain.insts(n), 0, R.TTip{}), pc) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}) ->
    {W.length(Plain.insts(n)) == 1n+U32.to_nat(pc) : Nat}:
  +tail : List<&2, R.Inst> = [R.ISave{1}, R.IMatch{}]
  +xs = Plain.insts(n)
  +end : OnlyLast([R.IMatch{}]) = ({==}, Unit{})
  +valid = prepend(R.ISave{0}, R.emit(n, 1, tail), {==}, emit(n, 1, tail, prepend(R.ISave{1}, [R.IMatch{}], {==}, end)))
  last(xs, U32.to_nat(pc), valid, (
    %Trie.from(R.Inst, xs, pc, limit, high, fit, inside) : {_ == Some{R.IMatch{}} : Maybe<&2, R.Inst>}
    at))
