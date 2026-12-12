import Base
import ./regex.bend as R
import ./pike-path-forward-proof.bend as F
import ./pike-path-text-proof.bend as Text

def Moves() -> Data:
  List<&2, F.Move>

def next(m: F.Move, +pc: U32) -> U32:
  match m:
    case F.Branch{_, _, dst}:
      dst
    case F.Char{_, _, _}:
      (pc + 1 : U32)
    case F.Save{_}:
      (pc + 1 : U32)
    case F.Assert{_}:
      (pc + 1 : U32)

def Edge(m: F.Move, +prog: R.Trie<R.Inst>, +pc: U32) -> Data:
  match m:
    case F.Branch{+op, side, dst}:
      +Sigma<{R.trie.at(R.Inst, prog, pc) == Some{op} : Maybe<&2, R.Inst>}, _ => {F.branch(op, side) == Some{dst} : Maybe<&2, U32>}>
    case F.Char{+c, +neg, +items}:
      +Sigma<{R.trie.at(R.Inst, prog, pc) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>}, _ =>
        {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}>
    case F.Save{_}:
      Empty
    case F.Assert{_}:
      Empty

def Trace(ms: Moves(), +prog: R.Trie<R.Inst>, +pc: U32, +end: U32) -> Data:
  match ms:
    case Nil{}:
      {pc == end : U32}
    case Con{+m, tail}:
      +Sigma<Edge(m, prog, pc), _ => Trace(tail, prog, next(m, pc), end)>

def Match(+prog: R.Trie<R.Inst>, +pc: U32, +end: U32, +s: String) -> Data:
  +Sigma<Moves(), ms => +Sigma<{Text.text(ms) == s : String}, _ => Trace(ms, prog, pc, end)>>

def append(x: Moves(), y: Moves()) -> Moves():
  List.append(&2, F.Move, x, y)

def concat.trace(x: Moves(), +y: Moves(), +prog: R.Trie<R.Inst>, +pc: U32, +mid: U32, +end: U32,
    first: Trace(x, prog, pc, mid), rest: Trace(y, prog, mid, end)) -> Trace(append(x, y), prog, pc, end):
  match x:
    case Nil{}:
      %Equal.sym(U32, pc, mid, first) : Trace(y, prog, _, end)
      rest
    case Con{+m, tail}:
      (one, more) = first
      (one, concat.trace(tail, y, prog, next(m, pc), mid, end, more, rest))

def concat.text(x: Moves(), +y: Moves()) -> {Text.text(append(x, y)) == Text.text(x) ++ Text.text(y) : String}:
  match x:
    case Nil{}:
      {==}
    case Con{F.Char{+c, _, _}, +tail}:
      Equal.cong(String, String, rest => SCon{Chr{c}, rest}, Text.text(append(tail, y)), Text.text(tail) ++ Text.text(y), concat.text(tail, y))
    case Con{F.Branch{_, _, _}, tail}:
      concat.text(tail, y)
    case Con{F.Save{_}, tail}:
      concat.text(tail, y)
    case Con{F.Assert{_}, tail}:
      concat.text(tail, y)

def concat(+prog: R.Trie<R.Inst>, +pc: U32, +mid: U32, +end: U32, +s: String, +t: String,
    first: Match(prog, pc, mid, s), rest: Match(prog, mid, end, t)) -> Match(prog, pc, end, s ++ t):
  (+x, (xs, h)) = first
  (+y, (ys, j)) = rest
  +exact : {Text.text(append(x, y)) == s ++ t : String} = (
    %xs : {Text.text(append(x, y)) == _ ++ t : String}
    %ys : {Text.text(append(x, y)) == Text.text(x) ++ _ : String}
    concat.text(x, y))
  (append(x, y), (exact, concat.trace(x, y, prog, pc, mid, end, h, j)))

def jump(+prog: R.Trie<R.Inst>, +pc: U32, +dst: U32, on: {R.trie.at(R.Inst, prog, pc) == Some{R.IJmp{dst}} : Maybe<&2, R.Inst>}) ->
    Match(prog, pc, dst, SNil{}):
  ([F.Branch{R.IJmp{dst}, F.Primary{}, dst}], ({==}, ((on, {==}), {==})))

def take(+prog: R.Trie<R.Inst>, +pc: U32, +c: U32, +neg: Bool, +items: List<&2, R.Item>,
    on: {R.trie.at(R.Inst, prog, pc) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>},
    yes: {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}) -> Match(prog, pc, (pc + 1 : U32), SCon{Chr{c}, SNil{}}):
  ([F.Char{c, neg, items}], ({==}, ((on, yes), {==})))

def split(+prog: R.Trie<R.Inst>, +pc: U32, +a: U32, +b: U32, +side: F.Branch, +dst: U32,
    on: {R.trie.at(R.Inst, prog, pc) == Some{R.ISplit{a, b}} : Maybe<&2, R.Inst>}, select: {F.branch(R.ISplit{a, b}, side) == Some{dst} : Maybe<&2, U32>}) ->
    Match(prog, pc, dst, SNil{}):
  ([F.Branch{R.ISplit{a, b}, side, dst}], ({==}, ((on, select), {==})))
