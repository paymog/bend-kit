import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-path-decode-proof.bend as Decode

def target(side: F.Branch, x: U32, y: U32) -> U32:
  match side:
    case F.Primary{}:
      x
    case F.Secondary{}:
      y

def MoveFor(i: R.Inst, +m: F.Move) -> Data:
  match i:
    case R.ISet{+neg, +items}:
      +Sigma<U32, c => {m == F.Char{c, neg, items} : F.Move}>
    case R.IAssert{k}:
      {m == F.Assert{k} : F.Move}
    case R.ISave{k}:
      {m == F.Save{k} : F.Move}
    case R.IJmp{+q}:
      +Sigma<F.Branch, side => {m == F.Branch{R.IJmp{q}, side, q} : F.Move}>
    case R.ISplit{+x, +y}:
      +Sigma<F.Branch, side => {m == F.Branch{R.ISplit{x, y}, side, target(side, x, y)} : F.Move}>
    case R.IMatch{}:
      Empty

def present(m: Maybe<&2, U32>) -> Data:
  match m:
    case None{}:
      Empty
    case Some{_}:
      Unit

def some(m: Maybe<&2, U32>) -> U32:
  match m:
    case None{}:
      0
    case Some{q}:
      q

def absent(+q: U32, eq: {None{} == Some{q} : Maybe<&2, U32>}) -> Empty:
  %Equal.sym(Maybe<&2, U32>, None{}, Some{q}, eq) : present(_)
  Unit{}

def split(side: F.Branch, +x: U32, +y: U32) ->
    {F.branch(R.ISplit{x, y}, side) == Some{target(side, x, y)} : Maybe<&2, U32>}:
  match side:
    case F.Primary{}:
      {==}
    case F.Secondary{}:
      {==}

def branch(i: R.Inst, +side: F.Branch, +q: U32, eq: {F.branch(i, side) == Some{q} : Maybe<&2, U32>}) -> MoveFor(i, F.Branch{i, side, q}):
  match i:
    case R.ISet{+neg, +items}:
      Empty.absurd(MoveFor(R.ISet{neg, items}, F.Branch{R.ISet{neg, items}, side, q}), absent(q, eq))
    case R.IAssert{+k}:
      Empty.absurd(MoveFor(R.IAssert{k}, F.Branch{R.IAssert{k}, side, q}), absent(q, eq))
    case R.ISave{+k}:
      Empty.absurd(MoveFor(R.ISave{k}, F.Branch{R.ISave{k}, side, q}), absent(q, eq))
    case R.IMatch{}:
      absent(q, eq)
    case R.IJmp{+p}:
      +same = Equal.cong(Maybe<&2, U32>, U32, some, Some{p}, Some{q}, eq)
      (side, Equal.cong(U32, F.Move, x => F.Branch{R.IJmp{p}, side, x}, q, p, Equal.sym(U32, p, q, same)))
    case R.ISplit{+x, +y}:
      +dest = target(side, x, y)
      +b = F.branch(R.ISplit{x, y}, side)
      +same = Equal.cong(Maybe<&2, U32>, U32, some, Some{q}, Some{dest},
        Equal.trans(Maybe<&2, U32>, Some{q}, b, Some{dest}, Equal.sym(Maybe<&2, U32>, b, Some{q}, eq), split(side, x, y)))
      (side, Equal.cong(U32, F.Move, d => F.Branch{R.ISplit{x, y}, side, d}, q, dest, same))

def actual(m: F.Move, +prog: R.Trie<R.Inst>, pt: F.Point, step: F.Step(m, prog, pt)) -> MoveFor(Decode.opcode(m), m):
  match m pt:
    case F.Branch{op, side, q} F.Point{_, _, _}:
      (_, choice) = step
      branch(op, side, q, choice)
    case F.Save{_} F.Point{_, _, _}:
      {==}
    case F.Assert{_} F.Point{P.At{_, _, _}, _, _}:
      {==}
    case F.Char{c, _, _} F.Point{P.At{_, _, _}, _, _}:
      (c, {==})

def invert(+m: F.Move, +prog: R.Trie<R.Inst>, +pt: F.Point, +op: R.Inst, step: F.Step(m, prog, pt), eq: {Decode.opcode(m) == op : R.Inst}) -> MoveFor(op, m):
  %eq : MoveFor(_, m)
  actual(m, prog, pt, step)
