import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./emit-window-proof.bend as W
import ./emit-width-proof.bend as Width
import bend-mathlib@0.8.0.0/nat.bend as N

def pc(pt: F.Point) -> U32:
  F.Point{_, p, _} = pt
  p

def opcode(m: F.Move) -> R.Inst:
  match m:
    case F.Branch{op, _, _}:
      op
    case F.Save{k}:
      R.ISave{k}
    case F.Assert{k}:
      R.IAssert{k}
    case F.Char{_, neg, items}:
      R.ISet{neg, items}

def lookup(m: F.Move, +prog: R.Trie<R.Inst>, pt: F.Point, step: F.Step(m, prog, pt)) ->
    {R.trie.at(R.Inst, prog, pc(pt)) == Some{opcode(m)} : Maybe<&2, R.Inst>}:
  match m pt:
    case F.Branch{_, _, _} F.Point{_, _, _}:
      (inst, _) = step
      inst
    case F.Save{_} F.Point{_, _, _}:
      step
    case F.Assert{_} F.Point{P.At{_, _, _}, _, _}:
      (inst, _) = step
      inst
    case F.Char{_, _, _} F.Point{P.At{_, _, _}, _, _}:
      (inst, _) = step
      inst

def get(op: Maybe<&2, R.Inst>) -> R.Inst:
  match op:
    case None{}:
      R.IMatch{}
    case Some{i}:
      i

# A move from the head of an emitted fragment must use that exact opcode.
def emitted(+m: F.Move, +pt: F.Point, +whole: List<&2, R.Inst>, +op: R.Inst, +tail: List<&2, R.Inst>, +limit: Nat,
    high: N.le(limit, U32.to_nat(4294967295)), program: N.le(Width.length(whole), limit),
    inside: N.lt(U32.to_nat(pc(pt)), limit), at: W.Suffix(whole, pc(pt), op <> tail),
    step: F.Step(m, R.trie.from(R.Inst, whole, 0, R.TTip{}), pt)) -> {opcode(m) == op : R.Inst}:
  +prog = R.trie.from(R.Inst, whole, 0, R.TTip{})
  +got = R.trie.at(R.Inst, prog, pc(pt))
  +a = opcode(m)
  Equal.cong(Maybe<&2, R.Inst>, R.Inst, get, Some{a}, Some{op},
    Equal.trans(Maybe<&2, R.Inst>, Some{a}, got, Some{op},
      Equal.sym(Maybe<&2, R.Inst>, got, Some{a}, lookup(m, prog, pt, step)), W.fetch(whole, pc(pt), op, tail, limit, high, program, inside, at)))
