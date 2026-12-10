import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-path-decode-proof.bend as Decode
import ./pike-ast-leaf-proof.bend as Leaf
import ./emit-window-proof.bend as W
import ./emit-width-proof.bend as Width
import ./dfa-plain-trace-proof.bend as Plain
import bend-mathlib@0.8.0.0/nat.bend as N

def body(+n: R.Node) -> List<&2, R.Inst>:
  R.emit(n, 1, [R.ISave{1}, R.IMatch{}])

def prog(+n: R.Node) -> R.Trie<R.Inst>:
  R.trie.from(R.Inst, Plain.insts(n), 0, R.TTip{})

def opened(+start: P.At, +init: List<&2, Maybe<&2, U32>>) -> F.Point:
  F.next(F.Save{0}, F.Point{start, 0, init})

def HasEntry(+program: R.Trie<R.Inst>, +start: P.At, +init: List<&2, Maybe<&2, U32>>, +end: F.Point) -> Data:
  +Sigma<List<&2, F.Move>, rest => F.Trace(rest, program, opened(start, init), end)>

def first(+ms: List<&2, F.Move>, +program: R.Trie<R.Inst>, +start: P.At, +init: List<&2, Maybe<&2, U32>>, +end: F.Point,
    step: Leaf.First(ms, R.ISave{0}, program, F.Point{start, 0, init}, end)) -> HasEntry(program, start, init, end):
  (+m, (eq, (_, (+rest, (_, cont))))) = step
  (rest, (%eq : F.Trace(rest, program, F.next(_, F.Point{start, 0, init}), end); cont))

def enter(+n: R.Node, +start: P.At, +init: List<&2, Maybe<&2, U32>>, +end: F.Point, +ms: List<&2, F.Move>, +limit: Nat,
    high: N.le(limit, U32.to_nat(4294967295)), fit: N.le(Width.length(Plain.insts(n)), limit), inside: N.lt(0n, limit),
    done: {R.trie.at(R.Inst, prog(n), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    trace: F.Trace(ms, prog(n), F.Point{start, 0, init}, end)) -> HasEntry(prog(n), start, init, end):
  +code = prog(n)
  first(ms, code, start, init, end, Leaf.first(ms, R.ISave{0}, code, F.Point{start, 0, init}, end, {==},
    W.fetch(Plain.insts(n), 0, R.ISave{0}, body(n), limit, high, fit, inside, {==}), done, trace))
