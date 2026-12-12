import Base
import ./regex.bend as R
import ./pike-path-forward-proof.bend as F
import ./pike-path-decode-proof.bend as Decode
import ./pike-ast-leaf-proof.bend as Leaf
import ./pike-ast-fragment-proof.bend as A
import ./pike-ast-quest-proof.bend as Quest
import ./pike-ast-group-proof.bend as Group
import ./pike-ast-alt-proof.bend as Alt
import ./pike-ast-plus-proof.bend as Plus
import ./emit-window-proof.bend as Win
import ./emit-width-proof.bend as W
import ./trie-from-proof.bend as Trie
import bend-mathlib@0.8.0.0/nat.bend as N

type Capacity<-limit: Nat> is Data:
  Capacity{high: N.le(limit, U32.to_nat(4294967295))}

def bound(+limit: Nat, cap: Capacity<limit>) -> N.le(limit, U32.to_nat(4294967295)):
  Capacity{high} = cap
  high

def zero.loop(+a: R.Node, +g: Bool, +whole: List<&2, R.Inst>, +end: F.Point, +dst: F.Point, +rest: List<&2, F.Move>,
    smaller: N.lt(Leaf.count(rest), 0n)) -> Leaf.Body(rest, R.NPlus{g, a}, A.prog(whole), dst, A.exit(R.NPlus{g, a}, Decode.pc(dst)), end):
  Empty.absurd(Leaf.Body(rest, R.NPlus{g, a}, A.prog(whole), dst, A.exit(R.NPlus{g, a}, Decode.pc(dst)), end),
    N.lt_irrefl(0n)(N.lt_of_le_of_lt(0n, Leaf.count(rest), 0n, N.zero_le(Leaf.count(rest)), smaller)))

# The child recursion decreases the syntax tree. The only same-node call
# follows a repeat split, and therefore has a strictly smaller move bound.
def read(+fuel: Nat, +n: R.Node, +whole: List<&2, R.Inst>, +end: F.Point, +tail: List<&2, R.Inst>, +limit: Nat,
    +high: Capacity<limit>, +size: N.le(W.length(whole), limit),
    +accept: {R.trie.at(R.Inst, A.prog(whole), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    +src: F.Point, +ms: List<&2, F.Move>, +count: N.le(Leaf.count(ms), fuel), +room: A.Room(n, Decode.pc(src), limit),
    at: Win.Suffix(whole, Decode.pc(src), R.emit(n, Decode.pc(src), tail)), path: F.Trace(ms, A.prog(whole), src, end)) ->
    Leaf.Body(ms, n, A.prog(whole), src, A.exit(n, Decode.pc(src)), end):
  match fuel n:
    case _ R.NEmpty{}:
      A.empty(ms, whole, src, end, path)
    case _ R.NSet{neg, items}:
      A.set(ms, neg, items, whole, src, end, tail, limit, bound(limit, high), size, room, at, accept, path)
    case _ R.NAssert{k}:
      A.assertion(ms, k, whole, src, end, tail, limit, bound(limit, high), size, room, at, accept, path)
    case +f R.NCat{+a, +b}:
      +p = Decode.pc(src)
      +word = Trie.room(limit, bound(limit, high))
      +next = R.emit(b, A.exit(a, p), tail)
      A.cat.with(a, b, ms, whole, src, end, tail, limit, word, f, count, at, A.cat.cuts(a, b, p, limit, word, room), path,
        mid => rest => fit => live => suffix => trace => read(f, a, whole, end, next, limit, high, size, accept, mid, rest, fit, live, suffix, trace),
        mid => rest => fit => live => suffix => trace => read(f, b, whole, end, tail, limit, high, size, accept, mid, rest, fit, live, suffix, trace))
    case +f R.NQuest{+g, +a}:
      +p = Decode.pc(src)
      +cap = bound(limit, high)
      Quest.body(a, g, ms, whole, src, end, tail, limit, cap, size, f, count, Quest.cuts(a, g, p, limit, cap, room), at, accept, path,
        mid => rest => fit => live => suffix => trace => read(f, a, whole, end, tail, limit, high, size, accept, mid, rest, fit, live, suffix, trace))
    case +f R.NGroup{+k, +a}:
      +p = Decode.pc(src)
      +next : List<&2, R.Inst> = R.ISave{(2 * k + 1 : U32)} <> tail
      +cap = bound(limit, high)
      Group.body(a, k, ms, whole, src, end, tail, limit, cap, size, f, count, Group.cuts(a, k, p, limit, cap, room), at, accept, path,
        mid => rest => fit => live => suffix => trace => read(f, a, whole, end, next, limit, high, size, accept, mid, rest, fit, live, suffix, trace))
    case +f R.NAlt{+a, +b}:
      +p = Decode.pc(src)
      +next = Alt.left.tail(a, b, p, tail)
      +cap = bound(limit, high)
      Alt.body(a, b, ms, whole, src, end, tail, limit, cap, size, f, count, Alt.cuts(a, b, p, limit, cap, room), at, accept, path,
        mid => rest => fit => live => suffix => trace => read(f, a, whole, end, next, limit, high, size, accept, mid, rest, fit, live, suffix, trace),
        mid => rest => fit => live => suffix => trace => read(f, b, whole, end, tail, limit, high, size, accept, mid, rest, fit, live, suffix, trace))
    case 0n R.NPlus{+g, +a}:
      +p = Decode.pc(src)
      +next = Plus.tail.with(a, g, p, tail)
      +cap = bound(limit, high)
      Plus.body(a, g, ms, whole, src, end, tail, limit, cap, size, 0n, count, Plus.cuts(a, g, p, limit, cap, room), room, at, accept, path,
        mid => rest => fit => live => suffix => trace => read(0n, a, whole, end, next, limit, high, size, accept, mid, rest, fit, live, suffix, trace),
        mid => rest => less => live => suffix => trace => zero.loop(a, g, whole, end, mid, rest, less))
    case 1n+ +f R.NPlus{+g, +a}:
      +p = Decode.pc(src)
      +next = Plus.tail.with(a, g, p, tail)
      +cap = bound(limit, high)
      Plus.body(a, g, ms, whole, src, end, tail, limit, cap, size, 1n+f, count, Plus.cuts(a, g, p, limit, cap, room), room, at, accept, path,
        mid => rest => fit => live => suffix => trace => read(1n+f, a, whole, end, next, limit, high, size, accept, mid, rest, fit, live, suffix, trace),
        mid => +rest => less => live => suffix => trace => read(f, R.NPlus{g, a}, whole, end, tail, limit, high, size, accept, mid, rest,
          N.le_of_lt_succ(Leaf.count(rest), f, less), live, suffix, trace))
