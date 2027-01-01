import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-path-decode-proof.bend as Decode
import ./pike-ast-leaf-proof.bend as Leaf
import ./pike-ast-control-proof.bend as Control
import ./pike-ast-fragment-proof.bend as Fragment
import ./emit-window-proof.bend as Win
import ./emit-width-proof.bend as W
import ./trie-from-proof.bend as Trie
import ./pike-move-invert-proof.bend as Invert
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def next(+pc: U32) -> U32:
  (pc + 1 : U32)

def out(+a: R.Node, +pc: U32) -> U32:
  Fragment.exit(a, next(pc))

def Cuts(+a: R.Node, +g: Bool, +pc: U32, +limit: Nat) -> Data:
  +Sigma<N.lt(U32.to_nat(pc), limit), _ => +Sigma<Fragment.Room(a, next(pc), limit), _ =>
    {Fragment.exit(R.NQuest{g, a}, pc) == out(a, pc) : U32}>>

def cuts(+a: R.Node, +g: Bool, +pc: U32, +limit: Nat, +high: N.le(limit, U32.to_nat(4294967295)),
    +room: Fragment.Room(R.NQuest{g, a}, pc, limit)) -> Cuts(a, g, pc, limit):
  +p = U32.to_nat(pc)
  +w = W.width(a)
  +n : R.Node = R.NQuest{g, a}
  +small = Fragment.reached(n, pc, limit, room)
  +inc = Trie.next(pc, limit, small, high)
  +eq : {U32.to_nat(next(pc)) == 1n+p : Nat} = inc
  +shift : {Nat.add(p, 1n+w) == Nat.add(1n+p, w) : Nat} = N.add_succ(p, w)
  +now : Fragment.Room(a, next(pc), limit) = (
    %Equal.sym(Nat, U32.to_nat(next(pc)), 1n+p, eq) : N.lt(Nat.add(_, w), limit)
    %shift : N.lt(_, limit)
    room)
  +left = Fragment.exit(n, pc)
  +right = out(a, pc)
  +word = Trie.room(limit, high)
  r_nat : {U32.to_nat(right) == Nat.add(1n+p, w) : Nat} = (
    %eq : {U32.to_nat(right) == Nat.add(_, w) : Nat}
    Fragment.exit.nat(a, next(pc), limit, word, now))
  (small, (now, L.u32_to_nat_inj(left, right, Equal.trans(Nat, U32.to_nat(left), Nat.add(1n+p, w), U32.to_nat(right),
    Equal.trans(Nat, U32.to_nat(left), Nat.add(p, 1n+w), Nat.add(1n+p, w), Fragment.exit.nat(n, pc, limit, word, room), shift),
    Equal.sym(Nat, U32.to_nat(right), Nat.add(1n+p, w), r_nat)))))

def skip(+a: R.Node, +g: Bool, +ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +q: U32, +end: F.Point,
    move: Control.Go(ms, prog, src, q, end)) -> Leaf.Body(ms, R.NQuest{g, a}, prog, src, q, end):
  (+dst, (pos, (quiet, (+rest, (less, trace))))) = move
  +n : R.Node = R.NQuest{g, a}
  (dst, (pos, (SNil{}, (Control.reframe(n, src, dst, dst, dst, SNil{}, quiet, {==}, (({==}, {==}), (1n, (False{}, {==})))),
    (rest, (N.le_of_lt(Leaf.count(rest), Leaf.count(ms), less), trace))))))

def on(+a: R.Node, +g: Bool, +ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +mid: F.Point, +end: F.Point, +q: U32,
    +rest: List<&2, F.Move>, quiet: {Control.cursor(mid) == Control.cursor(src) : P.At}, short: N.le(Leaf.count(rest), Leaf.count(ms)),
    body: Leaf.Body(rest, a, prog, mid, q, end)) -> Leaf.Body(ms, R.NQuest{g, a}, prog, src, q, end):
  (+dst, (pos, (+s, ((text, (+f, holds)), (+rem, (small, trace)))))) = body
  +n : R.Node = R.NQuest{g, a}
  (dst, (pos, (s, (Control.reframe(n, src, dst, mid, dst, s, quiet, {==}, (text, (1n+f, (True{}, holds)))),
    (rem, (N.le_trans(Leaf.count(rem), Leaf.count(rest), Leaf.count(ms), small, short), trace))))))

def take(+a: R.Node, +g: Bool, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, +fuel: Nat, count: N.le(Leaf.count(ms), fuel),
    live: Fragment.Room(a, next(Decode.pc(src)), limit), suffix: Win.Suffix(whole, next(Decode.pc(src)), R.emit(a, next(Decode.pc(src)), tail)),
    read: Fragment.Read(a, whole, tail, limit, end, fuel), done: Control.Go(ms, Fragment.prog(whole), src, next(Decode.pc(src)), end)) ->
    Leaf.Body(ms, R.NQuest{g, a}, Fragment.prog(whole), src, out(a, Decode.pc(src)), end):
  (+dst, (pos, (quiet, (+rest, (less, trace))))) = done
  +short = N.le_of_lt(Leaf.count(rest), Leaf.count(ms), less)
  on(a, g, ms, Fragment.prog(whole), src, dst, end, out(a, Decode.pc(src)), rest, quiet, short,
    Fragment.cat.after(a, next(Decode.pc(src)), whole, tail, limit, end, fuel, ms, count, live, suffix, read, dst, rest, pos, short, trace))

def choose(g: Bool, side: F.Branch, +a: R.Node, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, +fuel: Nat, count: N.le(Leaf.count(ms), fuel),
    live: Fragment.Room(a, next(Decode.pc(src)), limit), suffix: Win.Suffix(whole, next(Decode.pc(src)), R.emit(a, next(Decode.pc(src)), tail)),
    read: Fragment.Read(a, whole, tail, limit, end, fuel),
    done: Control.Go(ms, Fragment.prog(whole), src, Invert.target(side,
      Bool.pick(U32, g, next(Decode.pc(src)), out(a, Decode.pc(src))),
      Bool.pick(U32, g, out(a, Decode.pc(src)), next(Decode.pc(src)))), end)) ->
    Leaf.Body(ms, R.NQuest{g, a}, Fragment.prog(whole), src, out(a, Decode.pc(src)), end):
  match g side:
    case True{} F.Primary{}:
      take(a, True{}, ms, whole, src, end, tail, limit, fuel, count, live, suffix, read, done)
    case True{} F.Secondary{}:
      skip(a, True{}, ms, Fragment.prog(whole), src, out(a, Decode.pc(src)), end, done)
    case False{} F.Primary{}:
      skip(a, False{}, ms, Fragment.prog(whole), src, out(a, Decode.pc(src)), end, done)
    case False{} F.Secondary{}:
      take(a, False{}, ms, whole, src, end, tail, limit, fuel, count, live, suffix, read, done)

def dispatch(+a: R.Node, +g: Bool, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, +fuel: Nat, count: N.le(Leaf.count(ms), fuel),
    live: Fragment.Room(a, next(Decode.pc(src)), limit), suffix: Win.Suffix(whole, next(Decode.pc(src)), R.emit(a, next(Decode.pc(src)), tail)),
    read: Fragment.Read(a, whole, tail, limit, end, fuel),
    split: +Sigma<F.Branch, side => Control.Go(ms, Fragment.prog(whole), src, Invert.target(side,
      Bool.pick(U32, g, next(Decode.pc(src)), out(a, Decode.pc(src))),
      Bool.pick(U32, g, out(a, Decode.pc(src)), next(Decode.pc(src)))), end)>) ->
    Leaf.Body(ms, R.NQuest{g, a}, Fragment.prog(whole), src, out(a, Decode.pc(src)), end):
  (side, done) = split
  choose(g, side, a, ms, whole, src, end, tail, limit, fuel, count, live, suffix, read, done)

def body(+a: R.Node, +g: Bool, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, +high: N.le(limit, U32.to_nat(4294967295)), size: N.le(W.length(whole), limit),
    +fuel: Nat, count: N.le(Leaf.count(ms), fuel), ready: Cuts(a, g, Decode.pc(src), limit),
    +at: Win.Suffix(whole, Decode.pc(src), R.emit(R.NQuest{g, a}, Decode.pc(src), tail)),
    accept: {R.trie.at(R.Inst, Fragment.prog(whole), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    path: F.Trace(ms, Fragment.prog(whole), src, end), read: Fragment.Read(a, whole, tail, limit, end, fuel)) ->
    Leaf.Body(ms, R.NQuest{g, a}, Fragment.prog(whole), src, Fragment.exit(R.NQuest{g, a}, Decode.pc(src)), end):
  (+small, (live, eq)) = ready
  +p = Decode.pc(src)
  +q = out(a, p)
  +l = next(p)
  +x = Bool.pick(U32, g, l, q)
  +y = Bool.pick(U32, g, q, l)
  +r = R.emit(a, l, tail)
  +i : R.Inst = R.ISplit{x, y}
  +prog = Fragment.prog(whole)
  +first = Win.fetch(whole, p, i, r, limit, high, size, small, at)
  suffix = Win.advance(whole, p, i, r, limit, high, small, at)
  %Equal.sym(U32, Fragment.exit(R.NQuest{g, a}, p), q, eq) : Leaf.Body(ms, R.NQuest{g, a}, prog, src, _, end)
  dispatch(a, g, ms, whole, src, end, tail, limit, fuel, count, live, suffix, read,
    Control.split(ms, x, y, prog, src, end, Leaf.first(ms, i, prog, src, end, {==}, first, accept, path)))
