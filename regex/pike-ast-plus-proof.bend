import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-path-decode-proof.bend as Decode
import ./pike-ast-leaf-proof.bend as Leaf
import ./pike-ast-control-proof.bend as Control
import ./pike-ast-compose-proof.bend as Parts
import ./pike-ast-fragment-proof.bend as Fragment
import ./emit-window-proof.bend as Win
import ./emit-width-proof.bend as W
import ./emit-target-proof.bend as Target
import ./trie-from-proof.bend as Trie
import ./pike-move-invert-proof.bend as Invert
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def out(+a: R.Node, +p: U32) -> U32:
  Fragment.exit(a, (p + 1 : U32))

def tail.with(+a: R.Node, +g: Bool, +p: U32, tail: List<&2, R.Inst>) -> List<&2, R.Inst>:
  +q = out(a, p)
  R.ISplit{Bool.pick(U32, g, p, q), Bool.pick(U32, g, q, p)} <> tail

def Cuts(+a: R.Node, +g: Bool, +p: U32, +limit: Nat) -> Data:
  +Sigma<Fragment.Room(a, p, limit), _ => {Fragment.exit(R.NPlus{g, a}, p) == out(a, p) : U32}>

def cuts(+a: R.Node, +g: Bool, +p: U32, +limit: Nat, +high: N.le(limit, U32.to_nat(4294967295)),
    +room: Fragment.Room(R.NPlus{g, a}, p, limit)) -> Cuts(a, g, p, limit):
  +n : R.Node = R.NPlus{g, a}
  +pn = U32.to_nat(p)
  +w = W.width(a)
  +m = Nat.add(pn, w)
  +shape = Target.plus.end(pn, w)
  +end_ok : N.lt(1n+m, limit) = (%shape : N.lt(_, limit); room)
  +mid = N.lt_trans(m, 1n+m, limit, N.lt_succ_self(m), end_ok)
  +small = Fragment.reached(n, p, limit, room)
  +word = Trie.room(limit, high)
  +step = (p + 1 : U32)
  +inc = Trie.next(p, limit, small, high)
  +after: Fragment.Room(a, step, limit) = (
    %Equal.sym(Nat, U32.to_nat(step), 1n+pn, inc) : N.lt(Nat.add(_, w), limit)
    end_ok)
  +aend = Fragment.exit(n, p)
  +bend = out(a, p)
  b_nat : {U32.to_nat(bend) == 1n+m : Nat} = (%inc : {U32.to_nat(bend) == Nat.add(_, w) : Nat}; Fragment.exit.nat(a, step, limit, word, after))
  (mid, L.u32_to_nat_inj(aend, bend, Equal.trans(Nat, U32.to_nat(aend), 1n+m, U32.to_nat(bend),
    Equal.trans(Nat, U32.to_nat(aend), Nat.add(pn, Nat.add(w, 1n)), 1n+m, Fragment.exit.nat(n, p, limit, word, room), shape),
    Equal.sym(Nat, U32.to_nat(bend), 1n+m, b_nat))))

# A repeat continuation reruns the same node, but the trailing split strictly
# decreases the move bound. This also holds when the child consumed no text.
def Recur(+a: R.Node, +g: Bool, +whole: List<&2, R.Inst>, +tail: List<&2, R.Inst>, +limit: Nat, +end: F.Point, +fuel: Nat) -> Type:
  @dst:F.Point -> @ms:List<&2, F.Move> -> N.lt(Leaf.count(ms), fuel) ->
    Fragment.Room(R.NPlus{g, a}, Decode.pc(dst), limit) ->
    Win.Suffix(whole, Decode.pc(dst), R.emit(R.NPlus{g, a}, Decode.pc(dst), tail)) ->
    F.Trace(ms, Fragment.prog(whole), dst, end) ->
    Leaf.Body(ms, R.NPlus{g, a}, Fragment.prog(whole), dst, Fragment.exit(R.NPlus{g, a}, Decode.pc(dst)), end)

def stop(+a: R.Node, +g: Bool, +x: String, +ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +mid: F.Point,
    +end: F.Point, +q: U32, +rest: List<&2, F.Move>, short: N.le(Leaf.count(rest), Leaf.count(ms)), left: Leaf.Derives(a, src, mid, x),
    done: Control.Go(rest, prog, mid, q, end)) -> Leaf.Body(ms, R.NPlus{g, a}, prog, src, q, end):
  (+dst, (pos, (quiet, (+rem, (small, trace))))) = done
  (dst, (pos, (x, (Control.reframe(R.NPlus{g, a}, src, dst, src, mid, x, {==}, Equal.sym(P.At, Control.cursor(dst), Control.cursor(mid), quiet),
      Parts.plus.once(g, a, x, src, mid, left)), (rem,
    (N.le_trans(Leaf.count(rem), Leaf.count(rest), Leaf.count(ms), N.le_of_lt(Leaf.count(rem), Leaf.count(rest), small), short), trace))))))

def more.finish(+a: R.Node, +g: Bool, +x: String, +ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +mid: F.Point,
    +step: F.Point, +end: F.Point, +q: U32, +rest: List<&2, F.Move>, quiet: {Control.cursor(step) == Control.cursor(mid) : P.At},
    short: N.le(Leaf.count(rest), Leaf.count(ms)), left: Leaf.Derives(a, src, mid, x), right: Leaf.Body(rest, R.NPlus{g, a}, prog, step, q, end)) ->
    Leaf.Body(ms, R.NPlus{g, a}, prog, src, q, end):
  (+dst, (pos, (+y, (proof, (+rem, (small, trace)))))) = right
  (dst, (pos, (x ++ y, (Parts.plus.more(g, a, x, y, src, mid, dst, left,
      Control.reframe(R.NPlus{g, a}, mid, dst, step, dst, y, quiet, {==}, proof)),
    (rem, (N.le_trans(Leaf.count(rem), Leaf.count(rest), Leaf.count(ms), small, short), trace))))))

def again(+a: R.Node, +g: Bool, +x: String, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +mid: F.Point,
    +end: F.Point, +tail: List<&2, R.Inst>, +limit: Nat, +fuel: Nat, +rest: List<&2, F.Move>, +q: U32,
    count: N.le(Leaf.count(ms), fuel), +short: N.le(Leaf.count(rest), Leaf.count(ms)),
    room: Fragment.Room(R.NPlus{g, a}, Decode.pc(src), limit), suffix: Win.Suffix(whole, Decode.pc(src), R.emit(R.NPlus{g, a}, Decode.pc(src), tail)),
    eq: {Fragment.exit(R.NPlus{g, a}, Decode.pc(src)) == q : U32},
    left: Leaf.Derives(a, src, mid, x), loop: Recur(a, g, whole, tail, limit, end, fuel),
    move: Control.Go(rest, Fragment.prog(whole), mid, Decode.pc(src), end)) ->
    Leaf.Body(ms, R.NPlus{g, a}, Fragment.prog(whole), src, q, end):
  (+dst, (+pos, (quiet, (+remaining, (+small, path))))) = move
  +take = N.lt_of_lt_of_le(Leaf.count(remaining), Leaf.count(rest), Leaf.count(ms), small, short)
  +within = N.lt_of_lt_of_le(Leaf.count(remaining), Leaf.count(ms), fuel, take, count)
  +next = loop(dst, remaining, within,
    (%Equal.sym(U32, Decode.pc(dst), Decode.pc(src), pos) : Fragment.Room(R.NPlus{g, a}, _, limit); room),
    (%Equal.sym(U32, Decode.pc(dst), Decode.pc(src), pos) : Win.Suffix(whole, _, R.emit(R.NPlus{g, a}, _, tail)); suffix), path)
  more.finish(a, g, x, ms, Fragment.prog(whole), src, mid, dst, end, q, remaining, quiet,
    N.le_of_lt(Leaf.count(remaining), Leaf.count(ms), take), left,
    (%eq : Leaf.Body(remaining, R.NPlus{g, a}, Fragment.prog(whole), dst, _, end)
     %pos : Leaf.Body(remaining, R.NPlus{g, a}, Fragment.prog(whole), dst, Fragment.exit(R.NPlus{g, a}, _), end)
     next))

def branch(g: Bool, s: F.Branch, +a: R.Node, +x: String, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point,
    +mid: F.Point, +end: F.Point, +tail: List<&2, R.Inst>, +limit: Nat, +fuel: Nat, +rest: List<&2, F.Move>,
    count: N.le(Leaf.count(ms), fuel), short: N.le(Leaf.count(rest), Leaf.count(ms)),
    room: Fragment.Room(R.NPlus{g, a}, Decode.pc(src), limit), suffix: Win.Suffix(whole, Decode.pc(src), R.emit(R.NPlus{g, a}, Decode.pc(src), tail)),
    eq: {Fragment.exit(R.NPlus{g, a}, Decode.pc(src)) == out(a, Decode.pc(src)) : U32}, left: Leaf.Derives(a, src, mid, x),
    loop: Recur(a, g, whole, tail, limit, end, fuel), move: Control.Go(rest, Fragment.prog(whole), mid,
      Invert.target(s, Bool.pick(U32, g, Decode.pc(src), out(a, Decode.pc(src))), Bool.pick(U32, g, out(a, Decode.pc(src)), Decode.pc(src))), end)) ->
    Leaf.Body(ms, R.NPlus{g, a}, Fragment.prog(whole), src, out(a, Decode.pc(src)), end):
  match g s:
    case True{} F.Primary{}:
      again(a, True{}, x, ms, whole, src, mid, end, tail, limit, fuel, rest, out(a, Decode.pc(src)), count, short, room, suffix, eq, left, loop, move)
    case True{} F.Secondary{}:
      stop(a, True{}, x, ms, Fragment.prog(whole), src, mid, end, out(a, Decode.pc(src)), rest, short, left, move)
    case False{} F.Primary{}:
      stop(a, False{}, x, ms, Fragment.prog(whole), src, mid, end, out(a, Decode.pc(src)), rest, short, left, move)
    case False{} F.Secondary{}:
      again(a, False{}, x, ms, whole, src, mid, end, tail, limit, fuel, rest, out(a, Decode.pc(src)), count, short, room, suffix, eq, left, loop, move)

def dispatch(+g: Bool, +a: R.Node, +x: String, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point,
    +mid: F.Point, +end: F.Point, +tail: List<&2, R.Inst>, +limit: Nat, +fuel: Nat, +rest: List<&2, F.Move>,
    count: N.le(Leaf.count(ms), fuel), short: N.le(Leaf.count(rest), Leaf.count(ms)),
    room: Fragment.Room(R.NPlus{g, a}, Decode.pc(src), limit), suffix: Win.Suffix(whole, Decode.pc(src), R.emit(R.NPlus{g, a}, Decode.pc(src), tail)),
    eq: {Fragment.exit(R.NPlus{g, a}, Decode.pc(src)) == out(a, Decode.pc(src)) : U32}, left: Leaf.Derives(a, src, mid, x),
    loop: Recur(a, g, whole, tail, limit, end, fuel), move: +Sigma<F.Branch, s => Control.Go(rest, Fragment.prog(whole), mid,
      Invert.target(s, Bool.pick(U32, g, Decode.pc(src), out(a, Decode.pc(src))), Bool.pick(U32, g, out(a, Decode.pc(src)), Decode.pc(src))), end)>) ->
    Leaf.Body(ms, R.NPlus{g, a}, Fragment.prog(whole), src, out(a, Decode.pc(src)), end):
  (s, done) = move
  branch(g, s, a, x, ms, whole, src, mid, end, tail, limit, fuel, rest, count, short, room, suffix, eq, left, loop, done)

def after(+a: R.Node, +g: Bool, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, +fuel: Nat, count: N.le(Leaf.count(ms), fuel),
    room: Fragment.Room(R.NPlus{g, a}, Decode.pc(src), limit), at: Win.Suffix(whole, Decode.pc(src), R.emit(R.NPlus{g, a}, Decode.pc(src), tail)),
    eq: {Fragment.exit(R.NPlus{g, a}, Decode.pc(src)) == out(a, Decode.pc(src)) : U32},
    split: {R.trie.at(R.Inst, Fragment.prog(whole), Fragment.exit(a, Decode.pc(src))) == Some{R.ISplit{
      Bool.pick(U32, g, Decode.pc(src), out(a, Decode.pc(src))), Bool.pick(U32, g, out(a, Decode.pc(src)), Decode.pc(src))}} : Maybe<&2, R.Inst>},
    accept: {R.trie.at(R.Inst, Fragment.prog(whole), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    body: Leaf.Body(ms, a, Fragment.prog(whole), src, Fragment.exit(a, Decode.pc(src)), end), loop: Recur(a, g, whole, tail, limit, end, fuel)) ->
    Leaf.Body(ms, R.NPlus{g, a}, Fragment.prog(whole), src, out(a, Decode.pc(src)), end):
  (+mid, (pos, (+text, (holds, (+rest, (less, path)))))) = body
  +p = Decode.pc(src)
  +q = out(a, p)
  +prog = Fragment.prog(whole)
  +x = Bool.pick(U32, g, p, q)
  +y = Bool.pick(U32, g, q, p)
  +i : R.Inst = R.ISplit{x, y}
  here : {R.trie.at(R.Inst, prog, Decode.pc(mid)) == Some{i} : Maybe<&2, R.Inst>} = (
    %Equal.sym(U32, Decode.pc(mid), Fragment.exit(a, p), pos) : {R.trie.at(R.Inst, prog, _) == Some{i} : Maybe<&2, R.Inst>}
    split)
  dispatch(g, a, text, ms, whole, src, mid, end, tail, limit, fuel, rest, count, less, room, at, eq, holds, loop,
    Control.split(rest, x, y, prog, mid, end, Leaf.first(rest, i, prog, mid, end, {==}, here, accept, path)))

def body(+a: R.Node, +g: Bool, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, +high: N.le(limit, U32.to_nat(4294967295)), +size: N.le(W.length(whole), limit),
    +fuel: Nat, +count: N.le(Leaf.count(ms), fuel), ready: Cuts(a, g, Decode.pc(src), limit),
    room: Fragment.Room(R.NPlus{g, a}, Decode.pc(src), limit), +at: Win.Suffix(whole, Decode.pc(src), R.emit(R.NPlus{g, a}, Decode.pc(src), tail)),
    accept: {R.trie.at(R.Inst, Fragment.prog(whole), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}, path: F.Trace(ms, Fragment.prog(whole), src, end),
    read: Fragment.Read(a, whole, tail.with(a, g, Decode.pc(src), tail), limit, end, fuel), loop: Recur(a, g, whole, tail, limit, end, fuel)) ->
    Leaf.Body(ms, R.NPlus{g, a}, Fragment.prog(whole), src, Fragment.exit(R.NPlus{g, a}, Decode.pc(src)), end):
  (+child, +eq) = ready
  +p = Decode.pc(src)
  +q = out(a, p)
  +m = Fragment.exit(a, p)
  +prog = Fragment.prog(whole)
  +word = Trie.room(limit, high)
  +mt = tail.with(a, g, p, tail)
  +m_nat = Fragment.exit.nat(a, p, limit, word, child)
  m_fit : N.lt(U32.to_nat(m), limit) = (%Equal.sym(Nat, U32.to_nat(m), Nat.add(U32.to_nat(p), W.width(a)), m_nat) : N.lt(_, limit); child)
  at_m = Win.leave(whole, p, a, mt, limit, word, N.le_of_lt(Nat.add(U32.to_nat(p), W.width(a)), limit, child), at)
  split = Win.fetch(whole, m, R.ISplit{Bool.pick(U32, g, p, q), Bool.pick(U32, g, q, p)}, tail, limit, high, size, m_fit, at_m)
  %Equal.sym(U32, Fragment.exit(R.NPlus{g, a}, p), q, eq) : Leaf.Body(ms, R.NPlus{g, a}, prog, src, _, end)
  after(a, g, ms, whole, src, end, tail, limit, fuel, count, room, at, eq, split, accept, read(src, ms, count, child, at, path), loop)
