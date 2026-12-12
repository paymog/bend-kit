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
import ./emit-target-proof.bend as Target
import ./trie-from-proof.bend as Trie
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def entry(+p: U32) -> U32:
  (p + 1 : U32)

def close(+a: R.Node, +p: U32) -> U32:
  Fragment.exit(a, entry(p))

def Cuts(+a: R.Node, +k: U32, +p: U32, +limit: Nat) -> Data:
  +Sigma<N.lt(U32.to_nat(p), limit), _ => +Sigma<Fragment.Room(a, entry(p), limit), _ =>
    {Fragment.exit(R.NGroup{k, a}, p) == (close(a, p) + 1 : U32) : U32}>>

def cuts(+a: R.Node, +k: U32, +p: U32, +limit: Nat, +high: N.le(limit, U32.to_nat(4294967295)),
    +room: Fragment.Room(R.NGroup{k, a}, p, limit)) -> Cuts(a, k, p, limit):
  +n : R.Node = R.NGroup{k, a}
  +pn = U32.to_nat(p)
  +w = W.width(a)
  +small = Fragment.reached(n, p, limit, room)
  +e = entry(p)
  +inc = Trie.next(p, limit, small, high)
  +word = Trie.room(limit, high)
  +mid = Nat.add(1n+pn, w)
  +shape = Equal.trans(Nat, Nat.add(pn, 1n+Nat.add(w, 1n)), Nat.add(1n+pn, Nat.add(w, 1n)), 1n+mid,
    N.add_succ(pn, Nat.add(w, 1n)), Target.plus.end(1n+pn, w))
  +bound : N.lt(1n+mid, limit) = (%shape : N.lt(_, limit); room)
  +before = N.lt_trans(mid, 1n+mid, limit, N.lt_succ_self(mid), bound)
  +body : Fragment.Room(a, e, limit) = (%Equal.sym(Nat, U32.to_nat(e), 1n+pn, inc) : N.lt(Nat.add(_, w), limit); before)
  +q = close(a, p)
  +q_nat : {U32.to_nat(q) == mid : Nat} = (%inc : {U32.to_nat(q) == Nat.add(_, w) : Nat}; Fragment.exit.nat(a, e, limit, word, body))
  +q_fit : N.lt(U32.to_nat(q), limit) = (%Equal.sym(Nat, U32.to_nat(q), mid, q_nat) : N.lt(_, limit); before)
  +end_nat : {U32.to_nat((q + 1 : U32)) == 1n+mid : Nat} = (%q_nat : {U32.to_nat((q + 1 : U32)) == 1n+_ : Nat}; Trie.next(q, limit, q_fit, high))
  +out = Fragment.exit(n, p)
  (small, (body, L.u32_to_nat_inj(out, (q + 1 : U32), Equal.trans(Nat, U32.to_nat(out), 1n+mid, U32.to_nat((q + 1 : U32)),
    Equal.trans(Nat, U32.to_nat(out), Nat.add(pn, 1n+Nat.add(w, 1n)), 1n+mid, Fragment.exit.nat(n, p, limit, word, room), shape),
    Equal.sym(Nat, U32.to_nat((q + 1 : U32)), 1n+mid, end_nat)))))

def lift(+k: U32, +a: R.Node, +src: F.Point, +dst: F.Point, +x: String, derives: Leaf.Derives(a, src, dst, x)) ->
    Leaf.Derives(R.NGroup{k, a}, src, dst, x):
  (text, (+f, holds)) = derives
  (text, (1n+f, holds))

def complete(+a: R.Node, +k: U32, +x: String, +ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +after: F.Point,
    +stop: F.Point, +end: F.Point, +rest: List<&2, F.Move>, start: {Control.cursor(after) == Control.cursor(src) : P.At},
    short: N.le(Leaf.count(rest), Leaf.count(ms)), derives: Leaf.Derives(a, after, stop, x),
    move: Control.Go(rest, prog, stop, (Decode.pc(stop) + 1 : U32), end)) ->
    Leaf.Body(ms, R.NGroup{k, a}, prog, src, (Decode.pc(stop) + 1 : U32), end):
  (+dst, (pos, (quiet, (+rem, (small, trace))))) = move
  accept : Leaf.Derives(R.NGroup{k, a}, after, stop, x) = lift(k, a, after, stop, x, derives)
  (dst, (pos, (x, (Control.reframe(R.NGroup{k, a}, src, dst, after, stop, x, start,
    Equal.sym(P.At, Control.cursor(dst), Control.cursor(stop), quiet), accept),
    (rem, (N.le_trans(Leaf.count(rem), Leaf.count(rest), Leaf.count(ms), N.le_of_lt(Leaf.count(rem), Leaf.count(rest), small), short), trace))))))

def finish(+a: R.Node, +k: U32, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +beg: F.Point, +end: F.Point,
    +entered: List<&2, F.Move>, +cut: U32, +open_quiet: {Control.cursor(beg) == Control.cursor(src) : P.At},
    shorter: N.le(Leaf.count(entered), Leaf.count(ms)), +save_at: {R.trie.at(R.Inst, Fragment.prog(whole), cut) == Some{R.ISave{(2 * k + 1 : U32)}} : Maybe<&2, R.Inst>},
    accept: {R.trie.at(R.Inst, Fragment.prog(whole), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    body: Leaf.Body(entered, a, Fragment.prog(whole), beg, cut, end)) ->
    Leaf.Body(ms, R.NGroup{k, a}, Fragment.prog(whole), src, (cut + 1 : U32), end):
  (+stop, (+pc_eq, (+x, (derives, (+rest, (less, path)))))) = body
  +p = Decode.pc(stop)
  +prog = Fragment.prog(whole)
  +key = (2 * k + 1 : U32)
  +save : {R.trie.at(R.Inst, prog, p) == Some{R.ISave{key}} : Maybe<&2, R.Inst>} = (
    %Equal.sym(U32, p, cut, pc_eq) : {R.trie.at(R.Inst, prog, _) == Some{R.ISave{key}} : Maybe<&2, R.Inst>}
    save_at)
  %pc_eq : Leaf.Body(ms, R.NGroup{k, a}, prog, src, (_ + 1 : U32), end)
  complete(a, k, x, ms, prog, src, beg, stop, end, rest, open_quiet,
    N.le_trans(Leaf.count(rest), Leaf.count(entered), Leaf.count(ms), less, shorter), derives,
    Control.save(rest, key, prog, stop, end, Leaf.first(rest, R.ISave{key}, prog, stop, end, {==}, save, accept, path)))

def read.after(+a: R.Node, +k: U32, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, +fuel: Nat, count: N.le(Leaf.count(ms), fuel), live: Fragment.Room(a, entry(Decode.pc(src)), limit),
    suffix: Win.Suffix(whole, entry(Decode.pc(src)), R.emit(a, entry(Decode.pc(src)), tail)),
    save_at: {R.trie.at(R.Inst, Fragment.prog(whole), close(a, Decode.pc(src))) == Some{R.ISave{(2 * k + 1 : U32)}} : Maybe<&2, R.Inst>},
    accept: {R.trie.at(R.Inst, Fragment.prog(whole), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    read: Fragment.Read(a, whole, tail, limit, end, fuel), move: Control.Go(ms, Fragment.prog(whole), src, entry(Decode.pc(src)), end)) ->
    Leaf.Body(ms, R.NGroup{k, a}, Fragment.prog(whole), src, (close(a, Decode.pc(src)) + 1 : U32), end):
  (+beg, (addr, (quiet, (+rest, (less, path))))) = move
  +small = N.le_of_lt(Leaf.count(rest), Leaf.count(ms), less)
  finish(a, k, ms, whole, src, beg, end, rest, close(a, Decode.pc(src)), quiet, small, save_at, accept,
    Fragment.cat.after(a, entry(Decode.pc(src)), whole, tail, limit, end, fuel, ms, count, live, suffix, read, beg, rest, addr, small, path))

def body(+a: R.Node, +k: U32, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, +high: N.le(limit, U32.to_nat(4294967295)), +size: N.le(W.length(whole), limit),
    +fuel: Nat, count: N.le(Leaf.count(ms), fuel), ready: Cuts(a, k, Decode.pc(src), limit),
    +at: Win.Suffix(whole, Decode.pc(src), R.emit(R.NGroup{k, a}, Decode.pc(src), tail)),
    +accept: {R.trie.at(R.Inst, Fragment.prog(whole), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    path: F.Trace(ms, Fragment.prog(whole), src, end),
    read: Fragment.Read(a, whole, R.ISave{(2 * k + 1 : U32)} <> tail, limit, end, fuel)) ->
    Leaf.Body(ms, R.NGroup{k, a}, Fragment.prog(whole), src, Fragment.exit(R.NGroup{k, a}, Decode.pc(src)), end):
  (+small, (+live, eq)) = ready
  +p = Decode.pc(src)
  +ent = entry(p)
  +key = (2 * k : U32)
  +last : R.Inst = R.ISave{(2 * k + 1 : U32)}
  +rest : List<&2, R.Inst> = last <> tail
  +child = R.emit(a, ent, rest)
  +prog = Fragment.prog(whole)
  +word = Trie.room(limit, high)
  +location = Win.advance(whole, p, R.ISave{key}, child, limit, high, small, at)
  +cut = close(a, p)
  +cut_nat = Fragment.exit.nat(a, ent, limit, word, live)
  +cut_live : N.lt(U32.to_nat(cut), limit) = (%Equal.sym(Nat, U32.to_nat(cut), Nat.add(U32.to_nat(ent), W.width(a)), cut_nat) : N.lt(_, limit); live)
  +cut_fit = N.le_of_lt(Nat.add(U32.to_nat(ent), W.width(a)), limit, live)
  save_at = Win.fetch(whole, cut, last, tail, limit, high, size, cut_live, Win.leave(whole, ent, a, rest, limit, word, cut_fit, location))
  open_at = Win.fetch(whole, p, R.ISave{key}, child, limit, high, size, small, at)
  %Equal.sym(U32, Fragment.exit(R.NGroup{k, a}, p), (cut + 1 : U32), eq) : Leaf.Body(ms, R.NGroup{k, a}, prog, src, _, end)
  read.after(a, k, ms, whole, src, end, rest, limit, fuel, count, live, location, save_at, accept, read,
    Control.save(ms, key, prog, src, end, Leaf.first(ms, R.ISave{key}, prog, src, end, {==}, open_at, accept, path)))
