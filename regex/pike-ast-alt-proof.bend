import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-path-decode-proof.bend as Decode
import ./pike-ast-leaf-proof.bend as Leaf
import ./pike-ast-control-proof.bend as Control
import ./pike-move-invert-proof.bend as Invert
import ./pike-ast-fragment-proof.bend as Fragment
import ./emit-window-proof.bend as Win
import ./emit-width-proof.bend as W
import ./emit-target-proof.bend as Target
import ./trie-from-proof.bend as Trie
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lpc(+p: U32) -> U32:
  (p + 1 : U32)

def jpc(+a: R.Node, +p: U32) -> U32:
  Fragment.exit(a, lpc(p))

def rpc(+a: R.Node, +p: U32) -> U32:
  (jpc(a, p) + 1 : U32)

def out(+a: R.Node, +b: R.Node, +p: U32) -> U32:
  Fragment.exit(b, rpc(a, p))

def Cuts(+a: R.Node, +b: R.Node, +p: U32, +limit: Nat) -> Data:
  +Sigma<N.lt(U32.to_nat(p), limit), _ => +Sigma<Fragment.Room(a, lpc(p), limit), _ =>
    +Sigma<N.lt(U32.to_nat(jpc(a, p)), limit), _ => +Sigma<Fragment.Room(b, rpc(a, p), limit), _ =>
      {Fragment.exit(R.NAlt{a, b}, p) == out(a, b, p) : U32}>>>>

def cuts(+a: R.Node, +b: R.Node, +p: U32, +limit: Nat, +high: N.le(limit, U32.to_nat(4294967295)),
    +room: Fragment.Room(R.NAlt{a, b}, p, limit)) -> Cuts(a, b, p, limit):
  +n : R.Node = R.NAlt{a, b}
  +pn = U32.to_nat(p)
  +x = W.width(a)
  +y = W.width(b)
  +small = Fragment.reached(n, p, limit, room)
  +word = Trie.room(limit, high)
  +l = lpc(p)
  +l_nat = Trie.next(p, limit, small, high)
  +j = jpc(a, p)
  +jn = Nat.add(1n+pn, x)
  +r = rpc(a, p)
  +rn : Nat = 1n+jn
  +dest = out(a, b, p)
  +shape = Equal.trans(Nat, Nat.add(pn, 1n+Nat.add(x, 1n+y)), Nat.add(1n+pn, Nat.add(x, 1n+y)), Nat.add(rn, y),
    N.add_succ(pn, Nat.add(x, 1n+y)), Target.after.mid(1n+pn, x, y))
  +end_ok : N.lt(Nat.add(rn, y), limit) = (%shape : N.lt(_, limit); room)
  +r_ok = N.lt_of_le_of_lt(rn, Nat.add(rn, y), limit, N.le_add_right(rn, y), end_ok)
  +j_ok = N.lt_trans(jn, rn, limit, N.lt_succ_self(jn), r_ok)
  +l_room : Fragment.Room(a, l, limit) = (%Equal.sym(Nat, U32.to_nat(l), 1n+pn, l_nat) : N.lt(Nat.add(_, x), limit); j_ok)
  +j_nat : {U32.to_nat(j) == jn : Nat} = (%l_nat : {U32.to_nat(j) == Nat.add(_, x) : Nat}; Fragment.exit.nat(a, l, limit, word, l_room))
  +j_fit : N.lt(U32.to_nat(j), limit) = (%Equal.sym(Nat, U32.to_nat(j), jn, j_nat) : N.lt(_, limit); j_ok)
  +r_nat : {U32.to_nat(r) == rn : Nat} = (%j_nat : {U32.to_nat(r) == 1n+_ : Nat}; Trie.next(j, limit, j_fit, high))
  +r_room : Fragment.Room(b, r, limit) = (%Equal.sym(Nat, U32.to_nat(r), rn, r_nat) : N.lt(Nat.add(_, y), limit); end_ok)
  +out_nat : {U32.to_nat(dest) == Nat.add(rn, y) : Nat} = (%r_nat : {U32.to_nat(dest) == Nat.add(_, y) : Nat}; Fragment.exit.nat(b, r, limit, word, r_room))
  +exit_pc = Fragment.exit(n, p)
  (small, (l_room, (j_fit, (r_room, L.u32_to_nat_inj(exit_pc, dest, Equal.trans(Nat, U32.to_nat(exit_pc), Nat.add(rn, y), U32.to_nat(dest),
    Equal.trans(Nat, U32.to_nat(exit_pc), Nat.add(pn, 1n+Nat.add(x, 1n+y)), Nat.add(rn, y), Fragment.exit.nat(n, p, limit, word, room), shape),
    Equal.sym(Nat, U32.to_nat(dest), Nat.add(rn, y), out_nat)))))))

def left.derives(+a: R.Node, +b: R.Node, +src: F.Point, +dst: F.Point, +x: String, proof: Leaf.Derives(a, src, dst, x)) ->
    Leaf.Derives(R.NAlt{a, b}, src, dst, x):
  (text, (+f, holds)) = proof
  (text, (1n+f, (True{}, holds)))

def right.derives(+a: R.Node, +b: R.Node, +src: F.Point, +dst: F.Point, +x: String, proof: Leaf.Derives(b, src, dst, x)) ->
    Leaf.Derives(R.NAlt{a, b}, src, dst, x):
  (text, (+f, holds)) = proof
  (text, (1n+f, (False{}, holds)))

def land(+a: R.Node, +b: R.Node, +ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +beg: F.Point, +stop: F.Point,
    +end: F.Point, +x: String, +q: U32, +rest: List<&2, F.Move>, quiet_start: {Control.cursor(beg) == Control.cursor(src) : P.At},
    shorter: N.le(Leaf.count(rest), Leaf.count(ms)), proof: Leaf.Derives(a, beg, stop, x), move: Control.Go(rest, prog, stop, q, end)) ->
    Leaf.Body(ms, R.NAlt{a, b}, prog, src, q, end):
  (+dst, (pos, (quiet, (+rem, (small, trace))))) = move
  (dst, (pos, (x, (Control.reframe(R.NAlt{a, b}, src, dst, beg, stop, x, quiet_start,
    Equal.sym(P.At, Control.cursor(dst), Control.cursor(stop), quiet), left.derives(a, b, beg, stop, x, proof)),
    (rem, (N.le_trans(Leaf.count(rem), Leaf.count(rest), Leaf.count(ms), N.le_of_lt(Leaf.count(rem), Leaf.count(rest), small), shorter), trace))))))

def finish.left(+a: R.Node, +b: R.Node, +ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +beg: F.Point, +end: F.Point,
    +entered: List<&2, F.Move>, +cut: U32, +q: U32, +quiet_start: {Control.cursor(beg) == Control.cursor(src) : P.At},
    shorter: N.le(Leaf.count(entered), Leaf.count(ms)), +jmp: {R.trie.at(R.Inst, prog, cut) == Some{R.IJmp{q}} : Maybe<&2, R.Inst>},
    accept: {R.trie.at(R.Inst, prog, Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    body: Leaf.Body(entered, a, prog, beg, cut, end)) -> Leaf.Body(ms, R.NAlt{a, b}, prog, src, q, end):
  (+stop, (pc_eq, (+x, (derives, (+rest, (less, path)))))) = body
  +p = Decode.pc(stop)
  +jump : {R.trie.at(R.Inst, prog, p) == Some{R.IJmp{q}} : Maybe<&2, R.Inst>} = (
    %Equal.sym(U32, p, cut, pc_eq) : {R.trie.at(R.Inst, prog, _) == Some{R.IJmp{q}} : Maybe<&2, R.Inst>}
    jmp)
  land(a, b, ms, prog, src, beg, stop, end, x, q, rest, quiet_start,
    N.le_trans(Leaf.count(rest), Leaf.count(entered), Leaf.count(ms), less, shorter), derives,
    Control.jump(rest, q, prog, stop, end, Leaf.first(rest, R.IJmp{q}, prog, stop, end, {==}, jump, accept, path)))

def finish.right(+a: R.Node, +b: R.Node, +ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +beg: F.Point, +end: F.Point,
    +entered: List<&2, F.Move>, +q: U32, +quiet: {Control.cursor(beg) == Control.cursor(src) : P.At},
    shorter: N.le(Leaf.count(entered), Leaf.count(ms)), body: Leaf.Body(entered, b, prog, beg, q, end)) ->
    Leaf.Body(ms, R.NAlt{a, b}, prog, src, q, end):
  (+dst, (pos, (+x, (derives, (+rem, (small, trace)))))) = body
  (dst, (pos, (x, (Control.reframe(R.NAlt{a, b}, src, dst, beg, dst, x, quiet, {==}, right.derives(a, b, beg, dst, x, derives)),
    (rem, (N.le_trans(Leaf.count(rem), Leaf.count(entered), Leaf.count(ms), small, shorter), trace))))))

def left.tail(+a: R.Node, +b: R.Node, +pc: U32, tail: List<&2, R.Inst>) -> List<&2, R.Inst>:
  R.IJmp{out(a, b, pc)} <> R.emit(b, rpc(a, pc), tail)

def branch(side: F.Branch, +a: R.Node, +b: R.Node, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, +fuel: Nat, count: N.le(Leaf.count(ms), fuel),
    live_l: Fragment.Room(a, lpc(Decode.pc(src)), limit), live_r: Fragment.Room(b, rpc(a, Decode.pc(src)), limit),
    at_l: Win.Suffix(whole, lpc(Decode.pc(src)), R.emit(a, lpc(Decode.pc(src)), left.tail(a, b, Decode.pc(src), tail))),
    at_r: Win.Suffix(whole, rpc(a, Decode.pc(src)), R.emit(b, rpc(a, Decode.pc(src)), tail)),
    jmp: {R.trie.at(R.Inst, Fragment.prog(whole), jpc(a, Decode.pc(src))) == Some{R.IJmp{out(a, b, Decode.pc(src))}} : Maybe<&2, R.Inst>},
    accept: {R.trie.at(R.Inst, Fragment.prog(whole), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    read_l: Fragment.Read(a, whole, left.tail(a, b, Decode.pc(src), tail), limit, end, fuel),
    read_r: Fragment.Read(b, whole, tail, limit, end, fuel),
    go: Control.Go(ms, Fragment.prog(whole), src, Invert.target(side, lpc(Decode.pc(src)), rpc(a, Decode.pc(src))), end)) ->
    Leaf.Body(ms, R.NAlt{a, b}, Fragment.prog(whole), src, out(a, b, Decode.pc(src)), end):
  match side:
    case F.Primary{}:
      (+beg, (addr, (quiet, (+rest, (less, trace))))) = go
      +p = Decode.pc(src)
      +small = N.le_of_lt(Leaf.count(rest), Leaf.count(ms), less)
      finish.left(a, b, ms, Fragment.prog(whole), src, beg, end, rest, jpc(a, p), out(a, b, p), quiet, small, jmp, accept,
        Fragment.cat.after(a, lpc(p), whole, left.tail(a, b, p, tail), limit, end, fuel, ms, count, live_l, at_l, read_l, beg, rest, addr, small, trace))
    case F.Secondary{}:
      (+beg, (addr, (quiet, (+rest, (less, trace))))) = go
      +p = Decode.pc(src)
      +small = N.le_of_lt(Leaf.count(rest), Leaf.count(ms), less)
      finish.right(a, b, ms, Fragment.prog(whole), src, beg, end, rest, out(a, b, p), quiet, small,
        Fragment.cat.after(b, rpc(a, p), whole, tail, limit, end, fuel, ms, count, live_r, at_r, read_r, beg, rest, addr, small, trace))

def dispatch(+a: R.Node, +b: R.Node, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, +fuel: Nat, count: N.le(Leaf.count(ms), fuel),
    live_l: Fragment.Room(a, lpc(Decode.pc(src)), limit), live_r: Fragment.Room(b, rpc(a, Decode.pc(src)), limit),
    at_l: Win.Suffix(whole, lpc(Decode.pc(src)), R.emit(a, lpc(Decode.pc(src)), left.tail(a, b, Decode.pc(src), tail))),
    at_r: Win.Suffix(whole, rpc(a, Decode.pc(src)), R.emit(b, rpc(a, Decode.pc(src)), tail)),
    jmp: {R.trie.at(R.Inst, Fragment.prog(whole), jpc(a, Decode.pc(src))) == Some{R.IJmp{out(a, b, Decode.pc(src))}} : Maybe<&2, R.Inst>},
    accept: {R.trie.at(R.Inst, Fragment.prog(whole), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    read_l: Fragment.Read(a, whole, left.tail(a, b, Decode.pc(src), tail), limit, end, fuel),
    read_r: Fragment.Read(b, whole, tail, limit, end, fuel),
    move: +Sigma<F.Branch, side => Control.Go(ms, Fragment.prog(whole), src, Invert.target(side, lpc(Decode.pc(src)), rpc(a, Decode.pc(src))), end)>) ->
    Leaf.Body(ms, R.NAlt{a, b}, Fragment.prog(whole), src, out(a, b, Decode.pc(src)), end):
  (side, done) = move
  branch(side, a, b, ms, whole, src, end, tail, limit, fuel, count, live_l, live_r, at_l, at_r, jmp, accept, read_l, read_r, done)

def body(+a: R.Node, +b: R.Node, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, +high: N.le(limit, U32.to_nat(4294967295)), +size: N.le(W.length(whole), limit),
    +fuel: Nat, count: N.le(Leaf.count(ms), fuel), ready: Cuts(a, b, Decode.pc(src), limit),
    +at: Win.Suffix(whole, Decode.pc(src), R.emit(R.NAlt{a, b}, Decode.pc(src), tail)),
    +accept: {R.trie.at(R.Inst, Fragment.prog(whole), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    path: F.Trace(ms, Fragment.prog(whole), src, end),
    read_l: Fragment.Read(a, whole, left.tail(a, b, Decode.pc(src), tail), limit, end, fuel),
    read_r: Fragment.Read(b, whole, tail, limit, end, fuel)) ->
    Leaf.Body(ms, R.NAlt{a, b}, Fragment.prog(whole), src, Fragment.exit(R.NAlt{a, b}, Decode.pc(src)), end):
  (+small, (+live_l, (+live_j, (live_r, eq)))) = ready
  +p = Decode.pc(src)
  +l = lpc(p)
  +j = jpc(a, p)
  +r = rpc(a, p)
  +dest = out(a, b, p)
  +i : R.Inst = R.ISplit{l, r}
  +jump : R.Inst = R.IJmp{dest}
  +rt = R.emit(b, r, tail)
  +lt = left.tail(a, b, p, tail)
  +ls = R.emit(a, l, lt)
  +prog = Fragment.prog(whole)
  +word = Trie.room(limit, high)
  +at_l = Win.advance(whole, p, i, ls, limit, high, small, at)
  +at_j = Win.leave(whole, l, a, lt, limit, word, N.le_of_lt(Nat.add(U32.to_nat(l), W.width(a)), limit, live_l), at_l)
  +at_r = Win.advance(whole, j, jump, rt, limit, high, live_j, at_j)
  jmp = Win.fetch(whole, j, jump, rt, limit, high, size, live_j, at_j)
  first = Win.fetch(whole, p, i, ls, limit, high, size, small, at)
  %Equal.sym(U32, Fragment.exit(R.NAlt{a, b}, p), dest, eq) : Leaf.Body(ms, R.NAlt{a, b}, prog, src, _, end)
  dispatch(a, b, ms, whole, src, end, tail, limit, fuel, count, live_l, live_r, at_l, at_r, jmp, accept, read_l, read_r,
    Control.split(ms, l, r, prog, src, end, Leaf.first(ms, i, prog, src, end, {==}, first, accept, path)))
