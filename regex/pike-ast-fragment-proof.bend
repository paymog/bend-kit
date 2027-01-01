import Base
import ./regex.bend as R
import ./pike-path-forward-proof.bend as F
import ./pike-path-decode-proof.bend as Decode
import ./pike-ast-leaf-proof.bend as Leaf
import ./pike-ast-compose-proof.bend as Parts
import ./emit-window-proof.bend as Window
import ./emit-width-proof.bend as W
import ./utf8-run-proof.bend as Words
import ./trie-from-proof.bend as Trie
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def prog(+xs: List<&2, R.Inst>) -> R.Trie<R.Inst>:
  R.trie.from(R.Inst, xs, 0, R.TTip{})

def exit(+n: R.Node, +pc: U32) -> U32:
  (pc + R.size(n) : U32)

def Room(+n: R.Node, +pc: U32, +limit: Nat) -> Data:
  N.lt(Nat.add(U32.to_nat(pc), W.width(n)), limit)

def reached(+n: R.Node, +pc: U32, +limit: Nat, live: Room(n, pc, limit)) -> N.lt(U32.to_nat(pc), limit):
  +p = U32.to_nat(pc)
  +w = W.width(n)
  N.lt_of_le_of_lt(p, Nat.add(p, w), limit, N.le_add_right(p, w), live)

def exit.nat(+n: R.Node, +pc: U32, +limit: Nat, +word: N.lt(limit, L.pow2(32n)), live: Room(n, pc, limit)) ->
    {U32.to_nat(exit(n, pc)) == Nat.add(U32.to_nat(pc), W.width(n)) : Nat}:
  +p = U32.to_nat(pc)
  +w = W.width(n)
  +fit = N.le_of_lt(Nat.add(p, w), limit, live)
  W.sum(pc, R.size(n), p, w, limit, word, {==}, W.size(n, limit, word, W.right.fit(p, w, limit, fit)), fit)

def source(+whole: List<&2, R.Inst>, +pc: U32, +op: R.Inst, +tail: List<&2, R.Inst>, +limit: Nat,
    high: N.le(limit, U32.to_nat(4294967295)), size: N.le(W.length(whole), limit),
    live: N.lt(U32.to_nat(pc), limit), at: Window.Suffix(whole, pc, op <> tail)) ->
    {R.trie.at(R.Inst, prog(whole), pc) == Some{op} : Maybe<&2, R.Inst>}:
  Window.fetch(whole, pc, op, tail, limit, high, size, live, at)

def set(+ms: List<&2, F.Move>, +neg: Bool, +items: List<&2, R.Item>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, high: N.le(limit, U32.to_nat(4294967295)), size: N.le(W.length(whole), limit),
    room: Room(R.NSet{neg, items}, Decode.pc(src), limit), at: Window.Suffix(whole, Decode.pc(src), R.ISet{neg, items} <> tail),
    done: {R.trie.at(R.Inst, prog(whole), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}, path: F.Trace(ms, prog(whole), src, end)) ->
    Leaf.Body(ms, R.NSet{neg, items}, prog(whole), src, exit(R.NSet{neg, items}, Decode.pc(src)), end):
  +n : R.Node = R.NSet{neg, items}
  +i : R.Inst = R.ISet{neg, items}
  Leaf.set(ms, neg, items, prog(whole), src, end,
    Leaf.first(ms, i, prog(whole), src, end, {==}, source(whole, Decode.pc(src), i, tail, limit, high, size, reached(n, Decode.pc(src), limit, room), at), done, path))

def assertion(+ms: List<&2, F.Move>, +k: U32, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, high: N.le(limit, U32.to_nat(4294967295)), size: N.le(W.length(whole), limit),
    room: Room(R.NAssert{k}, Decode.pc(src), limit), at: Window.Suffix(whole, Decode.pc(src), R.IAssert{k} <> tail),
    done: {R.trie.at(R.Inst, prog(whole), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}, path: F.Trace(ms, prog(whole), src, end)) ->
    Leaf.Body(ms, R.NAssert{k}, prog(whole), src, exit(R.NAssert{k}, Decode.pc(src)), end):
  +n : R.Node = R.NAssert{k}
  +i : R.Inst = R.IAssert{k}
  Leaf.assertion(ms, k, prog(whole), src, end,
    Leaf.first(ms, i, prog(whole), src, end, {==}, source(whole, Decode.pc(src), i, tail, limit, high, size, reached(n, Decode.pc(src), limit, room), at), done, path))

def empty(+ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    path: F.Trace(ms, prog(whole), src, end)) ->
    Leaf.Body(ms, R.NEmpty{}, prog(whole), src, exit(R.NEmpty{}, Decode.pc(src)), end):
  %Equal.sym(U32, (Decode.pc(src) + 0 : U32), Decode.pc(src), Words.add.zero(Decode.pc(src))) : Leaf.Body(ms, R.NEmpty{}, prog(whole), src, _, end)
  Leaf.empty(ms, prog(whole), src, end, path)

def CatCuts(+a: R.Node, +b: R.Node, +pc: U32, +limit: Nat) -> Data:
  +Sigma<Room(a, pc, limit), _ => +Sigma<Room(b, exit(a, pc), limit), _ =>
    {exit(R.NCat{a, b}, pc) == exit(b, exit(a, pc)) : U32}>>

def cat.cuts(+a: R.Node, +b: R.Node, +pc: U32, +limit: Nat, +word: N.lt(limit, L.pow2(32n)), +live: Room(R.NCat{a, b}, pc, limit)) ->
    CatCuts(a, b, pc, limit):
  +p = U32.to_nat(pc)
  +x = W.width(a)
  +y = W.width(b)
  +assoc = N.add_assoc(p, x, y)
  +middle = Nat.add(p, x)
  +both : N.lt(Nat.add(middle, y), limit) = (
    %Equal.sym(Nat, Nat.add(middle, y), Nat.add(p, Nat.add(x, y)), assoc) : N.lt(_, limit)
    live)
  +left : Room(a, pc, limit) = N.lt_of_le_of_lt(middle, Nat.add(middle, y), limit, N.le_add_right(middle, y), both)
  +cut = exit(a, pc)
  +mid_eq = exit.nat(a, pc, limit, word, left)
  +right : Room(b, cut, limit) = (%Equal.sym(Nat, U32.to_nat(cut), middle, mid_eq) : N.lt(Nat.add(_, y), limit); both)
  +q = exit(R.NCat{a, b}, pc)
  +r = exit(b, cut)
  left_eq = exit.nat(R.NCat{a, b}, pc, limit, word, live)
  right_eq = exit.nat(b, cut, limit, word, right)
  r_nat : {U32.to_nat(r) == Nat.add(middle, y) : Nat} = (%mid_eq : {U32.to_nat(r) == Nat.add(_, y) : Nat}; right_eq)
  (left, (right, L.u32_to_nat_inj(q, r, Equal.trans(Nat, U32.to_nat(q), Nat.add(middle, y), U32.to_nat(r),
    Equal.trans(Nat, U32.to_nat(q), Nat.add(p, Nat.add(x, y)), Nat.add(middle, y), left_eq,
      Equal.sym(Nat, Nat.add(middle, y), Nat.add(p, Nat.add(x, y)), assoc)),
    Equal.sym(Nat, U32.to_nat(r), Nat.add(middle, y), r_nat)))))

def Read(+n: R.Node, +whole: List<&2, R.Inst>, +tail: List<&2, R.Inst>, +limit: Nat, +end: F.Point, +fuel: Nat) -> Type:
  @mid:F.Point -> @ms:List<&2, F.Move> -> N.le(Leaf.count(ms), fuel) ->
    Room(n, Decode.pc(mid), limit) -> Window.Suffix(whole, Decode.pc(mid), R.emit(n, Decode.pc(mid), tail)) ->
    F.Trace(ms, prog(whole), mid, end) -> Leaf.Body(ms, n, prog(whole), mid, exit(n, Decode.pc(mid)), end)

def cat.after(+b: R.Node, +cut: U32, +whole: List<&2, R.Inst>, +tail: List<&2, R.Inst>, +limit: Nat, +end: F.Point,
    +fuel: Nat, +ms: List<&2, F.Move>, count: N.le(Leaf.count(ms), fuel), live: Room(b, cut, limit),
    at: Window.Suffix(whole, cut, R.emit(b, cut, tail)), next: Read(b, whole, tail, limit, end, fuel),
    +mid: F.Point, +rest: List<&2, F.Move>, +bound: {Decode.pc(mid) == cut : U32}, short: N.le(Leaf.count(rest), Leaf.count(ms)),
    steps: F.Trace(rest, prog(whole), mid, end)) -> Leaf.Body(rest, b, prog(whole), mid, exit(b, cut), end):
  %bound : Leaf.Body(rest, b, prog(whole), mid, exit(b, _), end)
  next(mid, rest, N.le_trans(Leaf.count(rest), Leaf.count(ms), fuel, short, count),
    (%Equal.sym(U32, Decode.pc(mid), cut, bound) : Room(b, _, limit); live),
    (%Equal.sym(U32, Decode.pc(mid), cut, bound) : Window.Suffix(whole, _, R.emit(b, _, tail)); at), steps)

def cat.with(+a: R.Node, +b: R.Node, +ms: List<&2, F.Move>, +whole: List<&2, R.Inst>, +src: F.Point, +end: F.Point,
    +tail: List<&2, R.Inst>, +limit: Nat, +word: N.lt(limit, L.pow2(32n)), +fuel: Nat, +count: N.le(Leaf.count(ms), fuel),
    +at: Window.Suffix(whole, Decode.pc(src), R.emit(R.NCat{a, b}, Decode.pc(src), tail)),
    +cuts: CatCuts(a, b, Decode.pc(src), limit), path: F.Trace(ms, prog(whole), src, end),
    left: Read(a, whole, R.emit(b, exit(a, Decode.pc(src)), tail), limit, end, fuel),
    right: Read(b, whole, tail, limit, end, fuel)) ->
    Leaf.Body(ms, R.NCat{a, b}, prog(whole), src, exit(R.NCat{a, b}, Decode.pc(src)), end):
  (+ra, (rb, eq)) = cuts
  +p = Decode.pc(src)
  +cut = exit(a, p)
  +dest = exit(b, cut)
  +more = R.emit(b, cut, tail)
  +fit = N.le_of_lt(Nat.add(U32.to_nat(p), W.width(a)), limit, ra)
  +next = Window.leave(whole, p, a, more, limit, word, fit, at)
  %Equal.sym(U32, exit(R.NCat{a, b}, p), dest, eq) : Leaf.Body(ms, R.NCat{a, b}, prog(whole), src, _, end)
  Parts.cat.body(a, b, ms, prog(whole), src, cut, dest, end, left(src, ms, count, ra, at, path),
    mid => rest => boundary => short => steps =>
      cat.after(b, cut, whole, tail, limit, end, fuel, ms, count, rb, next, right, mid, rest, boundary, short, steps))
