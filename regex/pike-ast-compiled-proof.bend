import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-path-decode-proof.bend as Decode
import ./pike-path-text-proof.bend as Text
import ./pike-move-invert-proof.bend as Invert
import ./pike-ast-leaf-proof.bend as Leaf
import ./pike-ast-control-proof.bend as Control
import ./pike-ast-fragment-proof.bend as A
import ./pike-ast-invert-proof.bend as Inversion
import ./pike-compiled-entry-proof.bend as Entry
import ./emit-window-proof.bend as Win
import ./emit-width-proof.bend as W
import ./emit-target-proof.bend as Target
import ./trie-from-proof.bend as Trie
import ./dfa-plain-trace-proof.bend as Plain
import ./pike-skip-proof.bend as Pike
import ./pike-source-proof.bend as Origin
import bend-mathlib@0.8.0.0/nat.bend as N

def halt(ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +end: F.Point,
    mark: {R.trie.at(R.Inst, prog, Decode.pc(src)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    trace: F.Trace(ms, prog, src, end)) -> {src == end : F.Point}:
  match ms:
    case Nil{}:
      trace
    case Con{+m, _}:
      (+step, _) = trace
      +op = Decode.opcode(m)
      +at = R.trie.at(R.Inst, prog, Decode.pc(src))
      Empty.absurd({src == end : F.Point}, Invert.invert(m, prog, src, R.IMatch{}, step,
        Leaf.same.op(at, op, R.IMatch{}, Decode.lookup(m, prog, src, step), mark)))

def Match(+n: R.Node, +start: F.Point, +end: F.Point) -> Data:
  +Sigma<String, text => Leaf.Derives(n, start, end, text)>

def finish(+n: R.Node, +ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +beg: F.Point, +mid: F.Point, +end: F.Point, +x: String,
    start: {Control.cursor(beg) == Control.cursor(src) : P.At}, held: Leaf.Derives(n, beg, mid, x),
    next_mark: {R.trie.at(R.Inst, prog, (Decode.pc(mid) + 1 : U32)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    go: Control.Go(ms, prog, mid, (Decode.pc(mid) + 1 : U32), end)) -> Match(n, src, end):
  (+dst, (pc, (quiet, (+rest, (_, trace))))) = go
  +mark : {R.trie.at(R.Inst, prog, Decode.pc(dst)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>} = (
    %Equal.sym(U32, Decode.pc(dst), (Decode.pc(mid) + 1 : U32), pc) : {R.trie.at(R.Inst, prog, _) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}
    next_mark)
  +same = halt(rest, prog, dst, end, mark, trace)
  stop : {Control.cursor(mid) == Control.cursor(end) : P.At} = (
    %same : {Control.cursor(mid) == Control.cursor(_) : P.At}
    Equal.sym(P.At, Control.cursor(dst), Control.cursor(mid), quiet))
  (x, Control.reframe(n, src, end, beg, mid, x, start, stop, held))

def leave(+n: R.Node, +ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +beg: F.Point, +end: F.Point, +cut: U32,
    start: {Control.cursor(beg) == Control.cursor(src) : P.At},
    close: {R.trie.at(R.Inst, prog, cut) == Some{R.ISave{1}} : Maybe<&2, R.Inst>},
    stop: {R.trie.at(R.Inst, prog, (cut + 1 : U32)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    end_mark: {R.trie.at(R.Inst, prog, Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    body: Leaf.Body(ms, n, prog, beg, cut, end)) -> Match(n, src, end):
  (+mid, (+pos, (+x, (held, (+rest, (_, trace)))))) = body
  +p = Decode.pc(mid)
  +save : {R.trie.at(R.Inst, prog, p) == Some{R.ISave{1}} : Maybe<&2, R.Inst>} = (
    %Equal.sym(U32, p, cut, pos) : {R.trie.at(R.Inst, prog, _) == Some{R.ISave{1}} : Maybe<&2, R.Inst>}
    close)
  next_mark : {R.trie.at(R.Inst, prog, (p + 1 : U32)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>} = (
    %Equal.sym(U32, p, cut, pos) : {R.trie.at(R.Inst, prog, (_ + 1 : U32)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}
    stop)
  finish(n, rest, prog, src, beg, mid, end, x, start, held, next_mark,
    Control.save(rest, 1, prog, mid, end, Leaf.first(rest, R.ISave{1}, prog, mid, end, {==}, save, end_mark, trace)))

def length(+n: R.Node) -> {W.length(Plain.insts(n)) == 3n+W.width(n) : Nat}:
  +tail : List<&2, R.Inst> = [R.ISave{1}, R.IMatch{}]
  %Equal.sym(Nat, W.length(R.emit(n, 1, tail)), Nat.add(W.width(n), 2n), W.emit(n, 1, tail)) : {1n+_ == 3n+W.width(n) : Nat}
  Target.length.sum(W.width(n))

def compiled.room(+n: R.Node, +limit: Nat, fit: N.le(W.length(Plain.insts(n)), limit)) -> A.Room(n, 1, limit):
  +live : N.le(3n+W.width(n), limit) = (%length(n) : N.le(_, limit); fit)
  N.lt_of_lt_of_le(1n+W.width(n), 3n+W.width(n), limit,
    N.lt_trans(1n+W.width(n), 2n+W.width(n), 3n+W.width(n), N.lt_succ_self(1n+W.width(n)), N.lt_succ_self(2n+W.width(n))), live)

def final.live(+n: R.Node, +limit: Nat, fit: N.le(W.length(Plain.insts(n)), limit)) -> N.lt(2n+W.width(n), limit):
  +live : N.le(3n+W.width(n), limit) = (%length(n) : N.le(_, limit); fit)
  N.lt_of_lt_of_le(2n+W.width(n), 3n+W.width(n), limit, N.lt_succ_self(2n+W.width(n)), live)

def invert.body(+n: R.Node, +src: F.Point, +beg: F.Point, +end: F.Point, +ms: List<&2, F.Move>, +limit: Nat,
    +cap: Inversion.Capacity<limit>, +fit: N.le(W.length(Plain.insts(n)), limit), +entry_pc: {Decode.pc(beg) == 1 : U32},
    quiet: {Control.cursor(beg) == Control.cursor(src) : P.At},
    +root: Win.Suffix(Plain.insts(n), Decode.pc(beg), R.emit(n, Decode.pc(beg), [R.ISave{1}, R.IMatch{}])),
    +mark: {R.trie.at(R.Inst, Entry.prog(n), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    path: F.Trace(ms, Entry.prog(n), beg, end)) -> Match(n, src, end):
  +xs = Plain.insts(n)
  +pc = Decode.pc(beg)
  +k = A.exit(n, pc)
  +high = Inversion.bound(limit, cap)
  +word = Trie.room(limit, high)
  +last : List<&2, R.Inst> = [R.ISave{1}, R.IMatch{}]
  +room : A.Room(n, pc, limit) = (%Equal.sym(U32, pc, 1, entry_pc) : A.Room(n, _, limit); compiled.room(n, limit, fit))
  +cut_eq = A.exit.nat(n, pc, limit, word, room)
  +mid_le = N.le_of_lt(Nat.add(U32.to_nat(pc), W.width(n)), limit, room)
  +mid_live : N.lt(U32.to_nat(k), limit) = (
    %Equal.sym(Nat, U32.to_nat(k), Nat.add(U32.to_nat(pc), W.width(n)), cut_eq) : N.lt(_, limit)
    room)
  +opening = Win.leave(xs, pc, n, last, limit, word, mid_le, root)
  +closing = Win.advance(xs, k, R.ISave{1}, [R.IMatch{}], limit, high, mid_live, opening)
  +close_op = Win.fetch(xs, k, R.ISave{1}, [R.IMatch{}], limit, high, fit, mid_live, opening)
  +last_eq : {U32.to_nat((k + 1 : U32)) == 2n+W.width(n) : Nat} = (
    %entry_pc : {U32.to_nat((k + 1 : U32)) == Nat.add(1n+U32.to_nat(_), W.width(n)) : Nat}
    %cut_eq : {U32.to_nat((k + 1 : U32)) == 1n+_ : Nat}
    Trie.next(k, limit, mid_live, high))
  last_live : N.lt(U32.to_nat((k + 1 : U32)), limit) = (
    %Equal.sym(Nat, U32.to_nat((k + 1 : U32)), 2n+W.width(n), last_eq) : N.lt(_, limit)
    final.live(n, limit, fit))
  +fuel = Leaf.count(ms)
  leave(n, ms, Entry.prog(n), src, beg, end, k, quiet, close_op,
    Win.fetch(xs, (k + 1 : U32), R.IMatch{}, Nil{}, limit, high, fit, last_live, closing), mark,
    Inversion.read(fuel, n, xs, end, last, limit, cap, fit, mark, beg, ms, N.le_refl(fuel), room, root, path))

def opened(+n: R.Node, +start: P.At, +init: List<&2, Maybe<&2, U32>>, +end: F.Point, +limit: Nat,
    +cap: Inversion.Capacity<limit>, +fit: N.le(W.length(Plain.insts(n)), limit), +zero_live: N.lt(0n, limit),
    +mark: {R.trie.at(R.Inst, Entry.prog(n), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    body: Entry.HasEntry(Entry.prog(n), start, init, end)) -> Match(n, F.Point{start, 0, init}, end):
  (+ms, path) = body
  +src : F.Point = F.Point{start, 0, init}
  +beg = Entry.opened(start, init)
  +at1 : {Decode.pc(beg) == 1 : U32} = Control.save.pc(0, src)
  suffix : Win.Suffix(Plain.insts(n), Decode.pc(beg), R.emit(n, Decode.pc(beg), [R.ISave{1}, R.IMatch{}])) = (
    %Equal.sym(U32, Decode.pc(beg), 1, at1) : Win.Suffix(Plain.insts(n), _, R.emit(n, _, [R.ISave{1}, R.IMatch{}]))
    Win.advance(Plain.insts(n), 0, R.ISave{0}, Entry.body(n), limit, Inversion.bound(limit, cap), zero_live, {==}))
  invert.body(n, src, beg, end, ms, limit, cap, fit, at1, Control.quiet.save(0, src), suffix, mark, path)

def walk(+world: Origin.Source, +n: R.Node, +end: F.Point, +init: List<&2, Maybe<&2, U32>>, +limit: Nat,
    +cap: Inversion.Capacity<limit>, +fit: N.le(W.length(Plain.insts(n)), limit),
    +mark: {R.trie.at(R.Inst, Entry.prog(n), Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    path: F.Walk(world, Entry.prog(n), init, end)) ->
    +Sigma<P.At, start => +Sigma<P.Root(world, start), _ => Match(n, F.Point{start, 0, init}, end)>>:
  (+start, (root, (+ms, trace))) = path
  +live = N.lt_of_lt_of_le(0n, W.length(Plain.insts(n)), limit, N.lt_succ_of_le(0n, W.length(Entry.body(n)), N.zero_le(W.length(Entry.body(n)))), fit)
  (start, (root, opened(n, start, init, end, limit, cap, fit, live, mark,
    Entry.enter(n, start, init, end, ms, limit, Inversion.bound(limit, cap), fit, live, mark, trace))))

def Accepted(+world: Origin.Source, +n: R.Node, +init: List<&2, Maybe<&2, U32>>, answer: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Data:
  match answer:
    case None{}:
      Unit
    case Some{+caps}:
      +Sigma<P.At, end => +Sigma<U32, pc => +Sigma<P.At, start => +Sigma<P.Root(world, start), _ =>
        Match(n, F.Point{start, 0, init}, F.Point{end, pc, caps})>>>>

def accepted(answer: Maybe<&2, List<&2, Maybe<&2, U32>>>, +world: Origin.Source, +n: R.Node, +init: List<&2, Maybe<&2, U32>>, +limit: Nat,
    cap: Inversion.Capacity<limit>, fit: N.le(W.length(Plain.insts(n)), limit), cert: F.Accepted(world, Entry.prog(n), init, answer)) ->
    Accepted(world, n, init, answer):
  match answer:
    case None{}:
      Unit{}
    case Some{caps}:
      (+end, (+pc, (mark, path))) = cert
      (end, (pc, walk(world, n, F.Point{end, pc, caps}, init, limit, cap, fit, mark, path)))

def canonical(+n: R.Node, +s: String, +init: List<&2, Maybe<&2, U32>>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +any: Bool,
    +limit: Nat, cap: Inversion.Capacity<limit>, fit: N.le(W.length(Plain.insts(n)), limit)) ->
    Accepted(Origin.Source{s, pos, prev}, n, init, Pike.plain.seed(s, Entry.prog(n), fuel, init, any, pos, prev)):
  +prog = Entry.prog(n)
  accepted(Pike.plain.seed(s, prog, fuel, init, any, pos, prev), Origin.Source{s, pos, prev}, n, init, limit, cap, fit,
    F.canonical(s, prog, init, fuel, pos, prev, any))
