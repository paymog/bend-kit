import Base
import ./pure.bend as J
import ./cursor-proof.bend as C
import ./crc-proof.bend as CRC
import ./next-proof.bend as Next
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def state(+len: U32, +pos: U32, s: Next.Scan) -> Type:
  match s:
    case Next.Stop{_}:
      Unit
    case Next.Hit{+n, _}:
      N.le(Nat.add(12n, U32.to_nat(n)), Next.avail(len, pos))

def verdict_state(ok: Bool, +len: U32, +pos: U32, +n: U32, +p: Tree.Tree<U32>, h: N.le(Nat.add(12n, U32.to_nat(n)), Next.avail(len, pos))) ->
    state(len, pos, Next.verdict(ok, n, p)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      h

def whole_state(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +n: U32,
    e: {Nat.is_le(Nat.add(12n, U32.to_nat(n)), Next.avail(len, pos)) == ok : Bool}) ->
    state(len, pos, Next.whole(ok, t, pos, n)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      +p = Next.payload(t, pos, n)
      verdict_state(U32.is_eq(CRC.crc(n, p), Next.field(t, pos, 8)), len, pos, n, p, e)

def size_state(over: Bool, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +n: U32) -> state(len, pos, Next.size(over, len, t, pos, n)):
  match over:
    case True{}:
      Unit{}
    case False{}:
      whole_state(Nat.is_le(Nat.add(12n, U32.to_nat(n)), Next.avail(len, pos)), len, t, pos, n, {==})

def head_state(ok: Bool, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +n: U32) -> state(len, pos, Next.head(ok, max, len, t, pos, n)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      size_state(U32.is_gt(n, max), len, t, pos, n)

def start_state(both: Bool, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32) -> state(len, pos, Next.start(both, max, len, t, pos)):
  match both:
    case False{}:
      Unit{}
    case True{}:
      +n = Next.field(t, pos, 0)
      head_state(U32.is_eq(Next.field(t, pos, 4), U32.not(n)), max, len, t, pos, n)

def any_state(some: Bool, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32) -> state(len, pos, Next.any(some, max, len, t, pos)):
  match some:
    case False{}:
      Unit{}
    case True{}:
      start_state(Nat.is_le(8n, Next.avail(len, pos)), max, len, t, pos)

def scan_state(+max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32) -> state(len, pos, Next.scan(max, len, t, pos)):
  any_state(Nat.is_le(1n, Next.avail(len, pos)), max, len, t, pos)

def after_bound(+len: U32, +pos: U32, +n: U32, hp: N.le(U32.to_nat(pos), U32.to_nat(len)), h: N.le(Nat.add(12n, U32.to_nat(n)), Next.avail(len, pos))) ->
    N.le(U32.to_nat(Next.after(pos, n)), U32.to_nat(len)):
  +abs = C.within(len, pos, 12, n, hp, h)
  %Equal.sym(Nat, U32.to_nat(Next.after(pos, n)), Nat.add(Nat.add(U32.to_nat(pos), 12n), U32.to_nat(n)), C.skip_absolute(len, pos, 12, n, abs)) : N.le(_, U32.to_nat(len))
  abs

def packed(~A: Type, ~step: A -> Bytes.Bytes -> A, n: Nat, +s: Next.Scan, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, acc: A) -> J.Replay<A, J.Cur>:
  match n s:
    case _ Next.Stop{tail}:
      J.Replay{acc, tail, C.cur(len, t, pos)}
    case 0n Next.Hit{+k, p}:
      J.Replay{step(acc, Bytes.Bytes{k, Tree.reify(U32, p)}), J.Corrupt{"frame budget exhausted"}, C.cur(len, t, Next.after(pos, k))}
    case 1n+m Next.Hit{+k, p}:
      +j = Next.after(pos, k)
      packed(~A, ~step, m, Next.scan(max, len, t, j), max, len, t, j, step(acc, Bytes.Bytes{k, Tree.reify(U32, p)}))

def go(~A: Type, ~step: A -> Bytes.Bytes -> A, n: Nat, +max: U32, s: Next.Step(), acc: A) -> J.Replay<A, J.Cur>:
  J.replay.go(~Bytes.Bytes, ~J.Cur, ~A, ~J.cur.fits, ~J.cur.u32, ~J.cur.cut, ~J.cur.skip, ~J.cur.sum, ~step, n, max, s, acc)

def go_step(~A: Type, ~step: A -> Bytes.Bytes -> A, n: Nat, +s: Next.Scan, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, -acc: A,
    hp: N.le(U32.to_nat(pos), U32.to_nat(len)), hs: state(len, pos, s)) ->
    {packed(~A, ~step, n, s, max, len, t, pos, acc) == go(~A, ~step, n, max, Next.native(len, t, pos, s), acc) : J.Replay<A, J.Cur>}:
  match n s:
    case 0n Next.Stop{J.Clean{}}:
      {==}
    case 0n Next.Stop{J.Torn{}}:
      {==}
    case 0n Next.Stop{J.Corrupt{why}}:
      {==}
    case 0n Next.Hit{k, p}:
      {==}
    case 1n+m Next.Stop{J.Clean{}}:
      {==}
    case 1n+m Next.Stop{J.Torn{}}:
      {==}
    case 1n+m Next.Stop{J.Corrupt{why}}:
      {==}
    case 1n+ +m Next.Hit{+k, +p}:
      +j = Next.after(pos, k)
      -a = step(acc, Bytes.Bytes{k, Tree.reify(U32, p)})
      +b = after_bound(len, pos, k, hp, hs)
      +st = Next.scan(max, len, t, j)
      %Next.scan_step(max, len, t, j, b) : {packed(~A, ~step, m, st, max, len, t, j, a) == go(~A, ~step, m, max, _, a) : J.Replay<A, J.Cur>}
      go_step(~A, ~step, m, st, max, len, t, j, a, b, scan_state(max, len, t, j))

def replay_tree(~A: Type, ~step: A -> Bytes.Bytes -> A, +max: U32, +len: U32, +t: Tree.Tree<U32>, -acc: A) ->
    {packed(~A, ~step, J.fuel(len), Next.scan(max, len, t, 0), max, len, t, 0, acc) == J.replay.bytes(~A, ~step, max, Bytes.Bytes{len, Tree.reify(U32, t)}, acc) : J.Replay<A, J.Cur>}:
  +z = N.zero_le(U32.to_nat(len))
  +s = Next.scan(max, len, t, 0)
  %Next.scan_step(max, len, t, 0, z) : {packed(~A, ~step, J.fuel(len), s, max, len, t, 0, acc) == go(~A, ~step, J.fuel(len), max, _, acc) : J.Replay<A, J.Cur>}
  go_step(~A, ~step, J.fuel(len), s, max, len, t, 0, acc, z, scan_state(max, len, t, 0))
