import Base
import ./pure.bend as J
import bend-kit-journal@0.4.0.3/pure.bend as Hub
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-hash@0.3.2.4/hash.bend as Hash
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ./cursor-proof.bend as C
import ./next-proof.bend as Next
import ./replay-tree-proof.bend as ReplayTree
import ./wire-replay-proof.bend as Replay
import ./wire-prefix-model.bend as Prefix
import ./wire-proof.bend as Wire
import ./wire-model.bend as W

# Keep the local journal proof tied to the current sources; transport its
# observations separately for consumers of the published implementation.
def frame.of(+len: U32, r: Bytes.Bytes & U32) -> {Hub.frame.of(len, r) == J.frame.of(len, r) : Bytes.Bytes}:
  match r:
    case (p, sum):
      {==}

def frame(b: Bytes.Bytes) -> {Hub.frame(b) == J.frame(b) : Bytes.Bytes}:
  match b:
    case Bytes.Bytes{+len, buf}:
      frame.of(len, Hash.crc32(Bytes.Bytes{len, buf}))

def written(rs: List<&1, Bytes.Bytes>) -> Prefix.Octets():
  match rs:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      W.cat(Wire.codes(Bytes.to_string(Hub.frame(p))), written(rest))

def written.cons(-p: Bytes.Bytes, -rest: List<&1, Bytes.Bytes>, e: {Hub.frame(p) == J.frame(p) : Bytes.Bytes},
    ih: {written(rest) == Prefix.written(rest) : Prefix.Octets()}) ->
    {written(Con{p, rest}) == Prefix.written(Con{p, rest}) : Prefix.Octets()}:
  %e : {W.cat(Wire.codes(Bytes.to_string(Hub.frame(p))), written(rest)) == W.cat(Wire.codes(Bytes.to_string(_)), Prefix.written(rest)) : Prefix.Octets()}
  %ih : {W.cat(Wire.codes(Bytes.to_string(Hub.frame(p))), written(rest)) == W.cat(Wire.codes(Bytes.to_string(Hub.frame(p))), _) : Prefix.Octets()}
  {==}

def written.same(rs: List<&1, Bytes.Bytes>) -> {written(rs) == Prefix.written(rs) : Prefix.Octets()}:
  match rs:
    case Nil{}:
      {==}
    case Con{p, rest}:
      written.cons(p, rest, frame(p), written.same(rest))

def cursor(c: J.Cur) -> Hub.Cur:
  J.Cur{b, pos} = c
  Hub.Cur{b, pos}

def tail(t: Hub.Tail) -> J.Tail:
  match t:
    case Hub.Clean{}:
      J.Clean{}
    case Hub.Torn{}:
      J.Torn{}
    case Hub.Corrupt{why}:
      J.Corrupt{why}

def observation(-A: Type, r: Hub.Replay<A, Hub.Cur>) -> Replay.Observation<A>:
  Hub.Replay{acc, t, Hub.Cur{_, pos}} = r
  Replay.At{acc, tail(t), U32.to_nat(pos)}

def step(s: Next.Step()) -> Hub.Step<Bytes.Bytes, Hub.Cur>:
  match s:
    case J.End{c}:
      Hub.End{cursor(c)}
    case J.Short{c}:
      Hub.Short{cursor(c)}
    case J.Bad{why, c}:
      Hub.Bad{why, cursor(c)}
    case J.Got{p, c}:
      Hub.Got{p, cursor(c)}

def next(~A: Type, ~fold: A -> Bytes.Bytes -> A, n: Nat, +max: U32, c: Hub.Cur, acc: A) -> Hub.Replay<A, Hub.Cur>:
  Hub.replay(~Bytes.Bytes, ~Hub.Cur, ~A, ~Hub.cur.fits, ~Hub.cur.u32, ~Hub.cur.cut, ~Hub.cur.skip, ~Hub.cur.sum, ~fold, n, max, c, acc)

def go(~A: Type, ~fold: A -> Bytes.Bytes -> A, n: Nat, +max: U32, s: Hub.Step<Bytes.Bytes, Hub.Cur>, acc: A) -> Hub.Replay<A, Hub.Cur>:
  Hub.replay.go(~Bytes.Bytes, ~Hub.Cur, ~A, ~Hub.cur.fits, ~Hub.cur.u32, ~Hub.cur.cut, ~Hub.cur.skip, ~Hub.cur.sum, ~fold, n, max, s, acc)

def verdict(ok: Bool, +n: U32, b: Bytes.Bytes, +pos: U32, p: Bytes.Bytes) ->
    {Hub.next.verdict(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.skip, ok, n, Hub.Cur{b, pos}, p) ==
     step(J.next.verdict(~Bytes.Bytes, ~J.Cur, ~J.cur.skip, ok, n, J.Cur{b, pos}, p)) : Hub.Step<Bytes.Bytes, Hub.Cur>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def summed(+n: U32, +want: U32, b: Bytes.Bytes, +pos: U32, r: Bytes.Bytes & U32) ->
    {Hub.next.summed(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.skip, want, n, Hub.Cur{b, pos}, r) ==
     step(Next.next.summed(n, want, J.Cur{b, pos}, r)) : Hub.Step<Bytes.Bytes, Hub.Cur>}:
  match r:
    case (p, +got):
      verdict(U32.is_eq(got, want), n, b, pos, p)

def cut(+n: U32, +want: U32, +pos: U32, r: Bytes.Bytes & Bytes.Bytes) ->
    {Hub.next.cut(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.skip, ~Hub.cur.sum, want, n, Hub.cur.cut.fin(pos, r)) ==
     step(Next.next.cut(n, want, J.cur.cut.fin(pos, r))) : Hub.Step<Bytes.Bytes, Hub.Cur>}:
  match r:
    case (b, p):
      summed(n, want, b, pos, Hash.crc32(p))

def want(+n: U32, +pos: U32, r: Bytes.Bytes & Maybe<&2, U32>) ->
    {Hub.next.want(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.cut, ~Hub.cur.skip, ~Hub.cur.sum, n, Hub.cur.u32.fin(pos, r)) ==
     step(Next.next.want(n, J.cur.u32.fin(pos, r))) : Hub.Step<Bytes.Bytes, Hub.Cur>}:
  match r:
    case (b, +m):
      match m:
        case None{}:
          cut(n, 0, pos, Bytes.slice(b, U32.add(pos, 12), n))
        case Some{w}:
          cut(n, w, pos, Bytes.slice(b, U32.add(pos, 12), n))

def body(ok: Bool, +n: U32, b: Bytes.Bytes, +pos: U32) ->
    {Hub.next.body(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.u32, ~Hub.cur.cut, ~Hub.cur.skip, ~Hub.cur.sum, n, (Hub.Cur{b, pos}, ok)) ==
     step(Next.next.body(ok, n, J.Cur{b, pos})) : Hub.Step<Bytes.Bytes, Hub.Cur>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      want(n, pos, Bytes.get.u32le(b, U32.add(pos, 8)))

def size(over: Bool, +n: U32, +len: U32, buf: Array<U32>, +pos: U32) ->
    {Hub.next.size(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.fits, ~Hub.cur.u32, ~Hub.cur.cut, ~Hub.cur.skip, ~Hub.cur.sum, over, n, Hub.Cur{Bytes.Bytes{len, buf}, pos}) ==
     step(Next.next.size(over, n, J.Cur{Bytes.Bytes{len, buf}, pos})) : Hub.Step<Bytes.Bytes, Hub.Cur>}:
  match over:
    case True{}:
      {==}
    case False{}:
      body(Bytes.fits(U32.sub(len, pos), 12, n), n, Bytes.Bytes{len, buf}, pos)

def head(ok: Bool, +max: U32, +n: U32, b: Bytes.Bytes, +pos: U32) ->
    {Hub.next.head(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.fits, ~Hub.cur.u32, ~Hub.cur.cut, ~Hub.cur.skip, ~Hub.cur.sum, ok, max, n, Hub.Cur{b, pos}) ==
     step(Next.next.head(ok, max, n, J.Cur{b, pos})) : Hub.Step<Bytes.Bytes, Hub.Cur>}:
  match ok b:
    case False{} Bytes.Bytes{len, buf}:
      {==}
    case True{} Bytes.Bytes{+len, buf}:
      size(U32.is_gt(n, max), n, len, buf, pos)

def lenx(+max: U32, +n: U32, +pos: U32, r: Bytes.Bytes & Maybe<&2, U32>) ->
    {Hub.next.lenx(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.fits, ~Hub.cur.u32, ~Hub.cur.cut, ~Hub.cur.skip, ~Hub.cur.sum, max, n, Hub.cur.u32.fin(pos, r)) ==
     step(Next.next.lenx(max, n, J.cur.u32.fin(pos, r))) : Hub.Step<Bytes.Bytes, Hub.Cur>}:
  match r:
    case (b, +m):
      match m:
        case None{}:
          head(U32.is_eq(0, U32.not(n)), max, n, b, pos)
        case Some{w}:
          head(U32.is_eq(w, U32.not(n)), max, n, b, pos)

def len(+max: U32, +pos: U32, r: Bytes.Bytes & Maybe<&2, U32>) ->
    {Hub.next.len(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.fits, ~Hub.cur.u32, ~Hub.cur.cut, ~Hub.cur.skip, ~Hub.cur.sum, max, Hub.cur.u32.fin(pos, r)) ==
     step(Next.next.len(max, J.cur.u32.fin(pos, r))) : Hub.Step<Bytes.Bytes, Hub.Cur>}:
  match r:
    case (b, m):
      match m:
        case None{}:
          lenx(max, 0, pos, Bytes.get.u32le(b, U32.add(pos, 4)))
        case Some{w}:
          lenx(max, w, pos, Bytes.get.u32le(b, U32.add(pos, 4)))

def start(both: Bool, +max: U32, b: Bytes.Bytes, +pos: U32) ->
    {Hub.next.start(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.fits, ~Hub.cur.u32, ~Hub.cur.cut, ~Hub.cur.skip, ~Hub.cur.sum, max, (Hub.Cur{b, pos}, both)) ==
     step(Next.next.start(max, (J.Cur{b, pos}, both))) : Hub.Step<Bytes.Bytes, Hub.Cur>}:
  match both:
    case False{}:
      {==}
    case True{}:
      len(max, pos, Bytes.get.u32le(b, U32.add(pos, 0)))

def any(some: Bool, +max: U32, +len: U32, buf: Array<U32>, +pos: U32) ->
    {Hub.next.any(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.fits, ~Hub.cur.u32, ~Hub.cur.cut, ~Hub.cur.skip, ~Hub.cur.sum, max, (Hub.Cur{Bytes.Bytes{len, buf}, pos}, some)) ==
     step(Next.next.any(max, (J.Cur{Bytes.Bytes{len, buf}, pos}, some))) : Hub.Step<Bytes.Bytes, Hub.Cur>}:
  match some:
    case False{}:
      {==}
    case True{}:
      start(Bytes.fits(U32.sub(len, pos), 0, 8), max, Bytes.Bytes{len, buf}, pos)

def scan(+max: U32, +len: U32, buf: Array<U32>, +pos: U32) ->
    {Hub.next(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.fits, ~Hub.cur.u32, ~Hub.cur.cut, ~Hub.cur.skip, ~Hub.cur.sum, max, Hub.Cur{Bytes.Bytes{len, buf}, pos}) ==
     step(Next.next(max, J.Cur{Bytes.Bytes{len, buf}, pos})) : Hub.Step<Bytes.Bytes, Hub.Cur>}:
  any(Bytes.fits(U32.sub(len, pos), 0, 1), max, len, buf, pos)

def at(~A: Type, ~fold: A -> Bytes.Bytes -> A, n: Nat, +max: U32, -b: Bytes.Bytes, +pos: U32, -acc: A) -> Type:
  {observation(A, next(~A, ~fold, n, max, Hub.Cur{b, pos}, acc)) ==
   Replay.bytes_observation(A, J.replay(~Bytes.Bytes, ~J.Cur, ~A, ~J.cur.fits, ~J.cur.u32, ~J.cur.cut, ~J.cur.skip, ~J.cur.sum, ~fold, n, max, J.Cur{b, pos}, acc)) :
   Replay.Observation<A>}

def at.snapshot(~A: Type, ~fold: A -> Bytes.Bytes -> A, +n: Nat, +max: U32, +len: U32, -buf: Array<U32>, +pos: U32, -acc: A,
    snap: Tree.Snapshot(U32, buf), ih: @+t: Tree.Tree<U32> ->
      {observation(A, go(~A, ~fold, n, max, step(Next.next(max, C.cur(len, t, pos))), acc)) ==
       Replay.bytes_observation(A, ReplayTree.go(~A, ~fold, n, max, Next.next(max, C.cur(len, t, pos)), acc)) : Replay.Observation<A>}) ->
    at(~A, ~fold, n, max, Bytes.Bytes{len, buf}, pos, acc):
  match snap:
    case Tuple{+t, Tuple{+e, _}}:
      -b : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
      %e : at(~A, ~fold, n, max, Bytes.Bytes{len, _}, pos, acc)
      %Equal.sym(Hub.Step<Bytes.Bytes, Hub.Cur>,
        Hub.next(~Bytes.Bytes, ~Hub.Cur, ~Hub.cur.fits, ~Hub.cur.u32, ~Hub.cur.cut, ~Hub.cur.skip, ~Hub.cur.sum, max, Hub.Cur{b, pos}),
        step(Next.next(max, J.Cur{b, pos})), scan(max, len, Tree.reify(U32, t), pos)) :
        {observation(A, go(~A, ~fold, n, max, _, acc)) ==
         Replay.bytes_observation(A, ReplayTree.go(~A, ~fold, n, max, Next.next(max, J.Cur{b, pos}), acc)) : Replay.Observation<A>}
      ih(t)

def observations(~A: Type, ~fold: A -> Bytes.Bytes -> A, n: Nat, +max: U32, s: Next.Step(), acc: A) ->
    {observation(A, go(~A, ~fold, n, max, step(s), acc)) ==
     Replay.bytes_observation(A, ReplayTree.go(~A, ~fold, n, max, s, acc)) : Replay.Observation<A>}:
  match n s:
    case 0n J.End{J.Cur{b, +pos}}:
      {==}
    case 0n J.Short{J.Cur{b, +pos}}:
      {==}
    case 0n J.Bad{why, J.Cur{b, +pos}}:
      {==}
    case 1n+ +m J.End{J.Cur{b, +pos}}:
      {==}
    case 1n+ +m J.Short{J.Cur{b, +pos}}:
      {==}
    case 1n+ +m J.Bad{why, J.Cur{b, +pos}}:
      {==}
    case 0n J.Got{p, J.Cur{b, +pos}}:
      {==}
    case 1n+ +m J.Got{p, J.Cur{Bytes.Bytes{+len, buf}, +pos}}:
      a = fold(acc, p)
      at.snapshot(~A, ~fold, m, max, len, buf, pos, a, Tree.snapshot(U32, buf),
        +t => observations(~A, ~fold, m, max, Next.next(max, C.cur(len, t, pos)), a))

def replay(~A: Type, ~fold: A -> Bytes.Bytes -> A, +max: U32, b: Bytes.Bytes, acc: A) ->
    {observation(A, Hub.replay.bytes(~A, ~fold, max, b, acc)) ==
     Replay.bytes_observation(A, J.replay.bytes(~A, ~fold, max, b, acc)) : Replay.Observation<A>}:
  match b:
    case Bytes.Bytes{+len, buf}:
      at.snapshot(~A, ~fold, J.fuel(len), max, len, buf, 0, acc, Tree.snapshot(U32, buf),
        +t => observations(~A, ~fold, J.fuel(len), max, Next.next(max, C.cur(len, t, 0)), acc))
