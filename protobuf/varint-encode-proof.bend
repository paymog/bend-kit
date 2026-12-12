import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ./protobuf.bend as P

type Written is Data:
  Wrote{length: U32, tree: Tree.Tree<U32>}
  WriteFail{error: P.Error}

def bytes(n: U32, t: Tree.Tree<U32>) -> B.Bytes:
  B.Bytes{n, Tree.reify(U32, t)}

def view(r: Written) -> Result<&2, &1, P.Error, B.Bytes>:
  match r:
    case Wrote{n, t}:
      Done{bytes(n, t)}
    case WriteFail{e}:
      Fail{e}

def next(+n: U32, t: Tree.Tree<U32>, v: U32) -> Tree.Tree<U32>:
  Packed.poke(Packed.grow(n, t, U32.add(n, 1)), n, v)

def limit(+n: U32, cap: U32) -> Bool:
  U32.is_lt(n, U32.min(cap, 2147483647))

def byte_if(ok: Bool, +n: U32, t: Tree.Tree<U32>, v: U32) -> Written:
  match ok:
    case False{}:
      WriteFail{P.Limit{}}
    case True{}:
      Wrote{U32.add(n, 1), next(n, t, v)}

def byte_exact(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +v: U32) ->
    {P.byte.limit(ok, n, Tree.reify(U32, t), v) == view(byte_if(ok, n, t, v)) : Result<&2, &1, P.Error, B.Bytes>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +grown = Packed.grow(n, t, U32.add(n, 1))
      %Equal.sym(Array<U32>, B.grow(n, Tree.reify(U32, t), U32.add(n, 1)), Tree.reify(U32, grown), Hub.grow_bridge(n, t, U32.add(n, 1))) :
        {Done{B.Bytes{U32.add(n, 1), B.poke(_, n, v)}} == view(Wrote{U32.add(n, 1), Packed.poke(grown, n, v)}) : Result<&2, &1, P.Error, B.Bytes>}
      %Hub.poke(grown, n, v) :
        {Done{B.Bytes{U32.add(n, 1), _}} == view(Wrote{U32.add(n, 1), Packed.poke(grown, n, v)}) : Result<&2, &1, P.Error, B.Bytes>}
      {==}

def continuation(lo: U32) -> U32:
  U32.or(U32.and(lo, 127), 128)

def go(fuel: Nat, out: Written, done: Bool, w: P.Word64, +cap: U32) -> Written:
  match fuel out done:
    case _ WriteFail{e} _:
      WriteFail{e}
    case 0n Wrote{n, t} _:
      WriteFail{P.Malformed{}}
    case 1n+p Wrote{+n, t} True{}:
      P.Word64{h, l} = w
      byte_if(limit(n, cap), n, t, l)
    case 1n+p Wrote{+n, t} False{}:
      P.Word64{+h, +l} = w
      +rest = P.Word64.shr7(P.Word64{h, l})
      go(p, byte_if(limit(n, cap), n, t, continuation(l)), P.write_varint.done(rest), rest, cap)

def run(+fuel: Nat, +done: Bool, +w: P.Word64, r: Result<&2, &1, P.Error, B.Bytes>, cap: U32) -> Result<&2, &1, P.Error, B.Bytes>:
  do Result<&2, &1, P.Error, B.Bytes>:
    out : B.Bytes <- r
    P.write_varint.go(fuel, done, w, out, cap)

def fail(fuel: Nat, +done: Bool, +w: P.Word64, +e: P.Error, +cap: U32) ->
    {run(fuel, done, w, Fail{e}, cap) == view(go(fuel, WriteFail{e}, done, w, cap)) : Result<&2, &1, P.Error, B.Bytes>}:
  match fuel:
    case 0n:
      {==}
    case 1n+p:
      {==}
def step(+fuel: Nat, +done: Bool, +w: P.Word64, out: Written, +cap: U32,
    rec: @n: U32 -> @t: Tree.Tree<U32> ->
      {P.write_varint.go(fuel, done, w, bytes(n, t), cap) == view(go(fuel, Wrote{n, t}, done, w, cap)) : Result<&2, &1, P.Error, B.Bytes>}) ->
    {run(fuel, done, w, view(out), cap) == view(go(fuel, out, done, w, cap)) : Result<&2, &1, P.Error, B.Bytes>}:
  match out:
    case WriteFail{e}:
      fail(fuel, done, w, e, cap)
    case Wrote{n, t}:
      rec(n, t)

def exact(fuel: Nat, done: Bool, w: P.Word64, +n: U32, +t: Tree.Tree<U32>, +cap: U32) ->
    {P.write_varint.go(fuel, done, w, bytes(n, t), cap) == view(go(fuel, Wrote{n, t}, done, w, cap)) : Result<&2, &1, P.Error, B.Bytes>}:
  match fuel done:
    case 0n _:
      {==}
    case 1n+p True{}:
      P.Word64{h, l} = w
      byte_exact(limit(n, cap), n, t, l)
    case 1n+ +p False{}:
      P.Word64{+h, +l} = w
      +rest = P.Word64.shr7(P.Word64{h, l})
      +last = P.write_varint.done(rest)
      +b = continuation(l)
      %Equal.sym(Result<&2, &1, P.Error, B.Bytes>, P.byte(bytes(n, t), b, cap), view(byte_if(limit(n, cap), n, t, b)), byte_exact(limit(n, cap), n, t, b)) :
        {run(p, last, rest, _, cap) == view(go(p, byte_if(limit(n, cap), n, t, b), last, rest, cap)) : Result<&2, &1, P.Error, B.Bytes>}
      step(p, last, rest, byte_if(limit(n, cap), n, t, b), cap, i => a => exact(p, last, rest, i, a, cap))

