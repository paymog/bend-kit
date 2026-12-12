import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ../lemmas/array.bend as Tree
import ./protobuf.bend as P
import ./cursor-proof.bend as C
import ./depth-proof.bend as D
import ./group-proof.bend as G
import ./state-view-proof.bend as V

def bounded(+d: Nat, r: Result<&2, &1, P.Error, List<&1, P.Field>>) -> Type:
  match r:
    case Fail{e}:
      Unit
    case Done{fs}:
      D.within(d, fs)

def check_eof(frames: List<&1, P.Frame>, +depth: Nat, +root: Nat, c: B.Cursor, fs: List<&1, P.Field>, +fuel: Nat,
    ch: G.chain(root, depth, frames), fit: D.within(depth, fs)) ->
    bounded(root, P.decode.go(1n+fuel, P.DecodeState{True{}, c, depth, frames, fs})):
  match frames:
    case Con{f, rest}:
      Unit{}
    case Nil{}:
      %Equal.sym(Nat, root, depth, ch) : D.within(_, List.reverse(&1, P.Field, fs))
      D.reversed(fs, depth, Nil{}, fit, G.nil(depth))

def resume_view(+fuel: Nat, +root: Nat, -s: P.DecodeState, +v: V.StateView,
    +eq: {V.state(v) == s : P.DecodeState}, h: G.safe(root, s),
    rec: @v: V.StateView -> G.safe(root, V.state(v)) -> bounded(root, P.decode.go(fuel, V.state(v)))) ->
    bounded(root, P.decode.go(fuel, s)):
  good : G.safe(root, V.state(v)) = (%Equal.sym(P.DecodeState, V.state(v), s, eq) : G.safe(root, _); h)
  %eq : bounded(root, P.decode.go(fuel, _))
  rec(v, good)

def resume_state(+fuel: Nat, +root: Nat, -s: P.DecodeState, h: G.safe(root, s), r: V.State(s),
    rec: @v: V.StateView -> G.safe(root, V.state(v)) -> bounded(root, P.decode.go(fuel, V.state(v)))) ->
    bounded(root, P.decode.go(fuel, s)):
  (v, eq) = r
  resume_view(fuel, root, s, v, eq, h, rec)

def run(fuel: Nat, r: Result<&2, &1, P.Error, P.DecodeState>) -> Result<&2, &1, P.Error, List<&1, P.Field>>:
  do Result<&2, &1, P.Error, List<&1, P.Field>>:
    next : P.DecodeState <- r
    P.decode.go(fuel, next)

def resume(r: Result<&2, &1, P.Error, P.DecodeState>, +fuel: Nat, +root: Nat, h: G.step_safe(root, r),
    rec: @v: V.StateView -> G.safe(root, V.state(v)) -> bounded(root, P.decode.go(fuel, V.state(v)))) ->
    bounded(root, run(fuel, r)):
  match r:
    case Fail{e}:
      Unit{}
    case Done{s}:
      resume_state(fuel, root, s, h, V.snapshot(s), rec)

def at(v: V.StateView, +fuel: Nat, +root: Nat, h: G.safe(root, V.state(v)),
    rec: @s: V.StateView -> G.safe(root, V.state(s)) -> bounded(root, P.decode.go(fuel, V.state(s)))) ->
    bounded(root, P.decode.go(1n+fuel, V.state(v))):
  match v:
    case V.FState{True{}, w, +d, stk, a}:
      (ch, fit) = h
      check_eof(V.frames(stk), d, root, C.cursor(w), V.reify(a), fuel, ch, fit)
    case V.FState{False{}, +w, +d, +stk, +a}:
      (ch, fit) = h
      resume(P.decode.step(C.cursor(w), d, V.frames(stk), V.reify(a)), fuel, root,
        G.step(P.read_varint32(C.cursor(w)), root, d, V.frames(stk), V.reify(a), ch, fit), rec)

def go(fuel: Nat, v: V.StateView, +root: Nat, h: G.safe(root, V.state(v))) -> bounded(root, P.decode.go(fuel, V.state(v))):
  match fuel:
    case 0n:
      Unit{}
    case 1n+ +p:
      at(v, p, root, h, s => hs => go(p, s, root, hs))

def start(+n: U32, +t: Tree.Tree<U32>, +depth: Nat) ->
    bounded(depth, P.decode.go(1n+U32.to_nat(n), P.decode.state(B.Cursor.new(B.Bytes{n, Tree.reify(U32, t)}), depth, Nil{}, Nil{}))):
  go(1n+U32.to_nat(n), V.FState{U32.is_ge(0, n), C.PbWindow{n, t, 0, 0, n}, depth, Nil{}, Nil{}}, depth, ({==}, G.nil(depth)))

def limit(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +d: Nat) -> bounded(d, P.decode.limit(ok, B.Bytes{n, Tree.reify(U32, t)}, n, d)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      start(n, t, d)

def input(+n: U32, -buf: Array<U32>, +cap: U32, +d: Nat, snap: Tree.Snapshot(U32, buf)) -> bounded(d, P.decode(B.Bytes{n, buf}, cap, d)):
  match snap:
    case Tuple{+t, Tuple{eq, original}}:
      %eq : bounded(d, P.decode(B.Bytes{n, _}, cap, d))
      limit(U32.is_le(n, U32.min(cap, 2147483647)), n, t, d)

def decode(b: B.Bytes, +cap: U32, +d: Nat) -> bounded(d, P.decode(b, cap, d)):
  B.Bytes{+n, buf} = b
  input(n, buf, cap, d, Tree.snapshot(U32, buf))

def accepted(-b: B.Bytes, +cap: U32, +d: Nat, -fs: List<&1, P.Field>,
    parsed: {P.decode(b, cap, d) == Done{fs} : Result<&2, &1, P.Error, List<&1, P.Field>>},
    depth: bounded(d, P.decode(b, cap, d))) -> D.within(d, fs):
  %parsed : bounded(d, _)
  depth
