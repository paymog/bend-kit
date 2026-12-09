import Base
import ./pure.bend as J
import ./cursor-proof.bend as C
import ./next-proof.bend as Next
import ./replay-tree-proof.bend as ReplayTree
import ./wire-step-proof.bend as Step
import ./wire-packed-proof.bend as PackedWire
import ./wire-scan-proof.bend as Scan
import ./wire-model.bend as W
import ./wire-proof.bend as Wire
import ./wire-body-proof.bend as Body
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as ListProof

type Observation<-A: Type> is Type:
  At{acc: A, tail: J.Tail, offset: Nat}

def bytes_observation(-A: Type, r: J.Replay<A, J.Cur>) -> Observation<A>:
  J.Replay{acc, tail, J.Cur{_, pos}} = r
  At{acc, tail, U32.to_nat(pos)}

def list_observation(-A: Type, len: Nat, r: J.Replay<A, Step.Octets()>) -> Observation<A>:
  J.Replay{acc, tail, rest} = r
  At{acc, tail, Nat.sub(len, W.len(rest))}

def byte_step(~A: Type, ~step: A -> Step.Octets() -> A, acc: A, b: Bytes.Bytes) -> A:
  step(acc, Wire.codes(Bytes.to_string(b)))

def model_go(~A: Type, ~step: A -> Step.Octets() -> A, n: Nat, max: U32, s: Step.Step(), a: A) -> J.Replay<A, Step.Octets()>:
  J.replay.go(~Step.Octets(), ~Step.Octets(), ~A, ~J.list.fits, ~J.list.u32, ~J.list.cut, ~J.list.skip, ~J.list.sum, ~step, n, max, s, a)

def offset(+l: Nat, +p: Nat, +r: Nat, e: {r == Nat.sub(l, p) : Nat}, h: N.le(p, l)) -> {p == Nat.sub(l, r) : Nat}:
  %Equal.sym(Nat, r, Nat.sub(l, p), e) : {p == Nat.sub(l, _) : Nat}
  %N.add_sub_of_le(p, l, h) : {p == Nat.sub(_, Nat.sub(l, p)) : Nat}
  Equal.sym(Nat, Nat.sub(Nat.add(p, Nat.sub(l, p)), Nat.sub(l, p)), p, N.add_sub_cancel(p, Nat.sub(l, p)))

def stop(~A: Type, +len: U32, +pos: U32, +raw: Step.Octets(), +fuel: Nat, +tail: J.Tail, -acc: A,
    e: {W.len(raw) == Next.avail(len, pos) : Nat}, h: N.le(U32.to_nat(pos), U32.to_nat(len))) ->
    {At{acc, tail, U32.to_nat(pos)} == list_observation(A, U32.to_nat(len), J.Replay{acc, tail, W.lift(fuel, raw)}) : Observation<A>}:
  +l = U32.to_nat(len)
  +p = U32.to_nat(pos)
  +r = W.len(W.lift(fuel, raw))
  Equal.cong(Nat, Observation<A>, j => At{acc, tail, j}, p, Nat.sub(l, r),
    offset(l, p, r, Equal.trans(Nat, r, W.len(raw), Next.avail(len, pos), Wire.lift_length(fuel, raw), e), h))

def skip(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +size: U32, hp: N.le(U32.to_nat(pos), U32.to_nat(len)),
    h: N.le(Nat.add(12n, U32.to_nat(size)), Next.avail(len, pos))) ->
    {PackedWire.suffix(len, t, Next.after(pos, size)) == Scan.skipped(PackedWire.suffix(len, t, pos), size) : Step.Octets()}:
  +p = U32.to_nat(pos)
  +k = U32.to_nat(size)
  +xs = PackedWire.data(len, t)
  +r = Next.after(pos, size)
  %Equal.sym(Step.Octets(), Scan.skipped(PackedWire.suffix(len, t, pos), size), W.drop(xs, Nat.add(p, Nat.add(12n, k))), Body.drop_add(p, Nat.add(12n, k), xs)) : {PackedWire.suffix(len, t, r) == _ : Step.Octets()}
  %N.add_assoc(p, 12n, k) : {PackedWire.suffix(len, t, r) == W.drop(xs, _) : Step.Octets()}
  %C.skip_absolute(len, pos, 12, size, C.within(len, pos, 12, size, hp, h)) : {PackedWire.suffix(len, t, r) == W.drop(xs, _) : Step.Octets()}
  {==}

def exhausted(~A: Type, +len: U32, +pos: U32, +rest: Step.Octets(), -acc: A,
    e: {W.len(rest) == Next.avail(len, pos) : Nat}, h: N.le(U32.to_nat(pos), U32.to_nat(len))) ->
    {At{acc, J.Corrupt{"frame budget exhausted"}, U32.to_nat(pos)} == list_observation(A, U32.to_nat(len), J.Replay{acc, J.Corrupt{"frame budget exhausted"}, rest}) : Observation<A>}:
  Equal.cong(Nat, Observation<A>, j => At{acc, J.Corrupt{"frame budget exhausted"}, j}, U32.to_nat(pos), Nat.sub(U32.to_nat(len), W.len(rest)),
    offset(U32.to_nat(len), U32.to_nat(pos), W.len(rest), e, h))

def step_text(~A: Type, ~step: A -> Step.Octets() -> A, -left: A -> Observation<A>, -right: A -> Observation<A>, -acc: A,
    +a: String, +b: String, eq: {a == b : String},
    same: {left(step(acc, Wire.codes(b))) == right(step(acc, Wire.codes(b))) : Observation<A>}) ->
    {left(step(acc, Wire.codes(a))) == right(step(acc, Wire.codes(b))) : Observation<A>}:
  %Equal.sym(String, a, b, eq) : {left(step(acc, Wire.codes(_))) == right(step(acc, Wire.codes(b))) : Observation<A>}
  same

def exhausted_rest(~A: Type, +len: U32, +pos: U32, +r: Step.Octets(), +s: Step.Octets(), -acc: A,
    er: {r == s : Step.Octets()}, e: {W.len(r) == Next.avail(len, pos) : Nat}, h: N.le(U32.to_nat(pos), U32.to_nat(len))) ->
    {At{acc, J.Corrupt{"frame budget exhausted"}, U32.to_nat(pos)} == list_observation(A, U32.to_nat(len), J.Replay{acc, J.Corrupt{"frame budget exhausted"}, s}) : Observation<A>}:
  %er : {At{acc, J.Corrupt{"frame budget exhausted"}, U32.to_nat(pos)} == list_observation(A, U32.to_nat(len), J.Replay{acc, J.Corrupt{"frame budget exhausted"}, _}) : Observation<A>}
  exhausted(~A, len, pos, r, acc, e, h)

def continue_at(~A: Type, ~step: A -> Step.Octets() -> A, +n: Nat, +max: U32, +len: Nat, +r: Step.Octets(), +s: Step.Octets(),
    -st: Step.Step(), -acc: A, -obs: Observation<A>, er: {r == s : Step.Octets()}, es: {st == J.list.next(max, W.lift(n, r)) : Step.Step()},
    ih: {obs == list_observation(A, len, model_go(~A, ~step, n, max, st, acc)) : Observation<A>}) ->
    {obs == list_observation(A, len, J.list.replay(~A, ~step, n, max, W.lift(n, s), acc)) : Observation<A>}:
  %er : {obs == list_observation(A, len, J.list.replay(~A, ~step, n, max, W.lift(n, _), acc)) : Observation<A>}
  %es : {obs == list_observation(A, len, model_go(~A, ~step, n, max, _, acc)) : Observation<A>}
  ih

def hit_end(~A: Type, ~step: A -> Step.Octets() -> A, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +k: U32, +p: Tree.Tree<U32>, -acc: A,
    hc: PackedWire.Canon(len, t), +limit: Nat, hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n)),
    +hp: N.le(U32.to_nat(pos), U32.to_nat(len)), +h: N.le(Nat.add(12n, U32.to_nat(k)), Next.avail(len, pos))) ->
    {At{byte_step(~A, ~step, acc, Bytes.Bytes{k, Tree.reify(U32, p)}), J.Corrupt{"frame budget exhausted"}, U32.to_nat(Next.after(pos, k))} ==
     list_observation(A, U32.to_nat(len), J.Replay{step(acc, PackedWire.data(k, p)), J.Corrupt{"frame budget exhausted"}, Scan.skipped(PackedWire.suffix(len, t, pos), k)}) : Observation<A>}:
  +j = Next.after(pos, k)
  +rest = PackedWire.suffix(len, t, j)
  +tail = Scan.skipped(PackedWire.suffix(len, t, pos), k)
  +s1 = Bytes.to_string(Bytes.Bytes{k, Tree.reify(U32, p)})
  +s2 = Packed.to_string(k, p)
  -a = step(acc, Wire.codes(s2))
  step_text(~A, ~step, v => At{v, J.Corrupt{"frame budget exhausted"}, U32.to_nat(j)},
    v => list_observation(A, U32.to_nat(len), J.Replay{v, J.Corrupt{"frame budget exhausted"}, tail}), acc, s1, s2, Hub.to_string.tree(k, p),
    exhausted_rest(~A, len, j, rest, tail, a, skip(len, t, pos, k, hp, h), Scan.room(len, t, j, hc, limit, hn, hu), ReplayTree.after_bound(len, pos, k, hp, h)))

def refinement(~A: Type, ~step: A -> Step.Octets() -> A, +fuel: Nat, +s: Next.Scan, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, -acc: A) -> Type:
  {bytes_observation(A, ReplayTree.packed(~A, ~byte_step(~A, ~step), fuel, s, max, len, t, pos, acc)) ==
   list_observation(A, U32.to_nat(len), model_go(~A, ~step, fuel, max, Scan.view(s, fuel, PackedWire.suffix(len, t, pos)), acc)) : Observation<A>}

def resume(~A: Type, ~step: A -> Step.Octets() -> A, +m: Nat, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +k: U32, +p: Tree.Tree<U32>, -acc: A,
    er: {PackedWire.suffix(len, t, Next.after(pos, k)) == Scan.skipped(PackedWire.suffix(len, t, pos), k) : Step.Octets()},
    es: {Scan.view(Next.scan(max, len, t, Next.after(pos, k)), m, PackedWire.suffix(len, t, Next.after(pos, k))) ==
         J.list.next(max, W.lift(m, PackedWire.suffix(len, t, Next.after(pos, k)))) : Step.Step()},
    ih: refinement(~A, ~step, m, Next.scan(max, len, t, Next.after(pos, k)), max, len, t, Next.after(pos, k), step(acc, PackedWire.data(k, p)))) ->
    refinement(~A, ~step, 1n+m, Next.Hit{k, p}, max, len, t, pos, acc):
  +j = Next.after(pos, k)
  +sn = Next.scan(max, len, t, j)
  +s1 = Bytes.to_string(Bytes.Bytes{k, Tree.reify(U32, p)})
  +s2 = Packed.to_string(k, p)
  +r = PackedWire.suffix(len, t, j)
  +tail = Scan.skipped(PackedWire.suffix(len, t, pos), k)
  -a = step(acc, Wire.codes(s2))
  -obs = bytes_observation(A, ReplayTree.packed(~A, ~byte_step(~A, ~step), m, sn, max, len, t, j, a))
  step_text(~A, ~step,
    v => bytes_observation(A, ReplayTree.packed(~A, ~byte_step(~A, ~step), m, sn, max, len, t, j, v)),
    v => list_observation(A, U32.to_nat(len), J.list.replay(~A, ~step, m, max, W.lift(m, tail), v)),
    acc, s1, s2, Hub.to_string.tree(k, p),
    continue_at(~A, ~step, m, max, U32.to_nat(len), r, tail, Scan.view(sn, m, r), a, obs, er, es, ih))

def loop(~A: Type, ~step: A -> Step.Octets() -> A, fuel: Nat, +s: Next.Scan, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, -acc: A,
    +hc: PackedWire.Canon(len, t), +limit: Nat, +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    +hp: N.le(U32.to_nat(pos), U32.to_nat(len)), hs: ReplayTree.state(len, pos, s)) ->
    refinement(~A, ~step, fuel, s, max, len, t, pos, acc):
  match fuel s:
    case 0n Next.Stop{J.Clean{}}:
      stop(~A, len, pos, PackedWire.suffix(len, t, pos), 0n, J.Clean{}, acc, Scan.room(len, t, pos, hc, limit, hn, hu), hp)
    case 0n Next.Stop{J.Torn{}}:
      stop(~A, len, pos, PackedWire.suffix(len, t, pos), 0n, J.Torn{}, acc, Scan.room(len, t, pos, hc, limit, hn, hu), hp)
    case 0n Next.Stop{J.Corrupt{+why}}:
      stop(~A, len, pos, PackedWire.suffix(len, t, pos), 0n, J.Corrupt{why}, acc, Scan.room(len, t, pos, hc, limit, hn, hu), hp)
    case 1n+m Next.Stop{J.Clean{}}:
      stop(~A, len, pos, PackedWire.suffix(len, t, pos), 1n+m, J.Clean{}, acc, Scan.room(len, t, pos, hc, limit, hn, hu), hp)
    case 1n+m Next.Stop{J.Torn{}}:
      stop(~A, len, pos, PackedWire.suffix(len, t, pos), 1n+m, J.Torn{}, acc, Scan.room(len, t, pos, hc, limit, hn, hu), hp)
    case 1n+m Next.Stop{J.Corrupt{+why}}:
      stop(~A, len, pos, PackedWire.suffix(len, t, pos), 1n+m, J.Corrupt{why}, acc, Scan.room(len, t, pos, hc, limit, hn, hu), hp)
    case 0n Next.Hit{+k, +p}:
      hit_end(~A, ~step, len, t, pos, k, p, acc, hc, limit, hn, hu, hp, hs)
    case 1n+ +m Next.Hit{+k, +p}:
      +h : N.le(Nat.add(12n, U32.to_nat(k)), Next.avail(len, pos)) = hs
      +j = Next.after(pos, k)
      +b = ReplayTree.after_bound(len, pos, k, hp, h)
      +sn = Next.scan(max, len, t, j)
      resume(~A, ~step, m, max, len, t, pos, k, p, acc,
        skip(len, t, pos, k, hp, h), Scan.scan(m, max, len, t, j, hc, limit, hn, hu, b),
        loop(~A, ~step, m, sn, max, len, t, j, step(acc, PackedWire.data(k, p)), hc, limit, hn, hu, b, ReplayTree.scan_state(max, len, t, j)))

def replay(~A: Type, ~step: A -> Step.Octets() -> A, +max: U32, +len: U32, +t: Tree.Tree<U32>, -acc: A,
    +hc: PackedWire.Canon(len, t), +limit: Nat, +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {bytes_observation(A, J.replay.bytes(~A, ~byte_step(~A, ~step), max, Bytes.Bytes{len, Tree.reify(U32, t)}, acc)) ==
     list_observation(A, U32.to_nat(len), J.list.replay(~A, ~step, J.fuel(len), max, W.lift(J.fuel(len), Wire.codes(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}))), acc)) : Observation<A>}:
  +n = J.fuel(len)
  +s = Next.scan(max, len, t, 0)
  +z = N.zero_le(U32.to_nat(len))
  %ReplayTree.replay_tree(~A, ~byte_step(~A, ~step), max, len, t, acc) : {bytes_observation(A, _) == list_observation(A, U32.to_nat(len), J.list.replay(~A, ~step, n, max, W.lift(n, Wire.codes(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}))), acc)) : Observation<A>}
  %Equal.sym(String, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), Packed.to_string(len, t), Hub.to_string.tree(len, t)) : {bytes_observation(A, ReplayTree.packed(~A, ~byte_step(~A, ~step), n, s, max, len, t, 0, acc)) == list_observation(A, U32.to_nat(len), J.list.replay(~A, ~step, n, max, W.lift(n, Wire.codes(_)), acc)) : Observation<A>}
  %ListProof.drop_zero(&2, U32, PackedWire.data(len, t)) : {bytes_observation(A, ReplayTree.packed(~A, ~byte_step(~A, ~step), n, s, max, len, t, 0, acc)) == list_observation(A, U32.to_nat(len), J.list.replay(~A, ~step, n, max, W.lift(n, _), acc)) : Observation<A>}
  %Scan.scan(n, max, len, t, 0, hc, limit, hn, hu, z) : {bytes_observation(A, ReplayTree.packed(~A, ~byte_step(~A, ~step), n, s, max, len, t, 0, acc)) == list_observation(A, U32.to_nat(len), model_go(~A, ~step, n, max, _, acc)) : Observation<A>}
  loop(~A, ~step, n, s, max, len, t, 0, acc, hc, limit, hn, hu, z, ReplayTree.scan_state(max, len, t, 0))

def agrees(~A: Type, ~step: A -> Step.Octets() -> A, +max: U32, +len: U32, -buf: Array<U32>, -acc: A) -> Type:
  {bytes_observation(A, J.replay.bytes(~A, ~byte_step(~A, ~step), max, Bytes.Bytes{len, buf}, acc)) ==
   list_observation(A, U32.to_nat(len), J.list.replay(~A, ~step, J.fuel(len), max, W.lift(J.fuel(len), Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf}))), acc)) : Observation<A>}

def snapshot(~A: Type, ~step: A -> Step.Octets() -> A, +max: U32, +len: U32, -buf: Array<U32>, -acc: A,
    hc: {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool}, +limit: Nat,
    hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n)), snap: Tree.Snapshot(U32, buf)) ->
    agrees(~A, ~step, max, len, buf, acc):
  match snap:
    case Tuple{+t, Tuple{+e, u}}:
      +valid : PackedWire.Canon(len, t) = (
        %Equal.sym(Array<U32>, Tree.reify(U32, t), buf, e) : {Local.canonical(Local.Bytes{len, _}) == True{} : Bool}
        hc)
      %e : agrees(~A, ~step, max, len, _, acc)
      replay(~A, ~step, max, len, t, acc, valid, limit, hn, hu)
