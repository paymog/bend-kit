import Base
import ./pure.bend as J
import ./wire-model.bend as W
import ./wire-proof.bend as Wire
import ./wire-frame-proof.bend as Frame
import ./wire-packed-proof.bend as PackedWire
import ./wire-prefix-model.bend as P
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Snapshot the hub Bytes representation so the writer and replay proofs can
# inspect the same affine list without copying an Array.
def Trees() -> Data:
  List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>

def reify(rs: Trees()) -> List<&1, Bytes.Bytes>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{Tuple{len, t}, more}:
      Con{Bytes.Bytes{len, Tree.reify(U32, t)}, reify(more)}

def ListSnap(-rs: List<&1, Bytes.Bytes>) -> Type:
  &ts: Trees() -> {reify(ts) == rs : List<&1, Bytes.Bytes>} & Unit

def snapshot_cons(+len: U32, -buf: Array<U32>, -rs: List<&1, Bytes.Bytes>, b: Tree.Snapshot(U32, buf), r: ListSnap(rs)) ->
    ListSnap(Con{Bytes.Bytes{len, buf}, rs}):
  match b r:
    case Tuple{+t, Tuple{+eb, _}} Tuple{+more, Tuple{+er, _}}:
      (Con{(len, t), more}, (
        %Equal.sym(Array<U32>, Tree.reify(U32, t), buf, eb) : {Con{Bytes.Bytes{len, _}, reify(more)} == Con{Bytes.Bytes{len, buf}, rs} : List<&1, Bytes.Bytes>}
        %Equal.sym(List<&1, Bytes.Bytes>, reify(more), rs, er) : {Con{Bytes.Bytes{len, buf}, _} == Con{Bytes.Bytes{len, buf}, rs} : List<&1, Bytes.Bytes>}
        {==}), Unit{})

def snapshot(rs: List<&1, Bytes.Bytes>) -> ListSnap(rs):
  match rs:
    case Nil{}:
      (Nil{}, {==}, Unit{})
    case Con{Bytes.Bytes{+len, buf}, more}:
      snapshot_cons(len, buf, more, Tree.snapshot(U32, buf), snapshot(more))

def frame(+len: U32, +t: Tree.Tree<U32>, +limit: Nat, proof: PackedWire.Canon(len, t) & N.lt(Nat.add(12n+U32.to_nat(len), 3n), limit),
    +hu: N.le(limit, L.pow2(32n))) ->
    {Wire.codes(Bytes.to_string(J.frame(Bytes.Bytes{len, Tree.reify(U32, t)}))) == P.raw_frame(Wire.codes(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}))) : P.Octets()}:
  (+hc, +hn) = proof
  +s = Packed.to_string(len, t)
  +p = Wire.codes(s)
  +n = U32.from_nat(W.len(p))
  +ls = Frame.data_length(len, t, hc, limit, Frame.frame_bound(len, limit, hn), hu)
  %Equal.sym(String, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), s, Hub.to_string.tree(len, t)) :
    {Wire.codes(Bytes.to_string(J.frame(Bytes.Bytes{len, Tree.reify(U32, t)}))) == P.raw_frame(Wire.codes(_)) : P.Octets()}
  %Equal.sym(U32, n, len, Frame.symbolic_size(len, W.len(p), ls)) :
    {Wire.codes(Bytes.to_string(J.frame(Bytes.Bytes{len, Tree.reify(U32, t)}))) == Wire.wire_header(_, U32.not(_), J.list.crc(p), p) : P.Octets()}
  Frame.wire(len, t, hc, limit, hn, hu)

def tree(rs: Trees(), +limit: Nat, +hu: N.le(limit, L.pow2(32n)), valid: P.valid(reify(rs), limit)) ->
    {P.written(reify(rs)) == P.raw(P.payloads(reify(rs))) : P.Octets()}:
  match rs:
    case Nil{}:
      {==}
    case Con{Tuple{+len, +t}, +more}:
      (here, tail) = valid
      -xs = reify(more)
      +a = Wire.codes(Bytes.to_string(J.frame(Bytes.Bytes{len, Tree.reify(U32, t)})))
      +b = P.raw_frame(Wire.codes(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)})))
      %Equal.sym(P.Octets(), a, b, frame(len, t, limit, here, hu)) : {W.cat(_, P.written(xs)) == W.cat(b, P.raw(P.payloads(xs))) : P.Octets()}
      %tree(more, limit, hu, tail) : {W.cat(b, P.written(xs)) == W.cat(b, _) : P.Octets()}
      {==}
