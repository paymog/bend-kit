import Base
import ./pure.bend as J
import ./wire-model.bend as W
import ./wire-proof.bend as Wire
import ./wire-frame-proof.bend as Frame
import ./wire-packed-proof.bend as PackedWire
import ./wire-prefix-model.bend as P
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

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

def tree(rs: List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>, +limit: Nat, +hu: N.le(limit, L.pow2(32n)), valid: P.valid(Buffer.rl(rs), limit)) ->
    {P.written(Buffer.rl(rs)) == P.raw(P.payloads(Buffer.rl(rs))) : P.Octets()}:
  match rs:
    case Nil{}:
      {==}
    case Con{Tuple{+len, +t}, +more}:
      (here, tail) = valid
      -xs = Buffer.rl(more)
      +a = Wire.codes(Bytes.to_string(J.frame(Bytes.Bytes{len, Tree.reify(U32, t)})))
      +b = P.raw_frame(Wire.codes(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)})))
      %Equal.sym(P.Octets(), a, b, frame(len, t, limit, here, hu)) : {W.cat(_, P.written(xs)) == W.cat(b, P.raw(P.payloads(xs))) : P.Octets()}
      %tree(more, limit, hu, tail) : {W.cat(b, P.written(xs)) == W.cat(b, _) : P.Octets()}
      {==}

def written(-rs: List<&1, Bytes.Bytes>, +limit: Nat, hu: N.le(limit, L.pow2(32n)), valid: P.valid(rs, limit), snap: Buffer.ListSnap(rs)) ->
    {P.written(rs) == P.raw(P.payloads(rs)) : P.Octets()}:
  match snap:
    case Tuple{+ts, Tuple{+e, _}}:
      proof : P.valid(Buffer.rl(ts), limit) = (%Equal.sym(List<&1, Bytes.Bytes>, Buffer.rl(ts), rs, e) : P.valid(_, limit); valid)
      %e : {P.written(_) == P.raw(P.payloads(_)) : P.Octets()}
      tree(ts, limit, hu, proof)
