import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./header-literals-proof.bend as Caps
import ./packed-append-proof.bend as Bytes
import ./packed-concat-proof.bend as Cat
import ./packed-wire-proof.bend as Packet
import ./wire-frame-proof.bend as Wire
import ./chunk-concat-proof.bend as Chunk
import ./chunk-list-proof.bend as Chunks
import ./chunk-headline-proof.bend as Prove

def run(+b: String, +chunks: List<&2, Bytes.View>, +bound: Nat, +ceiling: Nat,
    actual: {ceiling == L.pow2(32n) : Nat}, wide: N.le(bound, ceiling), nf: N.lt(String.length(Wire.delimiter(b)), bound),
    fit: Chunks.Fit(Packet.total(chunks), bound), canonical: Chunk.Safe(chunks)) ->
    {Mp.decode.chunks(b, Cat.wires(chunks)) == Mp.decode(b, B.concat(Cat.wires(chunks))) : Chunks.Output()}:
  thawed : N.le(bound, L.pow2(32n)) = (%actual : N.le(bound, _); wide)
  Prove.run(Caps.caps(), b, chunks, bound, thawed, nf, fit, canonical)
