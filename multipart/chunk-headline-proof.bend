import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./header-parameters-proof.bend as Head
import ./packed-append-proof.bend as Bytes
import ./packed-concat-proof.bend as Cat
import ./packed-wire-proof.bend as Packet
import ./wire-frame-proof.bend as Wire
import ./chunk-concat-proof.bend as Chunk
import ./chunk-list-proof.bend as Chunks
import ./chunk-start-proof.bend as Start
import ./chunk-merge-proof.bend as Merge
import ./packed-slice-proof.bend as Slice
import ./collect-frame-proof.bend as Empty

def fold(+xs: List<&2, Bytes.View>, +caps: Head.Caps, +b: String, +bound: Nat, +a: Bytes.View,
    +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound),
    +ca: Bytes.Canonical(a), +fit: Chunks.Fit(Nat.add(Bytes.count(a), Packet.total(xs)), bound), safe: Chunk.Safe(xs)) ->
    {Mp.chunks.go(Cat.wires(xs), Chunks.first(b, Bytes.wire(a))) ==
      Mp.chunks.end(Chunks.first(b, B.append(Bytes.wire(a), B.concat(Cat.wires(xs))))) : Chunks.Output()}:
  match xs safe:
    case Nil{} Unit{}: Chunks.base(a, b, bound, ca, fit, wide)
    case Con{Bytes.View{+n, +t}, +tail} Tuple{+cx, rest}:
      +x : Bytes.View = Bytes.View{n, t}
      Chunks.cons(b, bound, a, x, tail, wide, ca, cx, fit, Chunks.safe_triple(tail, Chunk.safe_pair(tail, rest)),
        p => clean => lim => others => fold(tail, caps, b, bound, p, wide, nf, clean, lim, others),
        Merge.merge(caps, b, bound, wide, nf, a, x, ca, cx, Chunks.prefix_fit(Bytes.count(a), Bytes.count(x), Packet.total(tail), bound, fit)))

def finish(caps: Head.Caps, +b: String, +chunks: List<&2, Bytes.View>, +bound: Nat,
    +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(Wire.delimiter(b)), bound),
    +fit: Chunks.Fit(Packet.total(chunks), bound), safe: Chunk.Safe(chunks) & Chunk.Safe(chunks)) ->
    {Mp.decode.chunks(b, Cat.wires(chunks)) == Mp.decode(b, B.concat(Cat.wires(chunks))) : Chunks.Output()}:
  (left, right) = safe
  +v = Slice.packed("")
  +n = Packet.total(chunks)
  +room = Chunks.room(n, bound, fit)
  lead_room : Bytes.room(2n, bound) = N.lt_of_le_of_lt(5n, Nat.add(n, 10n), bound, N.le_trans(5n, 10n, Nat.add(n, 10n), {==}, N.le_add_left(10n, n)), fit)
  %Start.idle(b, bound, lead_room, wide, nf) :
    {Mp.chunks.go(Cat.wires(chunks), _) == Mp.chunks.end(Chunks.first(b, B.concat(Cat.wires(chunks)))) : Chunks.Output()}
  %Start.prepend_empty(chunks, bound, room, wide, Chunk.facts(chunks, bound, wide, room, right)) :
    {Mp.chunks.go(Cat.wires(chunks), Chunks.first(b, Bytes.wire(v))) == Mp.chunks.end(Chunks.first(b, _)) : Chunks.Output()}
  fold(chunks, caps, b, bound, v, wide, nf, Empty.empty_clean(), fit, left)

def run(caps: Head.Caps, +b: String, +chunks: List<&2, Bytes.View>, +bound: Nat,
    wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(Wire.delimiter(b)), bound),
    fit: Chunks.Fit(Packet.total(chunks), bound), canonical: Chunk.Safe(chunks)) ->
    {Mp.decode.chunks(b, Cat.wires(chunks)) == Mp.decode(b, B.concat(Cat.wires(chunks))) : Chunks.Output()}:
  duplicate : Chunk.Safe(chunks) & Chunk.Safe(chunks) = Chunk.safe_pair(chunks, canonical)
  finish(caps, b, chunks, bound, wide, nf, fit, duplicate)
