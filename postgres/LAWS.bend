import Base
import ./codec.bend as C
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import ./uint-proof.bend as Uint
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./feed-proof.bend as Feed
import ./stream-schedule.bend as Stream
import ./stream-budget-proof.bend as Budget
import ./cursor-proof.bend as Cursor
import ./front-domain.bend as Front
import ./back-domain.bend as Back
import ./decode-frame-proof.bend as Frame
import ./back-frame-replay-proof.bend as Replay

# A fragmented header is neither consumed nor diagnosed as malformed.
law next_waits_for_full_header:
  for +len: U32
  for -buf: Array<U32>
  for +pos: U32
  for short: N.lt(U32.to_nat(len),Nat.add(U32.to_nat(pos),5n))
  {C.next(C.Reader{Bytes.Bytes{len,buf},pos}) == (C.Reader{Bytes.Bytes{len,buf},pos},C.Want{}) : C.Reader & C.Next}

# A complete header that names a valid but incomplete frame also leaves the reader unchanged.
law next_waits_for_full_body:
  for +t: Tree.Tree<U32>
  for +len: U32
  for +pos: U32
  for tag: U32
  for +size_octets: String
  for +size: U32
  for width: {String.length(size_octets) == 4n : Nat}
  for wire: Packed.Reads(SCon{Chr{tag},size_octets},t,pos)
  for size_word: {Uint.word(size_octets,0) == size : U32}
  for header: N.le(Nat.add(U32.to_nat(pos),5n),U32.to_nat(len))
  for legal: {Bool.and(U32.is_le(4,size),U32.is_le(size,1073741824)) == True{} : Bool}
  for short: N.lt(U32.to_nat(len),Nat.add(U32.to_nat(U32.add(pos,1)),U32.to_nat(size)))
  {C.next(C.Reader{Bytes.Bytes{len,Tree.reify(U32,t)},pos}) ==
    (C.Reader{Bytes.Bytes{len,Tree.reify(U32,t)},pos},C.Want{}) : C.Reader & C.Next}

# Adding input drops exactly the bytes the reader has already consumed.
law feed_preserves_unread_bytes:
  for +la: U32
  for +a: Tree.Tree<U32>
  for +pos: U32
  for +lb: U32
  for +b: Tree.Tree<U32>
  for +lim: Nat
  for ca: Feed.Canon(la,a)
  for cb: Feed.Canon(lb,b)
  for room: N.lt(Nat.add(Nat.add(U32.to_nat(la),U32.to_nat(lb)),3n),lim)
  for cap: N.le(lim,L.pow2(32n))
  {Feed.pending_text(C.feed(C.Reader{Bytes.Bytes{la,Tree.reify(U32,a)},pos},Bytes.Bytes{lb,Tree.reify(U32,b)})) ==
    String.drop(Feed.octets(la,a),U32.to_nat(pos)) ++ Feed.octets(lb,b) : String}

# Any interleaving of feeds and pulls emits the same messages and stops for the
# same reason as feeding the bytes once. Fuel counts messages, not actions.
law backend_chunking:
  for +actions: Stream.Actions()
  for +fuel: Nat
  for +len: U32
  for +tree: Tree.Tree<U32>
  for +lim: Nat
  for wire: {Feed.octets(len,tree) == Stream.future(actions) : String}
  for canon: Feed.Canon(len,tree)
  for cap: N.le(lim,L.pow2(32n))
  for room: N.lt(Nat.add(U32.to_nat(len),3n),lim)
  for chunks: Budget.Canon(actions)
  {Stream.run(actions,fuel,C.reader()) == Stream.drain(fuel,C.feed(C.reader(),Cursor.bytes(len,tree))) : Stream.Trace}

def b(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

# Mode, canonical field buffers, legal discriminants, and representable widths are input conditions.
law frontend_roundtrip:
  for +mode: U32
  for -m: C.Front
  for +limit: Nat
  for valid: Front.LegalFront<mode,m,limit>
  for cap: N.le(limit,L.pow2(32n))
  {C.decode.front(mode,C.encode(m)) == Some{m} : Maybe<&1,C.Front>}

# Each legal backend message fills its encoded frame exactly.
law backend_encode_roundtrip:
  for -m: C.Back
  for +limit: Nat
  for valid: Back.LegalBack<m,limit>
  for cap: N.le(limit,L.pow2(32n))
  {C.next(C.Reader{C.encode.back(m),0}) == (C.Reader{C.encode.back(m),Frame.len_of(C.encode.back(m))},C.Got{m}) : C.Reader & C.Next}

# Every accepted backend message re-encodes to exactly the slice consumed by next,
# even when the reader starts after a prior frame or still has unread bytes.
law backend_decode_roundtrip:
  for +len: U32
  for +tree: Tree.Tree<U32>
  for +pos: U32
  for +limit: Nat
  for store: Cursor.Store<len,tree,limit>
  for fit: N.le(U32.to_nat(pos),U32.to_nat(len))
  for headroom: N.lt(7n,limit)
  for cap: N.le(limit,L.pow2(32n))
  Replay.FrameReceipt<len,tree,pos,C.next(C.Reader{Cursor.bytes(len,tree),pos}),C.encode.back>
