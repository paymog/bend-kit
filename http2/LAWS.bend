import Base
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import ./http2.bend as H
import ./huffman.bend as Huff
import ./hpack.bend as Hp
import ./frame-bytes-proof.bend as Wire
import ./frame-consume-proof.bend as Frame
import ./frame-send-domain.bend as Send
import ./huffman-stream-proof.bend as Stream
import ./huffman-size-proof.bend as HuffSize
import ./huffman-round-proof.bend as HuffRound
import ./hpack-roundtrip-proof.bend as HpackRound
import ./hpack-plan-build.bend as HpackDomain
import ./hpack-field-pair.bend as HpackPair
import ./hpack-dynamic-index.bend as HpackIndex
import ./hpack-budgets.bend as HpackBudget
import ./hpack-table-length.bend as HpackLength
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Sending a valid frame and parsing it leaves all following bytes unread.
law frame_roundtrip:
  for +max: U32
  for f: H.Frame
  for rest: Bytes.Bytes
  for +limit: Nat
  for valid: Send.SendValid(max, f)
  for cp: {Wire.canonical(Send.payload(f)) == True{} : Bool}
  for cr: {Wire.canonical(rest) == True{} : Bool}
  for bound: Send.FrameFits(Wire.size(Send.payload(f)), Wire.size(rest), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Send.after(max, H.encode(max, f), rest) == H.Got{f, rest} : H.Decode}

# Huffman round-trips octet strings whose total code width fits the encoder's bit count.
law huffman_roundtrip:
  for +s: String
  for octets: Stream.Octets(s)
  for fits: HuffSize.Bound(U32.to_nat(4294967295), s, 0)
  {HuffRound.after(Huff.encode(s)) == Some{s} : Maybe<&2, String>}

# Modes 0–2 preserve every field and keep the dynamic tables synchronized.
# Both directions may have different peer limits; the scheduled updates must
# be accepted by the receiver. Bounds exclude packed length and index overflow.
law hpack_roundtrip:
  for +fields: List<&2, Hp.Field>
  for +huff: Bool
  for +encoder: Hp.State
  for +decoder: Hp.State
  for +limit: Nat
  for width: MNat.le(limit, Lemmas.pow2(32n))
  for synced: HpackPair.Same(encoder, decoder)
  for modes: HpackIndex.Modes(HpackIndex.entries(encoder))
  for indices: HpackBudget.TableFits(HpackLength.count(fields), encoder, limit)
  for valid: HpackDomain.Valid(huff, fields, limit, 4294967295)
  for fits: HpackRound.Fit(HpackRound.schedule(encoder), fields, huff, limit)
  for allowed: HpackRound.Allowed(HpackRound.schedule(encoder), decoder)
  exs encoded: Hp.State
  exs decoded: Hp.State
  exs block: Bytes.Bytes
  {Hp.encode(fields, huff, encoder) == Some{(encoded, block)} : Maybe<&1, Hp.State & Bytes.Bytes>} &
    ({Hp.decode(block, decoder) == Some{(decoded, fields)} : Maybe<&1, Hp.State & List<&2, Hp.Field>>} &
      HpackPair.Same(encoded, decoded))

# A completed prefix yields the same frame or error; only its remainder grows.
# Before completion, the parser needs more bytes and can try the joined input.
law frame_split:
  for +max: U32
  for prefix: Bytes.Bytes
  for suffix: Bytes.Bytes
  for +limit: Nat
  for cp: {Wire.canonical(prefix) == True{} : Bool}
  for cs: {Wire.canonical(suffix) == True{} : Bool}
  for bound: MNat.lt(Nat.add(Nat.add(U32.to_nat(Wire.size(prefix)), U32.to_nat(Wire.size(suffix))), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {H.parse(max, Bytes.append(prefix, suffix)) ==
    Frame.advance(H.parse(max, prefix), suffix, H.parse(max, Bytes.append(prefix, suffix))) : H.Decode}
