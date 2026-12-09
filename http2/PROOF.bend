import Base
import ./LAWS.bend as Laws
import ./frame-split-proof.bend as Frame
import ./huffman-decode-proof.bend as Huffman
import ./frame-len-read.bend as LenRead
import ./frame-len-header.bend as LenHead
import ./frame-copy-proof.bend as Copy
import ./frame-header-apply.bend as HeaderApply
import ./frame-payload-proof.bend as Payload
import ./frame-payload-text.bend as PayloadText
import ./frame-header-canon.bend as HeaderCanon
import ./frame-header-read.bend as HeaderRead
import ./frame-copy-parse.bend as CopyParse
import ./frame-suffix-zero.bend as SuffixZero
import ./huffman-round-proof.bend as HuffRound
import ./hpack-empty.bend as PackEmpty
import ./hpack-static.bend as PackStatic
import ./hpack-nil.bend as PackNil
import ./hpack-prefix-proof.bend as PackPrefix
import ./hpack-literal-proof.bend as PackLiteral
import ./hpack-literal-slice.bend as PackLiteralSlice
import ./hpack-literal-round.bend as PackLiteralRound
import ./hpack-field-proof.bend as PackField
import ./hpack-block-proof.bend as PackBlock
import ./hpack-integer-wire.bend as PackInteger
import ./hpack-cursor-proof.bend as PackCursor
import ./hpack-cursor-span.bend as PackSpan
import ./hpack-concat-model.bend as PackConcat
import ./hpack-representation-proof.bend as PackRepresentation
import ./hpack-representation-wire.bend as PackRepresentationWire
import ./hpack-step-round.bend as PackStep
import ./hpack-field-decode.bend as PackFieldDecode
import ./hpack-field-encode.bend as PackFieldEncode
import ./hpack-field-concat.bend as PackFieldConcat
import ./hpack-tag-window.bend as PackTagWindow
import ./hpack-update-round.bend as PackUpdate
import ./hpack-field-pair.bend as PackFieldPair
import ./hpack-preamble-proof.bend as PackPreamble
import ./hpack-preamble-encode.bend as PackPreambleEncode
import ./hpack-preamble-state.bend as PackPreambleState
import ./hpack-block-decode.bend as PackBlockDecode
import ./hpack-roundtrip-proof.bend as HpackRound
import ./hpack-table-length.bend as PackTableLength
import ./hpack-literal-emit.bend as PackLiteralEmit
import ./hpack-field-plan.bend as PackFieldPlan
import ./hpack-update-reader.bend as PackUpdateReader
import ./hpack-traverse-proof.bend as PackTraverse
import ./hpack-table-proof.bend as PackTable
import ./hpack-table-modes.bend as PackTableModes
import ./frame-inverse.bend as Inverse
import ./http2.bend as H

def Laws.frame_roundtrip(max, f, rest, limit, valid, cp, cr, bound, fits):
  match f valid:
    case H.Frame{+kind, +flags, +id, payload} Tuple{small, Tuple{len_ok, Tuple{kind_ok, Tuple{flags_ok, Tuple{unmasked, Tuple{checked, allowed}}}}}}:
      Inverse.round(max, kind, flags, id, payload, rest, limit, cp, cr, fits, bound,
        small, len_ok, kind_ok, flags_ok, unmasked, checked, allowed)

def Laws.frame_split(max, prefix, suffix, limit, cp, cs, bound, fits):
  Frame.split(max, prefix, suffix, limit, cp, cs, bound, fits)

def Laws.huffman_roundtrip(s, octets, fits):
  HuffRound.round(s, 4294967295, octets, fits, {==})

def Laws.hpack_roundtrip(fields, huff, encoder, decoder, limit, width, synced, modes, indices, valid, fits, allowed):
  HpackRound.prove(fields, huff, encoder, decoder, limit, 4294967295, width, synced, indices, modes, {==}, valid, fits, allowed)

def Laws.data_stream_zero():
  {==}

def Laws.data_padding_missing():
  {==}

def Laws.data_padding_overrun():
  {==}

def Laws.headers_stream_zero():
  {==}

def Laws.headers_priority_short():
  {==}

def Laws.headers_padding_overrun():
  {==}

def Laws.priority_size():
  {==}

def Laws.priority_stream_zero():
  {==}

def Laws.reset_size():
  {==}

def Laws.reset_stream_zero():
  {==}

def Laws.settings_stream():
  {==}

def Laws.settings_ack_payload():
  {==}

def Laws.settings_size():
  {==}

def Laws.settings_push_value():
  {==}

def Laws.settings_window_value():
  {==}

def Laws.settings_frame_value():
  {==}

def Laws.push_size():
  {==}

def Laws.push_stream_zero():
  {==}

def Laws.push_promised_zero():
  {==}

def Laws.push_padding_overrun():
  {==}

def Laws.ping_size():
  {==}

def Laws.ping_stream():
  {==}

def Laws.goaway_size():
  {==}

def Laws.goaway_stream():
  {==}

def Laws.window_size():
  {==}

def Laws.window_zero():
  {==}

def Laws.continuation_stream():
  {==}

def Laws.oversized():
  {==}

def Laws.oversized_headers():
  {==}

def Laws.partial_payload():
  {==}

def Laws.unknown_type():
  {==}

def Laws.reserved_stream_bit():
  {==}

def Laws.unused_received_flag():
  {==}

def Laws.unused_sent_flag():
  {==}

def Laws.huffman_encode_www():
  {==}

def Laws.huffman_bad_padding():
  {==}

def Laws.huffman_eos():
  {==}

def Laws.hpack_c2_indexed_encode():
  {==}

def Laws.hpack_c2_indexed_decode():
  {==}

def Laws.hpack_c2_without_encode():
  {==}

def Laws.hpack_c2_without_decode():
  {==}

def Laws.hpack_c2_never_encode():
  {==}

def Laws.hpack_c2_never_decode():
  {==}

def Laws.hpack_c2_static_encode():
  {==}

def Laws.hpack_c2_static_decode():
  {==}

def Laws.hpack_c3_1_encode():
  {==}

def Laws.hpack_c3_1_decode():
  {==}

def Laws.hpack_c3_2_encode():
  {==}

def Laws.hpack_c3_2_decode():
  {==}

def Laws.hpack_c3_3_encode():
  {==}

def Laws.hpack_c3_3_decode():
  {==}

def Laws.hpack_c4_1_encode():
  {==}

def Laws.hpack_c4_1_decode():
  {==}

def Laws.hpack_c4_2_encode():
  {==}

def Laws.hpack_c4_2_decode():
  {==}

def Laws.hpack_c4_3_encode():
  {==}

def Laws.hpack_c4_3_decode():
  {==}

def Laws.hpack_c5_1_encode():
  {==}

def Laws.hpack_c5_1_decode():
  {==}

def Laws.hpack_c5_2_encode():
  {==}

def Laws.hpack_c5_2_decode():
  {==}

def Laws.hpack_c5_3_encode():
  {==}

def Laws.hpack_c5_3_decode():
  {==}

def Laws.hpack_c6_1_encode():
  {==}

def Laws.hpack_c6_1_decode():
  {==}

def Laws.hpack_c6_2_encode():
  {==}

def Laws.hpack_c6_2_decode():
  {==}

def Laws.hpack_c6_3_encode():
  {==}

def Laws.hpack_c6_3_decode():
  {==}

def Laws.hpack_bad_zero_index():
  {==}

def Laws.hpack_bad_dynamic_index():
  {==}

def Laws.hpack_short_integer():
  {==}

def Laws.hpack_overflow_integer():
  {==}

def Laws.hpack_bad_huffman():
  {==}

def Laws.hpack_late_size_update():
  {==}

def Laws.hpack_large_size_update():
  {==}

def Laws.hpack_missing_size_update():
  {==}

def Laws.hpack_skipped_minimum_size():
  {==}

def Laws.hpack_oversize_evicts():
  {==}

def Laws.hpack_invalid_octet():
  {==}

def Laws.client_preface():
  {==}

def Laws.client_window_update_overflow():
  {==}

def Laws.client_window_update_negative():
  {==}

def Laws.client_settings_window_overflow():
  {==}

def Laws.client_settings_window_negative():
  {==}

def Laws.client_settings_window_underflow():
  {==}

def Laws.client_settings_window_recovers():
  {==}
