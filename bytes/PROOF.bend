import Base
import ./bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./LAWS.bend as Laws
import ./roundtrip-proof.bend as DecimalProof
import ./copy-proof.bend as CopyProof
import ./append-proof.bend as AppendProof
import ./word-proof.bend as WordProof

import ./canonical-proof.bend as Canonical
import ./access-proof.bend as Access
import ./reverse-proof.bend as Reverse
import ./ops-proof.bend as Ops
import ./buffer-proof.bend as Buffer
import ./put-proof.bend as Put
import ./hex-proof.bend as Hex
import ./b64-proof.bend as B64
import ./b64rt-proof.bend as B64rt
import ./search-proof.bend as Search
import ./search-prefix-proof.bend as SearchPrefix

def Laws.string_roundtrip_reverse(len, buf, valid, limit, bound, fits):
  Reverse.reverse(len, buf, valid, limit, bound, fits)

def Laws.canonical_from_string(s, limit, bound, fits):
  Reverse.canonical_from_string(s, limit, bound, fits)

def Laws.canonical_set(len, buf, i, v, valid, limit, bound, fits):
  Ops.canonical_set(len, buf, i, v, valid, limit, bound, fits)

def Laws.canonical_put(len, buf, i, n, be, v, valid, limit, bound, fits):
  Put.canonical_put(len, buf, i, n, be, v, valid, limit, bound, fits)

def Laws.canonical_put64(len, buf, i, be, v, valid, limit, bound, fits):
  Put.canonical_put64(len, buf, i, be, v, valid, limit, bound, fits)

def Laws.canonical_u32_show(n):
  Put.canonical_u32_show(n)

def canon_or_none_dc(m: Maybe<&1, Bytes.Bytes>) -> {Laws.canon_or_none(m) == Hex.dc(m) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{b}:
      {==}

def Laws.canonical_from_hex(s, limit, bound, fits):
  Equal.trans(Bool, Laws.canon_or_none(Bytes.from_hex(s)), Hex.dc(Bytes.from_hex(s)), True{}, canon_or_none_dc(Bytes.from_hex(s)), Hex.canonical_from_hex(s, limit, bound, fits))

def Laws.hex_roundtrip(len, buf, valid, limit, bound, fits):
  Hex.hex_roundtrip(len, buf, valid, limit, bound, fits)

def Laws.canonical_from_base64(s, limit, bound, fits):
  Equal.trans(Bool, Laws.canon_or_none(Bytes.from_base64(s)), Hex.dc(Bytes.from_base64(s)), True{}, canon_or_none_dc(Bytes.from_base64(s)), B64.canonical_from_base64(s, limit, bound, fits))

def Laws.base64_roundtrip(len, buf, valid, limit, bound, fits):
  B64rt.base64_roundtrip(len, buf, valid, limit, bound, fits)

def Laws.slice_model(len, buf, start, n, valid, limit, bound, fits):
  Buffer.slice_model(len, buf, start, n, valid, limit, bound, fits)

def Laws.slice_canonical(len, buf, start, n, valid, limit, bound, fits):
  Buffer.slice_canonical(len, buf, start, n, valid, limit, bound, fits)

def Laws.append_model(la, ba, lb, bb, va, vb, limit, bound, fits):
  Buffer.append_model(la, ba, lb, bb, va, vb, limit, bound, fits)

def Laws.append_canonical(la, ba, lb, bb, va, vb, limit, bound, fits):
  Buffer.append_canonical(la, ba, lb, bb, va, vb, limit, bound, fits)

def Laws.concat_model(xs, valid, limit, bound, fits):
  Buffer.concat_model(xs, valid, limit, bound, fits)

def Laws.concat_canonical(xs, valid, limit, bound, fits):
  Buffer.concat_canonical(xs, valid, limit, bound, fits)

def Laws.clone_copies(len, buf):
  Ops.clone_copies(len, buf)

def Laws.canonical_new(n, fits):
  Canonical.canonical_new(n, fits)

def Laws.get_set_same(len, buf, i, v, inside):
  Access.get_set_same(len, buf, i, v, inside)

def Laws.get_set_other(len, buf, i, j, v, valid, limit, bound, fits, distinct):
  Access.get_set_other(len, buf, i, j, v, valid, limit, bound, fits, distinct)

def Laws.new_zeros():
  {==}

def Laws.length_of():
  {==}

def Laws.get_first():
  {==}

def Laws.get_second_word():
  {==}

def Laws.get_past_len():
  {==}

def Laws.set_middle():
  {==}

def Laws.set_second_word():
  {==}

def Laws.set_past_len():
  {==}

def Laws.find_header_end():
  {==}

def Laws.find_across_words():
  {==}

def Laws.find_first_of_two():
  {==}

def Laws.find_at_end():
  {==}

def Laws.find_missing():
  {==}

def Laws.find_needle_too_long():
  {==}

def Laws.find_empty_needle():
  {==}

def Laws.eq_same():
  {==}

def Laws.eq_last_byte():
  {==}

def Laws.eq_length():
  {==}

def Laws.eq_empty():
  {==}

def Laws.eq_after_set():
  {==}

def Laws.eq_after_append():
  {==}

def Laws.eq_after_slice():
  {==}

def Laws.eq_after_aligned_append():
  {==}

def Laws.eq_after_appends():
  {==}

def Laws.u16be_at():
  {==}

def Laws.u16le_at():
  {==}

def Laws.u32be_across_words():
  {==}

def Laws.u32le_across_words():
  {==}

def Laws.u32be_top():
  {==}

def Laws.u32_past_len():
  {==}

def Laws.u16_past_len():
  {==}

def Laws.set_u16be_at():
  {==}

def Laws.set_u16le_masks():
  {==}

def Laws.set_u32be_across_words():
  {==}

def Laws.set_u32le_across_words():
  {==}

def Laws.set_u16_past_len():
  {==}

def Laws.u16be_roundtrip():
  {==}

def Laws.u16le_roundtrip():
  {==}

def Laws.u32be_roundtrip():
  {==}

def Laws.u32le_roundtrip():
  {==}

def Laws.u64be_across_words():
  {==}

def Laws.u64le_across_words():
  {==}

def Laws.u64be_top():
  {==}

def Laws.u64_past_len():
  {==}

def Laws.u64_half_past_len():
  {==}

def Laws.set_u64be_across_words():
  {==}

def Laws.set_u64le_across_words():
  {==}

def Laws.set_u64_half_past_len():
  {==}

def Laws.u64be_roundtrip():
  {==}

def Laws.u64le_roundtrip():
  {==}

def Laws.find_from_later():
  {==}

def Laws.find_from_at_start():
  {==}

def Laws.find_from_too_late():
  {==}

def Laws.find_from_empty_at_len():
  {==}

def Laws.find_from_past_len():
  {==}

def Laws.rfind_last():
  {==}

def Laws.rfind_at_end():
  {==}

def Laws.rfind_at_zero():
  {==}

def Laws.rfind_missing():
  {==}

def Laws.rfind_too_long():
  {==}

def Laws.rfind_empty():
  {==}

def Laws.starts_with_method():
  {==}

def Laws.starts_with_other():
  {==}

def Laws.starts_with_too_long():
  {==}

def Laws.starts_with_empty():
  {==}

def Laws.ends_with_crlf():
  {==}

def Laws.ends_with_other():
  {==}

def Laws.ends_with_too_long():
  {==}

def Laws.split_fields():
  {==}

def Laws.split_ends():
  {==}

def Laws.split_no_overlap():
  {==}

def Laws.split_lines():
  {==}

def Laws.split_empty_sep():
  {==}

def Laws.split_empty():
  {==}

def Laws.split_sep_too_long():
  {==}

def Laws.cmp_first_byte():
  {==}

def Laws.cmp_last_byte():
  {==}

def Laws.cmp_second_word():
  {==}

def Laws.cmp_unsigned():
  {==}

def Laws.cmp_prefix():
  {==}

def Laws.cmp_zero_tail():
  {==}

def Laws.cmp_equal():
  {==}

def Laws.to_hex_octets():
  {==}

def Laws.to_hex_empty():
  {==}

def Laws.from_hex_either_case():
  {==}

def Laws.from_hex_odd():
  {==}

def Laws.from_hex_bad_char():
  {==}

def Laws.base64_empty():
  {==}

def Laws.base64_f():
  {==}

def Laws.base64_fo():
  {==}

def Laws.base64_foo():
  {==}

def Laws.base64_foob():
  {==}

def Laws.base64_fooba():
  {==}

def Laws.base64_foobar():
  {==}

def Laws.base64_high_octets():
  {==}

def Laws.from_base64_f():
  {==}

def Laws.from_base64_fo():
  {==}

def Laws.from_base64_foobar():
  {==}

def Laws.from_base64_fooba():
  {==}

def Laws.from_base64_empty():
  {==}

def Laws.from_base64_length():
  {==}

def Laws.from_base64_inner_pad():
  {==}

def Laws.from_base64_three_pads():
  {==}

def Laws.from_base64_bad_char():
  {==}

def Laws.from_base64_foob():
  {==}

def Laws.from_base64_pad_bits():
  {==}

def Laws.u32_read_zero():
  {==}

def Laws.u32_read_leading_zeros():
  {==}

def Laws.u32_read_max():
  {==}

def Laws.u32_read_overflow():
  {==}

def Laws.u32_read_overflow_wide():
  {==}

def Laws.u32_read_empty():
  {==}

def Laws.u32_read_non_digit():
  {==}

def Laws.u32_read_sign():
  {==}

def Laws.u32_read_colon():
  {==}

def Laws.u32_show_zero():
  {==}

def Laws.u32_show_nine():
  {==}

def Laws.u32_show_ten():
  {==}

def Laws.u32_show_max():
  {==}

def Laws.u32_roundtrip_all(n):
  Equal.cong(Maybe<&2, U32>, Maybe<&2, Nat>, m => Maybe.map(&2, U32, Nat, U32.to_nat, m),
    Bytes.u32.read(Bytes.u32.show(n)), Some{n}, DecimalProof.raw(n))

def octets_mask(+s: String, octets: Laws.Octets(s)) -> {AppendProof.mask(s) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +tail}:
      (head, rest) = octets
      Equal.trans(String, AppendProof.mask(s), SCon{Chr{c}, AppendProof.mask(tail)}, s,
        Equal.cong(U32, String, x => SCon{Chr{x}, AppendProof.mask(tail)}, Bytes.b8(c), c, WordProof.and255_small(c, head)),
        Equal.cong(String, String, x => SCon{Chr{c}, x}, AppendProof.mask(tail), tail, octets_mask(tail, rest)))

def Laws.string_roundtrip(s, octets, limit, bound, fits):
  Equal.trans(String, Bytes.to_string(Bytes.from_string(s)), AppendProof.mask(s), s,
    AppendProof.canonical_roundtrip(s, limit, bound, fits), octets_mask(s, octets))

def Laws.canonical_append(a, b, oa, ob, limit, hn, hu):
  Equal.trans(String, Bytes.to_string(Bytes.append(Bytes.from_string(a), Bytes.from_string(b))), AppendProof.mask(a) ++ AppendProof.mask(b), a ++ b,
    AppendProof.canonical_append(a, b, limit, hn, hu),
    Equal.trans(String, AppendProof.mask(a) ++ AppendProof.mask(b), a ++ AppendProof.mask(b), a ++ b,
      Equal.cong(String, String, x => x ++ AppendProof.mask(b), AppendProof.mask(a), a, octets_mask(a, oa)),
      Equal.cong(String, String, x => a ++ x, AppendProof.mask(b), b, octets_mask(b, ob))))
