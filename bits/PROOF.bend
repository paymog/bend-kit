import Base
import ./LAWS.bend as Laws
import ./roundtrip-proof.bend as Roundtrip
import ./huff-validation-proof.bend as HuffValidation
import ./huff-roundtrip-proof.bend as HuffRoundtrip
import ./bits.bend as Bits
import bend-mathlib@0.8.0.0/nat.bend as N

def Laws.lsb_read_after_write(fs, n, v, width, room):
  Roundtrip.lawful_read_after_write(False{}, fs, n, v, width, room)

def Laws.msb_read_after_write(fs, n, v, width, room):
  Roundtrip.lawful_read_after_write(True{}, fs, n, v, width, room)

def Laws.huff_roundtrip(msb, lens, es, limit, word, cap, ptr, fuel_cap, fuel, heap, encoded, fits):
  HuffRoundtrip.prove(msb, lens, es, limit, cap, fuel_cap, word, ptr, fuel,
    (%Equal.sym(Nat, List.length(&2, Bits.Code, Bits.codes(lens, 0)), List.length(&2, U32, lens), HuffValidation.count_length(lens, 0)) : N.lt(_, limit); heap), encoded, fits)

def Laws.lsb_read_known():
  {==}

def Laws.msb_read_known():
  {==}

def Laws.read_past_end():
  {==}

def Laws.read_over_32():
  {==}

def Laws.lsb_peek_past_end():
  {==}

def Laws.msb_peek_past_end():
  {==}

def Laws.skip_then_read():
  {==}

def Laws.skip_past_end():
  {==}

def Laws.align_to_byte():
  {==}

def Laws.huff_msb_decodes_its_codes():
  {==}

def Laws.huff_lsb_decodes_its_codes():
  {==}

def Laws.huff_codes_in_list_order():
  {==}

def Laws.huff_incomplete():
  {==}

def Laws.huff_cut_short():
  {==}

def Laws.huff_fixed_deflate_all():
  {==}
