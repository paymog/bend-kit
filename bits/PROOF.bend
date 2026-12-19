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
