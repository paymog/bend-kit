import Base
import ./int.bend as Int
import ./LAWS.bend as Laws
import ../lemmas/lemmas.bend as Lemmas
import ./word-proof.bend as WordProof
import ./sub-proof.bend as SubProof
import ./mul-proof.bend as MulProof
import ./narrow-proof.bend as NarrowProof
import ./radix-proof.bend as RadixProof
import ./sign-proof.bend as SignProof
import ./divs-proof.bend as DivSProof
import ./muls-proof.bend as MulSProof
import ./radixw-proof.bend as RadixWProof
import ./halves-laws-proof.bend as HalvesProof
import ./bits-proof.bend as BitsProof
import ./shifts-proof.bend as ShiftsProof
import ./convert-proof.bend as ConvertProof

def Laws.i32_add_residue(a, b):
  match a b:
    case Int.I32{+x} Int.I32{+y}:
      WordProof.wrapped(~Nat.add, Laws.i32_residue(Int.I32{x}), Laws.i32_residue(Int.I32{y}),
        Laws.i32_residue(Int.I32.add(Int.I32{x}, Int.I32{y})),
        U32.to_nat(x), U32.to_nat(y), U32.to_nat(U32.add(x, y)),
        Lemmas.pow2(32n), {==}, {==}, {==}, Lemmas.u32_add_mod(x, y))

def Laws.i32_mul_residue(a, b):
  match a b:
    case Int.I32{+x} Int.I32{+y}:
      WordProof.wrapped(~(a => b => Nat.mul(a, b)), Laws.i32_residue(Int.I32{x}), Laws.i32_residue(Int.I32{y}),
        Laws.i32_residue(Int.I32.mul(Int.I32{x}, Int.I32{y})),
        U32.to_nat(x), U32.to_nat(y), U32.to_nat(U32.mul(x, y)),
        Lemmas.pow2(32n), {==}, {==}, {==}, Lemmas.u32_mul_mod(x, y))

def Laws.i32_cmp_int(a, b):
  match a b:
    case Int.I32{U32{x}} Int.I32{U32{y}}:
      WordProof.word_cmp_signed(31n, x, y)

def Laws.u8_cmp_nat(a, b):
  match a b:
    case Int.U8{x} Int.U8{y}:
      Lemmas.u32_cmp_nat(x, y)

def Laws.u16_cmp_nat(a, b):
  match a b:
    case Int.U16{x} Int.U16{y}:
      Lemmas.u32_cmp_nat(x, y)
