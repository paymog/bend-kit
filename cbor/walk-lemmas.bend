import Base
import ./cbor.bend as Cbor
import ./model.bend as Model
import ./head-model.bend as H
import ./value-model.bend as V
import ./plan-proof.bend as P
import ./encode-model-proof.bend as EM
import ./walk-model.bend as WM
import ./cursor-proof.bend as C
import ./writer-proof.bend as Writer
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def false_true(e: {False{} == True{} : Bool}) -> Empty:
  %e : Bool.pick(Type, _, Empty, Unit)
  Unit{}

# Additional info is never 31
# ---------------------------

def ne.pick(b: Bool, +x: Nat, +c: Nat, +k: Nat, eb: {Nat.is_eq(x, c) == b : Bool}, h: MNat.lt(x, k), hc: MNat.le(k, c)) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +same : {x == c : Nat} = MNat.eq_of_is_eq(x, c, eb)
      +lt : MNat.lt(c, c) = (%same : MNat.lt(_, c); MNat.lt_of_lt_of_le(x, k, c, h, hc))
      Empty.absurd({True{} == False{} : Bool}, MNat.lt_irrefl(c)(lt))

def ne.of.lt(+x: Nat, +c: Nat, +k: Nat, h: MNat.lt(x, k), hc: MNat.le(k, c)) -> {Nat.is_eq(x, c) == False{} : Bool}:
  ne.pick(Nat.is_eq(x, c), x, c, k, {==}, h, hc)

def lt.nat(+v: U32, +k: U32, h: {U32.is_lt(v, k) == True{} : Bool}) -> MNat.lt(U32.to_nat(v), U32.to_nat(k)):
  %Lemmas.u32_is_lt_nat(v, k) : {_ == True{} : Bool}
  h

def ne.sixteen(fits: Bool) -> {U32.is_eq(H.hai.sixteen(fits), 31) == False{} : Bool}:
  match fits:
    case True{}:
      {==}
    case False{}:
      {==}

def ne.eight(fits: Bool, +v: U32) -> {U32.is_eq(H.hai.eight(fits, v), 31) == False{} : Bool}:
  match fits:
    case True{}:
      {==}
    case False{}:
      ne.sixteen(U32.is_eq(U32.shrn(v, 16n), 0))

def small.ne31(small: Bool, +v: U32, e: {U32.is_lt(v, 24) == small : Bool}) -> {U32.is_eq(H.hai.small(small, v), 31) == False{} : Bool}:
  match small:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(v, 31), Nat.is_eq(U32.to_nat(v), 31n), Lemmas.u32_is_eq_nat(v, 31)) : {_ == False{} : Bool}
      ne.of.lt(U32.to_nat(v), 31n, 24n, lt.nat(v, 24, e), {==})
    case False{}:
      ne.eight(U32.is_le(v, 255), v)



def hai.ne31(+v: U32) -> {U32.is_eq(H.hai(v), 31) == False{} : Bool}:
  small.ne31(U32.is_lt(v, 24), v, {==})

def uai.small.ne31(small: Bool, +lo: U32) -> {U32.is_eq(H.uai.small(small, lo), 31) == False{} : Bool}:
  match small:
    case True{}:
      hai.ne31(lo)
    case False{}:
      {==}

def uai.ne31(+v: Cbor.W64) -> {U32.is_eq(H.uai(v), 31) == False{} : Bool}:
  match v:
    case Cbor.W64{+hi, +lo}:
      uai.small.ne31(U32.is_eq(hi, 0), lo)

# Counts
# ------

def cnt.nz(+k: Nat, h: MNat.lt(1n+k, Lemmas.pow2(32n))) -> {U32.is_eq(U32.from_nat(1n+k), 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(U32.from_nat(1n+k), 0), Nat.is_eq(U32.to_nat(U32.from_nat(1n+k)), 0n), Lemmas.u32_is_eq_nat(U32.from_nat(1n+k), 0)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+k)), 1n+k, Lemmas.u32_to_from_nat(1n+k, h)) : {Nat.is_eq(_, 0n) == False{} : Bool}
  {==}

def cnt.ne1(+k: Nat, h: MNat.lt(2n+k, Lemmas.pow2(32n))) -> {U32.is_eq(U32.from_nat(2n+k), 1) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(U32.from_nat(2n+k), 1), Nat.is_eq(U32.to_nat(U32.from_nat(2n+k)), 1n), Lemmas.u32_is_eq_nat(U32.from_nat(2n+k), 1)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(2n+k)), 2n+k, Lemmas.u32_to_from_nat(2n+k, h)) : {Nat.is_eq(_, 1n) == False{} : Bool}
  {==}
