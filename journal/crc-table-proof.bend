import Base
import ./crc-linear-proof.bend as GF
import ../bytes/hub-proof.bend as Hub
import bend-kit-hash@0.3.2.4/hash.bend as Hash
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Verify all 256 entries against the reflected polynomial, then select the
# entry for an arbitrary octet. No equality about a CRC result is assumed.
def entry(~tab: @+i:U32 -> U32, ~bits: Nat, n: Nat) -> Bool:
  +w = U32.from_nat(n)
  U32.is_eq(tab(w), GF.advance(bits, w))

def at(~tab: @+i:U32 -> U32, ~bits: Nat, +w: U32, h: N.lt(U32.to_nat(w), 256n), e: {Hub.table(~entry(~tab, ~bits), 256n, 0n) == True{} : Bool}) ->
    {tab(w) == GF.advance(bits, w) : U32}:
  +n = U32.to_nat(w)
  +v = U32.from_nat(n)
  +proof = Hub.table.at(~entry(~tab, ~bits), 256n, n, 0n, h, e)
  %L.u32_from_to_nat(w) : {tab(_) == GF.advance(bits, _) : U32}
  L.u32_to_nat_inj(tab(v), GF.advance(bits, v), N.eq_of_is_eq(U32.to_nat(tab(v)), U32.to_nat(GF.advance(bits, v)),
    (%L.u32_is_eq_nat(tab(v), GF.advance(bits, v)) : {_ == True{} : Bool}; proof)))

def tab0() -> {Hub.table(~entry(~Hash.crc.tab, ~8n), 256n, 0n) == True{} : Bool}:
  {==}

def tab1() -> {Hub.table(~entry(~Hash.crc.tab1, ~16n), 256n, 0n) == True{} : Bool}:
  {==}

def tab2() -> {Hub.table(~entry(~Hash.crc.tab2, ~24n), 256n, 0n) == True{} : Bool}:
  {==}

def tab3() -> {Hub.table(~entry(~Hash.crc.tab3, ~32n), 256n, 0n) == True{} : Bool}:
  {==}

def tab4() -> {Hub.table(~entry(~Hash.crc.tab4, ~40n), 256n, 0n) == True{} : Bool}:
  {==}

def tab5() -> {Hub.table(~entry(~Hash.crc.tab5, ~48n), 256n, 0n) == True{} : Bool}:
  {==}

def tab6() -> {Hub.table(~entry(~Hash.crc.tab6, ~56n), 256n, 0n) == True{} : Bool}:
  {==}

def tab7() -> {Hub.table(~entry(~Hash.crc.tab7, ~64n), 256n, 0n) == True{} : Bool}:
  {==}

def tab8() -> {Hub.table(~entry(~(+i => Hash.crc.tab8(i)), ~72n), 256n, 0n) == True{} : Bool}:
  {==}

def tab9() -> {Hub.table(~entry(~(+i => Hash.crc.tab9(i)), ~80n), 256n, 0n) == True{} : Bool}:
  {==}

def tab10() -> {Hub.table(~entry(~(+i => Hash.crc.tab10(i)), ~88n), 256n, 0n) == True{} : Bool}:
  {==}

def tab11() -> {Hub.table(~entry(~(+i => Hash.crc.tab11(i)), ~96n), 256n, 0n) == True{} : Bool}:
  {==}

def tab12() -> {Hub.table(~entry(~(+i => Hash.crc.tab12(i)), ~104n), 256n, 0n) == True{} : Bool}:
  {==}

def tab13() -> {Hub.table(~entry(~(+i => Hash.crc.tab13(i)), ~112n), 256n, 0n) == True{} : Bool}:
  {==}

def tab14() -> {Hub.table(~entry(~(+i => Hash.crc.tab14(i)), ~120n), 256n, 0n) == True{} : Bool}:
  {==}

def tab15() -> {Hub.table(~entry(~(+i => Hash.crc.tab15(i)), ~128n), 256n, 0n) == True{} : Bool}:
  {==}
