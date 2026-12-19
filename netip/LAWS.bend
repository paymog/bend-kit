import Base
import ./netip.bend as Netip
import ./prefix-model.bend as PrefixModel
import ./show-roundtrip-proof.bend as Address
import ./hex-canonical-proof.bend as Hex
import ./show-prefix-proof.bend as Prefix
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

law address_roundtrip:
  for a: Netip.Addr
  {Netip.parse(Netip.show(a)) == Some{a} : Maybe<&2, Netip.Addr>}

# The reference chooses the first longest run, suppressing only runs of
# two or more zero groups. IPv4-mapped addresses use dotted notation.
law ipv6_canonical:
  for a: U32
  for b: U32
  for c: U32
  for d: U32
  {Netip.show(Netip.V6{a, b, c, d}) == Address.rfc5952(a, b, c, d) : String}

law hextet_canonical:
  for n: U32
  for fits: N.lt(U32.to_nat(n), L.pow2(16n))
  Hex.HextetCanonical(n, Netip.hex.group(n))

# Prefix's public constructor also permits widths the parser rejects.
law prefix_roundtrip:
  for p: Netip.Prefix
  for width: {Prefix.valid(p) == True{} : Bool}
  {Netip.prefix.parse(Netip.prefix.show(p)) == Some{p} : Maybe<&2, Netip.Prefix>}

law contains_top_bits:
  for p: Netip.Prefix
  for a: Netip.Addr
  {Netip.contains(p, a) == PrefixModel.contains(p, a) : Bool}
