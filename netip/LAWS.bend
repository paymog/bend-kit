import Base
import ./netip.bend as Netip
import ./prefix-model.bend as PrefixModel
import ./show-roundtrip-proof.bend as Address
import ./hex-canonical-proof.bend as Hex
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

law ipv4_value:
  {Netip.parse("192.0.2.1") == Some{Netip.V4{3221225985}} : Maybe<&2, Netip.Addr>}

law address_roundtrip:
  for a: Netip.Addr
  {Netip.parse(Netip.show(a)) == Some{a} : Maybe<&2, Netip.Addr>}

law ipv4_invalid_octet:
  {Netip.parse("256.0.0.1") == None{} : Maybe<&2, Netip.Addr>}

law ipv4_invalid_leading_zero:
  {Netip.parse("192.0.02.1") == None{} : Maybe<&2, Netip.Addr>}

law ipv6_value:
  {Netip.parse("2001:0DB8:0:0:0:0:0:1") == Some{Netip.V6{536939960, 0, 0, 1}} : Maybe<&2, Netip.Addr>}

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

law ipv6_mapped_parse:
  {Netip.parse("::ffff:192.0.2.1") == Some{Netip.V6{0, 0, 65535, 3221225985}} : Maybe<&2, Netip.Addr>}

law ipv6_duplicate_compression:
  {Netip.parse("1::2::3") == None{} : Maybe<&2, Netip.Addr>}

law ipv6_single_missing_group:
  {Netip.parse("1:2:3:4:5:6:7") == None{} : Maybe<&2, Netip.Addr>}

law prefix_v4:
  {Netip.prefix.parse("192.0.2.1/24") == Some{Netip.Prefix{Netip.V4{3221225985}, 24}} : Maybe<&2, Netip.Prefix>}

law prefix_v6:
  {Netip.prefix.parse("2001:db8::1/126") == Some{Netip.Prefix{Netip.V6{536939960, 0, 0, 1}, 126}} : Maybe<&2, Netip.Prefix>}

law prefix_bad_v4:
  {Netip.prefix.parse("192.0.2.1/33") == None{} : Maybe<&2, Netip.Prefix>}

law prefix_bad_v6:
  {Netip.prefix.parse("::1/129") == None{} : Maybe<&2, Netip.Prefix>}

law prefix_canonical:
  {Netip.prefix.show(Netip.Prefix{Netip.V6{536939960, 0, 0, 1}, 126}) == "2001:db8::1/126" : String}

law contains_top_bits:
  for p: Netip.Prefix
  for a: Netip.Addr
  {Netip.contains(p, a) == PrefixModel.contains(p, a) : Bool}
