import Base
import ./LAWS.bend as Laws
import ./prefix-contains-proof.bend as Contains
import ./show-roundtrip-proof.bend as Address
import ./hex-canonical-proof.bend as Hex
import ./show-prefix-proof.bend as Prefix

def Laws.ipv4_value():
  {==}

def Laws.address_roundtrip(a):
  Address.parse(a)

def Laws.ipv4_invalid_octet():
  {==}

def Laws.ipv4_invalid_leading_zero():
  {==}

def Laws.ipv6_value():
  {==}

def Laws.ipv6_canonical(a, b, c, d):
  Address.canonical(a, b, c, d)

def Laws.hextet_canonical(n, fits):
  Hex.canonical(n, fits)

def Laws.ipv6_mapped_parse():
  {==}

def Laws.ipv6_duplicate_compression():
  {==}

def Laws.ipv6_single_missing_group():
  {==}

def Laws.prefix_roundtrip(p, width):
  Prefix.roundtrip(p, width)

def Laws.prefix_bad_v4():
  {==}

def Laws.prefix_bad_v6():
  {==}

def Laws.contains_top_bits(p, a):
  Contains.contains(p, a)
