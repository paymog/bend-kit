import Base
import ./LAWS.bend as Laws
import ./prefix-contains-proof.bend as Contains
import ./show-roundtrip-proof.bend as Address
import ./hex-canonical-proof.bend as Hex
import ./show-prefix-proof.bend as Prefix

def Laws.address_roundtrip(a):
  Address.parse(a)

def Laws.ipv6_canonical(a, b, c, d):
  Address.canonical(a, b, c, d)

def Laws.hextet_canonical(n, fits):
  Hex.canonical(n, fits)

def Laws.prefix_roundtrip(p, width):
  Prefix.roundtrip(p, width)

def Laws.contains_top_bits(p, a):
  Contains.contains(p, a)
