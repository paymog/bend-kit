import Base
import ./base58.bend as B58
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def ok(ok: Bool, +name: String, +got: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("ok " ++ name)
    case False{}:
      IO.die(Unit, 1, name ++ " gave " ++ got)

def hex.of(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case None{}:
      Bytes.new(0)
    case Some{b}:
      b

def shown(m: Maybe<&1, Bytes.Bytes>) -> String:
  match m:
    case None{}:
      "none"
    case Some{b}:
      Bytes.to_hex(b)

# Bitcoin Core src/test/data/base58_encode_decode.json.
def vector(+hex: String, +b58: String) -> IO(Unit):
  do IO<Unit>:
    +e : String = B58.encode.bytes(hex.of(Bytes.from_hex(hex)))
    ok(String.eq(e, b58), "encode " ++ b58, e)
    +d : String = shown(B58.decode.bytes(b58))
    ok(String.eq(d, hex), "decode " ++ b58, d)

def none(+s: String) -> IO(Unit):
  +d = shown(B58.decode.bytes(s))
  ok(String.eq(d, "none"), "rejects " ++ s, d)

def main() -> IO(Unit):
  do IO<Unit>:
    vector("", "")
    vector("61", "2g")
    vector("626262", "a3gV")
    vector("636363", "aPEr")
    vector("73696d706c792061206c6f6e6720737472696e67", "2cFupjhnEsSn59qHXstmK2ffpLv2")
    vector("00eb15231dfceb60925886b67d065299925915aeb172c06647", "1NS17iag9jJgTHD1VXjvLCEnZuQ3rJDE9L")
    vector("516b6fcd0f", "ABnLTmg")
    vector("bf4f89001e670274dd", "3SEo3LWLoPntC")
    vector("572e4794", "3EFU7m")
    vector("ecac89cad93923c02321", "EJDM8drfXA6uyA")
    vector("10c8511e", "Rt5zm")
    vector("00000000000000000000", "1111111111")
    vector("00000000000000000000000000000000000000000000000000000000000000000000000000000000", "1111111111111111111111111111111111111111")
    vector("00000000000000000000000000000000000000000000000000000000000000000000000000000001", "1111111111111111111111111111111111111112")
    vector("0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec39d04c37e71e5d591881f6", "111111111111111111111111111111111111111111111111111111111111111111111111111111111111115TYzLYH1udmLdzCLM")
    vector("000111d38e5fc9071ffcd20b4a763cc9ae4f252bb4e48fd66a835e252ada93ff480d6dd43dc62a641155a5", "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz")
    vector("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff", "1cWB5HCBdLjAuqGGReWE3R3CguuwSjw6RHn39s2yuDRTS5NsBgNiFpWgAnEx6VQi8csexkgYw3mdYrMHr8x9i7aEwP8kZ7vccXWqKDvGv3u1GxFKPuAkn8JCPPGDMf3vMMnbzm6Nh9zh1gcNsMvH3ZNLmP5fSG6DGbbi2tuwMWPthr4boWwCxf7ewSgNQeacyozhKDDQQ1qL5fQFUW52QKUZDZ5fw3KXNQJMcNTcaB723LchjeKun7MuGW5qyCBZYzA1KjofN1gYBV3NqyhQJ3Ns746GNuf9N2pQPmHz4xpnSrrfCvy6TVVz5d4PdrjeshsWQwpZsZGzvbdAdN8MKV5QsBDY")
    vector("271f359e", "zzzzy")
    vector("271f359f", "zzzzz")
    vector("271f35a0", "211111")
    vector("271f35a1", "211112")
    none("0")
    none("O")
    none("I")
    none("l")
    none("3SEo3LWLoPntC ")
    none("3mJr7AoUXx2Wqd\u{ff}")
    IO.print("all base58 checks pass")
