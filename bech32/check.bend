import Base
import ./bech32.bend as B32

def ok(ok: Bool, +name: String, +got: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("ok " ++ name)
    case False{}:
      IO.die(Unit, 1, name ++ " gave " ++ got)

def same(a: B32.Variant, b: B32.Variant) -> Bool:
  match a b:
    case B32.Bech32{} B32.Bech32{}:
      True{}
    case B32.Bech32m{} B32.Bech32m{}:
      True{}
    case _ _:
      False{}

def shown(m: Maybe<&2, B32.Parsed>, +want: B32.Variant) -> String:
  match m:
    case None{}:
      "none"
    case Some{B32.Parsed{+v, +hrp, +data}}:
      Bool.pick(String, same(v, want), B32.encode(v, hrp, data), "wrong variant")

# BIP173 and BIP350 valid strings: each decodes with its variant and encodes back to its lowercase form.
def valid(+v: B32.Variant, +kind: String, +s: String) -> IO(Unit):
  ok(String.eq(shown(B32.decode(s), v), B32.lower(s)), kind ++ " " ++ s, shown(B32.decode(s), v))

def invalid(+s: String) -> IO(Unit):
  ok(String.eq(shown(B32.decode(s), B32.Bech32{}), "none"), "rejects " ++ s, shown(B32.decode(s), B32.Bech32{}))

def main() -> IO(Unit):
  do IO<Unit>:
    valid(B32.Bech32{}, "bech32", "A12UEL5L")
    valid(B32.Bech32{}, "bech32", "a12uel5l")
    valid(B32.Bech32{}, "bech32", "an83characterlonghumanreadablepartthatcontainsthenumber1andtheexcludedcharactersbio1tt5tgs")
    valid(B32.Bech32{}, "bech32", "abcdef1qpzry9x8gf2tvdw0s3jn54khce6mua7lmqqqxw")
    valid(B32.Bech32{}, "bech32", "11qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqc8247j")
    valid(B32.Bech32{}, "bech32", "split1checkupstagehandshakeupstreamerranterredcaperred2y9e3w")
    valid(B32.Bech32{}, "bech32", "?1ezyfcl")
    valid(B32.Bech32m{}, "bech32m", "A1LQFN3A")
    valid(B32.Bech32m{}, "bech32m", "a1lqfn3a")
    valid(B32.Bech32m{}, "bech32m", "an83characterlonghumanreadablepartthatcontainsthetheexcludedcharactersbioandnumber11sg7hg6")
    valid(B32.Bech32m{}, "bech32m", "abcdef1l7aum6echk45nj3s0wdvt2fg8x9yrzpqzd3ryx")
    valid(B32.Bech32m{}, "bech32m", "11llllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllludsr8")
    valid(B32.Bech32m{}, "bech32m", "split1checkupstagehandshakeupstreamerranterredcaperredlc445v")
    valid(B32.Bech32m{}, "bech32m", "?1v759aa")
    invalid(" 1nwldj5")
    invalid("\u{7f}1axkwrx")
    invalid("\u{80}1eym55h")
    invalid("an84characterslonghumanreadablepartthatcontainsthenumber1andtheexcludedcharactersbio1569pvx")
    invalid("pzry9x0s0muk")
    invalid("1pzry9x0s0muk")
    invalid("x1b4n0q5v")
    invalid("li1dgmt3")
    invalid("de1lg7wt\u{ff}")
    invalid("A1G7SGD8")
    invalid("10a06t8")
    invalid("1qzzfhee")
    invalid(" 1xj0phk")
    invalid("\u{7f}1g6xzxy")
    invalid("\u{80}1vctc34")
    invalid("an84characterslonghumanreadablepartthatcontainsthetheexcludedcharactersbioandnumber11d6pts4")
    invalid("qyrz8wqd2c9m")
    invalid("1qyrz8wqd2c9m")
    invalid("y1b0jsk6g")
    invalid("lt1igcx5c0")
    invalid("in1muywd")
    invalid("mm1crxm3i")
    invalid("au1s5cgom")
    invalid("M1VUXWEZ")
    invalid("16plkw9")
    invalid("1p2gdwpf")
    IO.print("all bech32 checks pass")
