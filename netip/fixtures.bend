# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./netip.bend as Netip

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def show.t2(v: Netip.Addr) -> String:
  match v:
    case Netip.V4{x0}:
      "V4{" ++ U32.show(x0) ++ "}"
    case Netip.V6{x0, x1, x2, x3}:
      "V6{" ++ U32.show(x0) ++ ", " ++ U32.show(x1) ++ ", " ++ U32.show(x2) ++ ", " ++ U32.show(x3) ++ "}"

def show.t1(m: Maybe<&2, Netip.Addr>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t2(x) ++ "}"

def show.t4(v: Netip.Prefix) -> String:
  match v:
    case Netip.Prefix{x0, x1}:
      "Prefix{" ++ show.t2(x0) ++ ", " ++ U32.show(x1) ++ "}"

def show.t3(m: Maybe<&2, Netip.Prefix>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t4(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("ipv4_value", show.t1(Netip.parse("192.0.2.1")), show.t1(Some{Netip.V4{3221225985}}))
    fx("ipv4_invalid_octet", show.t1(Netip.parse("256.0.0.1")), show.t1(None{}))
    fx("ipv4_invalid_leading_zero", show.t1(Netip.parse("192.0.02.1")), show.t1(None{}))
    fx("ipv6_value", show.t1(Netip.parse("2001:0DB8:0:0:0:0:0:1")), show.t1(Some{Netip.V6{536939960, 0, 0, 1}}))
    fx("ipv6_mapped_parse", show.t1(Netip.parse("::ffff:192.0.2.1")), show.t1(Some{Netip.V6{0, 0, 65535, 3221225985}}))
    fx("ipv6_duplicate_compression", show.t1(Netip.parse("1::2::3")), show.t1(None{}))
    fx("ipv6_single_missing_group", show.t1(Netip.parse("1:2:3:4:5:6:7")), show.t1(None{}))
    fx("prefix_bad_v4", show.t3(Netip.prefix.parse("192.0.2.1/33")), show.t3(None{}))
    fx("prefix_bad_v6", show.t3(Netip.prefix.parse("::1/129")), show.t3(None{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 9 fixtures")
