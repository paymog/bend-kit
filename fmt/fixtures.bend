# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./fmt.bend as Fmt

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def f32(x: U32) -> F32:
  match x:
    case U32{w}:
      F32{w}

def short(x: U32) -> String:
  Fmt.F32.shortest(f32(x))

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # A builder joins its chunks in the order they were added.
    fx("build_order", Fmt.Builder.build(Fmt.Builder.add(Fmt.Builder.add(Fmt.Builder.add( Fmt.Builder.new(), "ab"), ""), "cd")), "abcd")
    # Shortest F32 text, checked against numpy's unique Dragon4 digits.
    fx("short_tenth", Fmt.F32.shortest(0.1), "0.1")
    fx("short_one", Fmt.F32.shortest(1.0), "1.0")
    fx("short_min_subnormal", short(1), "1e-45")
    fx("short_max_subnormal", short(8388607), "1.1754942e-38")
    fx("short_min_normal", short(8388608), "1.1754944e-38")
    fx("short_max", short(2139095039), "3.4028235e+38")
    fx("short_one_ulp", short(1065353217), "1.0000001")
    fx("short_pow2_24", short(1266679808), "16777216.0")
    fx("short_third", short(1051372203), "0.33333334")
    # 2070951.25 sits halfway between 2070951.2 and 2070951.3; the even digit wins.
    fx("short_tie_even", short(1241304378), "2070951.2")
    fx("short_neg", short(3223322624), "-2.5")
    fx("short_plain_top", short(1510874057), "9999999000000000.0")
    fx("short_sci_top", short(1510874058), "1e+16")
    fx("short_plain_bottom", short(953267991), "0.0001")
    fx("short_sci_bottom", short(925353388), "1e-05")
    fx("short_neg_zero", short(2147483648), "-0.0")
    fx("short_neg_inf", short(4286578688), "-inf")

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 18 fixtures")
