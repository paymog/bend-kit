# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import bend-kit-int@0.3.1.0/int.bend as Int
import bend-kit-bytes@0.4.1.0/bytes.bend as Bytes
import ./pure.bend as Time

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def u(x: U32) -> Int.I64:
  Int.I64.from_u32(x)

def neg(x: U32) -> Int.I64:
  Int.I64.neg(Int.I64.from_u32(x))

def at(s: Int.I64) -> Time.Instant:
  Time.Instant{s, 0}

def date(y: U32, m: U32, d: U32) -> Time.Date:
  Time.Date{y, m, d}

# A TZif version 2 fixture for America/New_York around 2024: transitions at
# 2023-11-05T06:00Z (EST), 2024-03-10T07:00Z (EDT), and 2024-11-03T06:00Z (EST).
def ny.of(m: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, Time.Zone>:
  match m:
    case None{}:
      None{}
    case Some{b}:
      Time.tzif.parse(b)

def ny() -> Maybe<&2, Time.Zone>:
  ny.of(Bytes.from_hex("545a696632000000000000000000000000000000000000000000000000000000000000000000000100000004ffffb9b0000045535400545a6966320000000000000000000000000000000000000000000000000000000000000300000002000000080000000065472f600000000065ed5a700000000067271160000100ffffb9b00000ffffc7c0010445535400454454000a455354354544542c4d332e322e302c4d31312e312e300a"))

# The New York fixture with a transition count of 2147483647 in its first header.
def false_count() -> Bool:
  Maybe.is_none(&2, Time.Zone, ny.of(Bytes.from_hex("545a6966320000000000000000000000000000000000000000000000000000007fffffff0000000100000004ffffb9b0000045535400545a6966320000000000000000000000000000000000000000000000000000000000000300000002000000080000000065472f600000000065ed5a700000000067271160000100ffffb9b00000ffffc7c0010445535400454454000a455354354544542c4d332e322e302c4d31312e312e300a")))

# A slim TZif file with its last explicit transition in November 2007.
def slim() -> Maybe<&2, Time.Zone>:
  ny.of(Bytes.from_hex("545a696632000000000000000000000000000000000000000000000000000000000000000000000200000008ffffb9b00000ffffc7c001044553540045445400545a6966320000000000000000000000000000000000000000000000000000000000000200000002000000080000000045f3a8f000000000472d5fe00100ffffb9b00000ffffc7c0010445535400454454000a455354354544542c4d332e322e302c4d31312e312e300a"))

def ny.type(m: Maybe<&2, Time.Zone>, s: Int.I64) -> Maybe<&2, Time.Ttype>:
  match m:
    case None{}:
      None{}
    case Some{z}:
      Time.Zone.at(z, at(s))

def ny.local(m: Maybe<&2, Time.Zone>, s: Int.I64) -> Maybe<&2, Time.DateTime>:
  match m:
    case None{}:
      None{}
    case Some{z}:
      Time.Zone.local(z, at(s))

def local(y: U32, mo: U32, d: U32, h: U32, mi: U32, s: U32) -> Maybe<&2, Time.DateTime>:
  Some{Time.DateTime{date(y, mo, d), h, mi, s, 0}}

def rule.type(tz: String, s: Int.I64) -> Maybe<&2, Time.Ttype>:
  Time.Zone.at(Time.Zone{Nil{}, [Time.Ttype{u(0), False{}, "UTC"}], tz}, at(s))

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t1(v: Int.I64) -> String:
  Int.I64.show(v)

def show.t2(v: Time.Duration) -> String:
  match v:
    case Time.Duration{x0, x1}:
      "Duration{" ++ show.t1(x0) ++ ", " ++ U32.show(x1) ++ "}"

def show.t4(v: Time.Instant) -> String:
  match v:
    case Time.Instant{x0, x1}:
      "Instant{" ++ show.t1(x0) ++ ", " ++ U32.show(x1) ++ "}"

def show.t3(m: Maybe<&2, Time.Instant>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t4(x) ++ "}"

def show.t5(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.str(x) ++ "}"

def show.t7(v: Time.Ttype) -> String:
  match v:
    case Time.Ttype{x0, x1, x2}:
      "Ttype{" ++ show.t1(x0) ++ ", " ++ Bool.show(x1) ++ ", " ++ show.str(x2) ++ "}"

def show.t6(m: Maybe<&2, Time.Ttype>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t7(x) ++ "}"

def show.t10(v: Time.Date) -> String:
  match v:
    case Time.Date{x0, x1, x2}:
      "Date{" ++ U32.show(x0) ++ ", " ++ U32.show(x1) ++ ", " ++ U32.show(x2) ++ "}"

def show.t9(v: Time.DateTime) -> String:
  match v:
    case Time.DateTime{x0, x1, x2, x3, x4}:
      "DateTime{" ++ show.t10(x0) ++ ", " ++ U32.show(x1) ++ ", " ++ U32.show(x2) ++ ", " ++ U32.show(x3) ++ ", " ++ U32.show(x4) ++ "}"

def show.t8(m: Maybe<&2, Time.DateTime>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t9(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # Days since 1970-01-01, and back.
    fx("days_epoch", show.t1(Time.Date.to_days(date(1970, 1, 1))), show.t1(u(0)))
    fx("days_2000_03_01", show.t1(Time.Date.to_days(date(2000, 3, 1))), show.t1(u(11017)))
    fx("days_first", show.t1(Time.Date.to_days(date(0, 1, 1))), show.t1(neg(719528)))
    fx("days_last", show.t1(Time.Date.to_days(date(9999, 12, 31))), show.t1(u(2932896)))
    # 1970-01-01 was a Thursday; 2000-03-01 a Wednesday.
    fx("weekday_2000_03_01", U32.show(Time.Date.weekday(date(2000, 3, 1))), U32.show(3))
    fx("duration_carry", show.t2(Time.Duration.add(Time.Duration{u(1), 600000000}, Time.Duration{u(0), 600000000})), show.t2(Time.Duration{u(2), 200000000}))
    fx("duration_neg", show.t2(Time.Duration.neg(Time.Duration{u(0), 500000000})), show.t2(Time.Duration{neg(1), 500000000}))
    fx("duration_to_ms", show.t1(Time.Duration.to_ms(Time.Duration{neg(1), 500000000})), show.t1(neg(500)))
    fx("instant_since", show.t2(Time.Instant.since(at(u(10)), Time.Instant{u(12), 250000000})), show.t2(Time.Duration{neg(3), 750000000}))
    # RFC 3339 (§5.8 examples).
    fx("rfc3339_offset", show.t3(Time.rfc3339.parse("1996-12-19T16:39:57-08:00")), show.t3(Some{at(u(851042397))}))
    fx("rfc3339_lowercase", show.t3(Time.rfc3339.parse("1985-04-12t23:20:50.52z")), show.t3(Some{Time.Instant{u(482196050), 520000000}}))
    fx("rfc3339_nanos", show.t3(Time.rfc3339.parse("1970-01-01T00:00:00.1234567891+00:00")), show.t3(Some{Time.Instant{u(0), 123456789}}))
    fx("rfc3339_leap_second", show.t3(Time.rfc3339.parse("1990-12-31T23:59:60Z")), show.t3(None{}))
    fx("rfc3339_bad_day", show.t3(Time.rfc3339.parse("2023-02-29T00:00:00Z")), show.t3(None{}))
    fx("rfc3339_no_zone", show.t3(Time.rfc3339.parse("2023-02-28T00:00:00")), show.t3(None{}))
    fx("rfc3339_empty_fraction", show.t3(Time.rfc3339.parse("2023-02-28T00:00:00.Z")), show.t3(None{}))
    fx("rfc3339_format", show.t5(Time.rfc3339(Time.Instant{u(482196050), 520000000})), show.t5(Some{"1985-04-12T23:20:50.52Z"}))
    # HTTP-date (RFC 9110 §5.6.7 example).
    fx("http_date_format", show.t5(Time.http_date(at(u(784111777)))), show.t5(Some{"Sun, 06 Nov 1994 08:49:37 GMT"}))
    fx("http_date_not_gmt", show.t3(Time.http_date.parse("Sun, 06 Nov 1994 08:49:37 UTC")), show.t3(None{}))
    fx("http_date_bad_month", show.t3(Time.http_date.parse("Sun, 06 Now 1994 08:49:37 GMT")), show.t3(None{}))
    fx("http_date_asctime", show.t3(Time.http_date.parse("Sun Nov  6 08:49:37 1994")), show.t3(None{}))
    # The last second of EST, and the first of EDT: clocks go from 01:59:59 to 03:00:00.
    fx("dst_before", show.t6(ny.type(ny(), u(1710053999))), show.t6(Some{Time.Ttype{neg(18000), False{}, "EST"}}))
    fx("dst_after", show.t6(ny.type(ny(), u(1710054000))), show.t6(Some{Time.Ttype{neg(14400), True{}, "EDT"}}))
    fx("dst_local_before", show.t8(ny.local(ny(), u(1710053999))), show.t8(local(2024, 3, 10, 1, 59, 59)))
    fx("dst_local_after", show.t8(ny.local(ny(), u(1710054000))), show.t8(local(2024, 3, 10, 3, 0, 0)))
    # Before the first transition, type 0 holds.
    fx("before_first_transition", show.t6(ny.type(ny(), u(0))), show.t6(Some{Time.Ttype{neg(18000), False{}, "EST"}}))
    fx("slim_2030_winter", show.t6(ny.type(slim(), u(1893456000))), show.t6(Some{Time.Ttype{neg(18000), False{}, "EST"}}))
    fx("tzif_false_count", Bool.show(false_count()), "True")
    fx("slim_2030_summer", show.t6(ny.type(slim(), u(1909094400))), show.t6(Some{Time.Ttype{neg(14400), True{}, "EDT"}}))
    fx("quoted_julian_leap", show.t6(rule.type("<+03>-3<+04>-4,J60/0,J300/0", u(1961625600))), show.t6(Some{Time.Ttype{u(10800), False{}, "+03"}}))
    fx("quoted_julian_summer", show.t6(rule.type("<+03>-3<+04>-4,J60/0,J300/0", u(1961712000))), show.t6(Some{Time.Ttype{u(14400), True{}, "+04"}}))
    fx("ordinal_leap_day", show.t6(rule.type("STD0DST,59/0,300/0", u(1961625600))), show.t6(Some{Time.Ttype{u(3600), True{}, "DST"}}))
    fx("southern_summer", show.t6(rule.type("AEST-10AEDT-11,M10.1.0,M4.1.0", u(1893456000))), show.t6(Some{Time.Ttype{u(39600), True{}, "AEDT"}}))
    fx("southern_winter", show.t6(rule.type("AEST-10AEDT-11,M10.1.0,M4.1.0", u(1909094400))), show.t6(Some{Time.Ttype{u(36000), False{}, "AEST"}}))
    fx("extended_transition_hours", show.t6(rule.type("STD0DST,J1/-167:59:59,J2/167:59:59", u(1893456000))), show.t6(Some{Time.Ttype{u(3600), True{}, "DST"}}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 35 fixtures")
