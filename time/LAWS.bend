import Base
import bend-kit-int@0.3.0.0/int.bend as Int
import ./pure.bend as Time
import ./duration-proof.bend as Duration
import ./epoch-admission-proof.bend as Epoch
import ./timestamp-roundtrip-proof.bend as Timestamp

def date(y: U32, m: U32, d: U32) -> Time.Date:
  Time.Date{y, m, d}

law civil_day_roundtrip:
  for +y: U32
  for +m: U32
  for +d: U32
  for valid: {Time.Date.valid(date(y,m,d)) == True{} : Bool}
  {Time.Date.of_days(Time.Date.to_days(date(y,m,d))) == Some{date(y,m,d)} : Maybe<&2,Time.Date>}

law civil_day_admission:
  for +days: Int.I64
  {Epoch.present(Time.Date.of_days(days)) == Epoch.accepts(days,Epoch.lower(),Epoch.upper()) : Bool}

# Durations keep nanos in 0..10^9 - 1.
law duration_add_normalized:
  for +a: Time.Duration
  for +b: Time.Duration
  for ha: Duration.below(U32.to_nat(1000000000),a)
  for hb: Duration.below(U32.to_nat(1000000000),b)
  Duration.below(U32.to_nat(1000000000),Time.Duration.add(a,b))

law duration_add_associative:
  for +a: Time.Duration
  for +b: Time.Duration
  for +c: Time.Duration
  for ha: Duration.below(U32.to_nat(1000000000),a)
  for hb: Duration.below(U32.to_nat(1000000000),b)
  for hc: Duration.below(U32.to_nat(1000000000),c)
  {Time.Duration.add(Time.Duration.add(a,b),c) == Time.Duration.add(a,Time.Duration.add(b,c)) : Time.Duration}

law duration_neg_normalized:
  for +d: Time.Duration
  for h: Duration.below(U32.to_nat(1000000000),d)
  Duration.below(U32.to_nat(1000000000),Time.Duration.neg(d))

# In range means representable by a valid UTC civil date and time.
law rfc3339_format_parse:
  for +i: Time.Instant
  for +civil: Time.DateTime
  for valid: {Time.DateTime.valid(civil) == True{} : Bool}
  for repr: {i == Time.DateTime.to_instant(civil) : Time.Instant}
  {Timestamp.parse(~Time.rfc3339.parse,Time.rfc3339(i)) == Some{i} : Maybe<&2,Time.Instant>}

# IMF-fixdate has whole-second precision.
law http_date_format_parse:
  for +i: Time.Instant
  for +civil: Time.DateTime
  for whole: {Timestamp.nanos(civil) == 0 : U32}
  for valid: {Time.DateTime.valid(civil) == True{} : Bool}
  for repr: {i == Time.DateTime.to_instant(civil) : Time.Instant}
  {Timestamp.parse(~Time.http_date.parse,Time.http_date(i)) == Some{i} : Maybe<&2,Time.Instant>}
