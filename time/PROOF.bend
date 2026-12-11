import Base
import ./LAWS.bend as Laws
import ./duration-proof.bend as Duration
import ./duration-assoc-proof.bend as Assoc
import ./duration-capacity-proof.bend as Capacity
import ./duration-neg-proof.bend as Negation
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def Laws.days_epoch():
  {==}

def Laws.days_2000_03_01():
  {==}

def Laws.days_first():
  {==}

def Laws.days_last():
  {==}

def Laws.trip_epoch():
  {==}

def Laws.trip_before_epoch():
  {==}

def Laws.trip_leap_day():
  {==}

def Laws.trip_1900_03_01():
  {==}

def Laws.trip_first():
  {==}

def Laws.trip_last():
  {==}

def Laws.past_last():
  {==}

def Laws.before_first():
  {==}

def Laws.weekday_2000_03_01():
  {==}

def Laws.duration_add_normalized(a,b,ha,hb):
  Duration.add(U32.to_nat(1000000000),L.pow2(32n),{==},{==},Capacity.default(),a,b,ha,hb)

def Laws.duration_add_associative(a,b,c,ha,hb,hc):
  Assoc.assoc(U32.to_nat(1000000000),L.pow2(32n),{==},{==},Capacity.default(),a,b,c,ha,hb,hc)

def Laws.duration_neg_normalized(d,h):
  Negation.neg(U32.to_nat(1000000000),{==},d,h)

def Laws.duration_carry():
  {==}

def Laws.duration_neg():
  {==}

def Laws.duration_to_ms():
  {==}

def Laws.instant_since():
  {==}

def Laws.rfc3339_utc():
  {==}

def Laws.rfc3339_offset():
  {==}

def Laws.rfc3339_lowercase():
  {==}

def Laws.rfc3339_nanos():
  {==}

def Laws.rfc3339_leap_second():
  {==}

def Laws.rfc3339_bad_day():
  {==}

def Laws.rfc3339_no_zone():
  {==}

def Laws.rfc3339_empty_fraction():
  {==}

def Laws.rfc3339_format():
  {==}

def Laws.rfc3339_format_whole():
  {==}

def Laws.rfc3339_format_before_epoch():
  {==}

def Laws.rfc3339_format_nanos():
  {==}

def Laws.http_date_parse():
  {==}

def Laws.http_date_format():
  {==}

def Laws.http_date_not_gmt():
  {==}

def Laws.http_date_bad_month():
  {==}

def Laws.http_date_asctime():
  {==}

def Laws.dst_before():
  {==}

def Laws.dst_after():
  {==}

def Laws.dst_local_before():
  {==}

def Laws.dst_local_after():
  {==}

def Laws.before_first_transition():
  {==}

def Laws.slim_2030_winter():
  {==}

def Laws.slim_2030_summer():
  {==}

def Laws.quoted_julian_leap():
  {==}

def Laws.quoted_julian_summer():
  {==}

def Laws.ordinal_leap_day():
  {==}

def Laws.southern_summer():
  {==}

def Laws.southern_winter():
  {==}

def Laws.extended_transition_hours():
  {==}
