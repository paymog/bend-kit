import Base
import ./LAWS.bend as Laws
import ./duration-proof.bend as Duration
import ./duration-assoc-proof.bend as Assoc
import ./duration-capacity-proof.bend as Capacity
import ./duration-neg-proof.bend as Negation
import ./civil-days-proof.bend as Civil
import ./epoch-admission-proof.bend as Epoch
import ./timestamp-roundtrip-proof.bend as Timestamp
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def Laws.civil_day_roundtrip(y,m,d,valid):
  Civil.days(y,m,d,valid)

def Laws.civil_day_admission(days):
  Epoch.admission(days)

def Laws.duration_add_normalized(a,b,ha,hb):
  Duration.add(U32.to_nat(1000000000),L.pow2(32n),{==},{==},Capacity.default(),a,b,ha,hb)

def Laws.duration_add_associative(a,b,c,ha,hb,hc):
  Assoc.assoc(U32.to_nat(1000000000),L.pow2(32n),{==},{==},Capacity.default(),a,b,c,ha,hb,hc)

def Laws.duration_neg_normalized(d,h):
  Negation.neg(U32.to_nat(1000000000),{==},d,h)

def Laws.rfc3339_format_parse(i,civil,valid,repr):
  Timestamp.rfc(i,civil,valid,repr)

def Laws.http_date_format_parse(i,civil,whole,valid,repr):
  Timestamp.http(i,civil,whole,valid,repr)
