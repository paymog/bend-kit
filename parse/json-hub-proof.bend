import Base
import bend-kit-json@0.7.3.3/json.bend as Json
import ../json/hub-proof.bend as Hub
import ../json/hub/validity.bend as Validity
import ../json/number-scan-proof.bend as Modes
import ../json/value-scan-proof.bend as Scan
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def roundtrip(v: Json.Val, +lim: Nat, cap: N.le(lim,L.pow2(32n)), ok: Validity.Valid(v,lim),
    bound: N.lt(Nat.add(Validity.size(v),3n),lim)) ->
    {Json.parse.bytes(Json.encode.bytes(v)) == Some{v} : Maybe<&1,Json.Val>}:
  Hub.finish.with(v,lim,Hub.bridge(v,lim,ok),cap,bound,Modes.Loose{},m => e => Scan.loose(m,0))
