import Base
import bend-kit-json@0.7.3.3/json.bend as Json
import ../json/hub/validity.bend as Validity
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./json.bend as J
import ./json-reference.bend as Projection
import ./json-valid.bend as Domain
import ./json-hub-proof.bend as Hub

def project(+v: J.Val, h: {Projection.value(J.to_json(v)) == v : J.Val},
    parsed: {Json.parse.bytes(Json.encode.bytes(J.to_json(v))) == Some{J.to_json(v)} : Maybe<&1,Json.Val>}) ->
    {Projection.result(Json.parse.bytes(Json.encode.bytes(J.to_json(v)))) == Some{v} : Maybe<&2,J.Val>}:
  %Equal.sym(Maybe<&1,Json.Val>,Json.parse.bytes(Json.encode.bytes(J.to_json(v))),Some{J.to_json(v)},parsed) :
    {Projection.result(_) == Some{v} : Maybe<&2,J.Val>}
  Equal.cong(J.Val,Maybe<&2,J.Val>,x => Some{x},Projection.value(J.to_json(v)),v,h)

def projected_roundtrip(+v: J.Val, +lim: Nat, +cap: N.le(lim,L.pow2(32n)), domain: Domain.Valid(v,lim),
    ok: Validity.Valid(J.to_json(v),lim), bound: N.lt(Nat.add(Validity.size(J.to_json(v)),3n),lim)) ->
    {Projection.result(Json.parse.bytes(Json.encode.bytes(J.to_json(v)))) == Some{v} : Maybe<&2,J.Val>}:
  project(v,Projection.projection_inverse(v,lim,cap,domain),Hub.roundtrip(J.to_json(v),lim,cap,ok,bound))
