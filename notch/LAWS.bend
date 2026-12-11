import Base
import ./notch.bend as Notch
import ./json-line-model.bend as Model
import ../json/json.bend as Json
import ../json/value-model.bend as Value
import ../json/scan-proof.bend as Scan
import ../encoding/utf8-spec.bend as UTF8
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

law line_filter:
  for +lg: Notch.Logger
  for +t: Maybe<&2, String>
  for +lvl: Notch.Level
  for +msg: String
  for +fields: List<&2, Notch.Field>
  {Notch.line(lg, t, lvl, msg, fields) ==
    Bool.pick(Maybe<&2, String>, Notch.enabled(lg, lvl), Some{Notch.render(lg, t, lvl, msg, fields)}, None{}) : Maybe<&2, String>}

# JSON preserves the ordered members, including duplicate keys. Text inputs
# must contain Unicode scalars and the UTF-8 line must fit packed read-ahead.
law json_roundtrip:
  for +min: Notch.Level
  for +ctx: List<&2, Notch.Field>
  for +t: Maybe<&2, String>
  for +lvl: Notch.Level
  for +msg: String
  for +fs: List<&2, Notch.Field>
  for +lim: Nat
  for upper: N.le(lim, L.pow2(32n))
  for ht: Model.optional_text(t)
  for hm: UTF8.scalars(msg)
  for hf: Model.fields_text(List.append(&2, Notch.Field, ctx, fs))
  for size: N.lt(Nat.add(Scan.len(Model.utf8(Notch.render(Notch.Logger{min, Notch.Json{}, ctx}, t, lvl, msg, fs))), 3n), lim)
  {Json.parse.bytes(Json.utf8(Notch.render(Notch.Logger{min, Notch.Json{}, ctx}, t, lvl, msg, fs))) ==
    Some{Value.reify(Model.expected(ctx, t, lvl, msg, fs))} : Maybe<&1, Json.Val>}

# A logfmt value is quoted when empty or when it has whitespace, control, '=', quote or DEL.
law text_quote:
  {Notch.render(Notch.text(Notch.Debug{}), None{}, Notch.Debug{}, "hi",
    [Notch.str("a", ""), Notch.str("b", "x=y"), Notch.str("c", "é/ok"), Notch.str("d e", "q\""),
     Notch.str("f", "x\u{a0}y"), Notch.str("g", "x\u{2003}y")]) ==
    "level=DEBUG msg=hi a=\"\" b=\"x=y\" c=é/ok \"d e\"=\"q\\\"\" f=\"x\u{a0}y\" g=\"x\u{2003}y\"" : String}


