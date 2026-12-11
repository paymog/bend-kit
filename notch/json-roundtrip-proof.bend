import Base
import ./notch.bend as Notch
import ./json-line-model.bend as M
import ./json-fields-proof.bend as Render
import ./json-text-proof.bend as Text
import ./json-record-proof.bend as Record
import ../json/json.bend as Json
import ../json/value-model.bend as V
import ../json/value-scan-proof.bend as Depth
import ../json/structure-proof.bend as T
import ../json/list-proof.bend as Wire
import ../json/scan-proof.bend as Scan
import ../json/number-scan-proof.bend as NumScan
import ../json/roundtrip-proof.bend as Parse
import ../json/writer-proof.bend as Writer
import ../json/encoder-proof.bend as Enc
import ../json/size-proof.bend as Size
import ../encoding/utf8-spec.bend as S
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def packed(w: List<&2, U32>) -> Bytes.Bytes:
  Json.w.done(Writer.feed(w, Json.w.new()))

def parse(+s: String, +m: T.Value, +lim: Nat, +upper: N.le(lim, L.pow2(32n)),
    +pay: V.payloads(m), valid: Wire.Value.valid(m), +fit: N.lt(Nat.add(Scan.len(Wire.encode(m)), 3n), lim),
    repr: {M.utf8(s) == Wire.encode(m) : List<&2, U32>}) ->
    {Json.parse.bytes(Json.utf8(s)) == Some{V.reify(m)} : Maybe<&1, Json.Val>}:
  -from = packed(M.utf8(s))
  -to = packed(Wire.encode(m))
  -enc = Json.encode.bytes(V.reify(m))
  %Text.pack(s) : {Json.parse.bytes(_) == Some{V.reify(m)} : Maybe<&1, Json.Val>}
  %Equal.sym(Bytes.Bytes, from, to, Equal.cong(List<&2, U32>, Bytes.Bytes, packed, M.utf8(s), Wire.encode(m), repr)) :
    {Json.parse.bytes(_) == Some{V.reify(m)} : Maybe<&1, Json.Val>}
  %Equal.sym(Bytes.Bytes, to, enc, Enc.output(m, lim, upper, Size.inputs.of(m, True{}, Nil{}, lim, pay, fit))) :
    {Json.parse.bytes(_) == Some{V.reify(m)} : Maybe<&1, Json.Val>}
  Parse.model.roundtrip(m, valid, pay, lim, upper, fit, NumScan.Loose{}, Depth.loose(m, 0))

def line(+min: Notch.Level, +ctx: List<&2, Notch.Field>, +t: Maybe<&2, String>, +lvl: Notch.Level, +msg: String, +fs: List<&2, Notch.Field>,
    +lim: Nat, upper: N.le(lim, L.pow2(32n)), ht: M.optional_text(t), hm: S.scalars(msg), hf: M.fields_text(List.append(&2, Notch.Field, ctx, fs)),
    size: N.lt(Nat.add(Scan.len(M.utf8(Notch.render(Notch.Logger{min, Notch.Json{}, ctx}, t, lvl, msg, fs))), 3n), lim)) ->
    {Json.parse.bytes(Json.utf8(Notch.render(Notch.Logger{min, Notch.Json{}, ctx}, t, lvl, msg, fs))) == Some{V.reify(M.expected(ctx, t, lvl, msg, fs))} : Maybe<&1, Json.Val>}:
  +s = Notch.render(Notch.Logger{min, Notch.Json{}, ctx}, t, lvl, msg, fs)
  +m = M.expected(ctx, t, lvl, msg, fs)
  +repr = Render.render(min, ctx, t, lvl, msg, fs)
  +fit : N.lt(Nat.add(Scan.len(Wire.encode(m)), 3n), lim) = (%repr : N.lt(Nat.add(Scan.len(_), 3n), lim); size)
  parse(s, m, lim, upper, Record.payload(ctx, t, lvl, msg, fs, ht, hm, hf), Record.grammar(ctx, t, lvl, msg, fs), fit, repr)
