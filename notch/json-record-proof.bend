import Base
import ./notch.bend as Notch
import ./json-line-model.bend as M
import ./json-decimal-proof.bend as Num
import ./json-utf8-proof.bend as Utf8
import ../json/list-proof.bend as Wire
import ../json/structure-proof.bend as T
import ../json/value-model.bend as V
import ../encoding/utf8-spec.bend as S

def value(+v: Notch.Value) -> Wire.Value.valid(M.value(v)):
  match v:
    case Notch.Str{s}: Unit{}
    case Notch.Flag{b}: Unit{}
    case Notch.Num{n}: Num.valid(n)

def grammar_fields(+fs: List<&2, Notch.Field>) -> Wire.Value.valid(T.ObjectOf{M.fields(fs)}):
  match fs:
    case Nil{}: Unit{}
    case Con{Notch.Field{k, +w}, +tail}: (value(w), grammar_fields(tail))

def front(+lvl: Notch.Level, +msg: String, +fs: List<&2, T.Field>) -> List<&2, T.Field>:
  T.Field{M.utf8("level"), M.str(Notch.Level.name(lvl))} <> T.Field{M.utf8("msg"), M.str(msg)} <> fs

def grammar_timed(t: Maybe<&2, String>, +fs: List<&2, T.Field>, h: Wire.Value.valid(T.ObjectOf{fs})) ->
    Wire.Value.valid(T.ObjectOf{M.timed(t, fs)}):
  match t:
    case None{}: h
    case Some{s}: (Unit{}, h)

def grammar(+ctx: List<&2, Notch.Field>, +t: Maybe<&2, String>, +lvl: Notch.Level, +msg: String, +fs: List<&2, Notch.Field>) ->
    Wire.Value.valid(M.expected(ctx, t, lvl, msg, fs)):
  +merged = List.append(&2, Notch.Field, ctx, fs)
  grammar_timed(t, front(lvl, msg, M.fields(merged)), (Unit{}, Unit{}, grammar_fields(merged)))

def value_payload(+v: Notch.Value, h: M.value_text(v)) -> V.payloads(M.value(v)):
  match v:
    case Notch.Str{s}: Utf8.text(s, h)
    case Notch.Flag{b}: Unit{}
    case Notch.Num{n}: Num.octets(n)

def payload_fields(+fs: List<&2, Notch.Field>, h: M.fields_text(fs)) -> V.payloads(T.ObjectOf{M.fields(fs)}):
  match fs:
    case Nil{}: Unit{}
    case Con{Notch.Field{+k, +w}, +tail}:
      (hk, hx) = h
      (hv, ht) = hx
      (Utf8.text(k, hk), value_payload(w, hv), payload_fields(tail, ht))

def level(lvl: Notch.Level) -> S.scalars(Notch.Level.name(lvl)):
  match lvl:
    case Notch.Debug{}: (({==}, {==}), ({==}, {==}), ({==}, {==}), ({==}, {==}), ({==}, {==}), Unit{})
    case Notch.Info{}: (({==}, {==}), ({==}, {==}), ({==}, {==}), ({==}, {==}), Unit{})
    case Notch.Warn{}: (({==}, {==}), ({==}, {==}), ({==}, {==}), ({==}, {==}), Unit{})
    case Notch.Error{}: (({==}, {==}), ({==}, {==}), ({==}, {==}), ({==}, {==}), ({==}, {==}), Unit{})

def payload_timed(+t: Maybe<&2, String>, +fs: List<&2, T.Field>, ht: M.optional_text(t), pay: V.payloads(T.ObjectOf{fs})) ->
    V.payloads(T.ObjectOf{M.timed(t, fs)}):
  match t:
    case None{}: pay
    case Some{s}: (Utf8.text("time", (({==}, {==}), ({==}, {==}), ({==}, {==}), ({==}, {==}), Unit{})), Utf8.text(s, ht), pay)

def payload(+ctx: List<&2, Notch.Field>, +t: Maybe<&2, String>, +lvl: Notch.Level, +msg: String, +fs: List<&2, Notch.Field>,
    ht: M.optional_text(t), hm: S.scalars(msg), hf: M.fields_text(List.append(&2, Notch.Field, ctx, fs))) -> V.payloads(M.expected(ctx, t, lvl, msg, fs)):
  +merged = List.append(&2, Notch.Field, ctx, fs)
  +lk = Utf8.text("level", (({==}, {==}), ({==}, {==}), ({==}, {==}), ({==}, {==}), ({==}, {==}), Unit{}))
  +lv = Utf8.text(Notch.Level.name(lvl), level(lvl))
  +mk = Utf8.text("msg", (({==}, {==}), ({==}, {==}), ({==}, {==}), Unit{}))
  payload_timed(t, front(lvl, msg, M.fields(merged)), ht,
    (lk, lv, mk, Utf8.text(msg, hm), payload_fields(merged, hf)))
