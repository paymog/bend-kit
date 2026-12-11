import Base
import ./notch.bend as Notch
import ./json-line-model.bend as M
import ./json-text-proof.bend as UTF8
import ./json-quote-proof.bend as Quote
import ../json/structure-proof.bend as T
import ../json/list-proof.bend as Wire
import ../json/string-proof.bend as Text
import ../json/value-step-proof.bend as Seg
import ../bytes/append-proof.bend as Str

def Octets() -> Data:
  List<&2, U32>

def Quoted() -> Type:
  @+s: String -> {M.utf8(Notch.quote(s)) == Text.quoted(M.utf8(s), Nil{}) : Octets()}

def quoted(~q: Quoted(), +s: String, +rest: String) ->
    {M.utf8(Notch.quote(s) ++ rest) == Text.quoted(M.utf8(s), M.utf8(rest)) : Octets()}:
  +x = M.utf8(Notch.quote(s))
  +y = M.utf8(rest)
  +s8 = M.utf8(s)
  %Equal.sym(Octets(), M.utf8(Notch.quote(s) ++ rest), List.append(&2, U32, x, y), UTF8.append(Notch.quote(s), rest)) : {_ == Text.quoted(s8, y) : Octets()}
  %Equal.sym(Octets(), x, Text.quoted(s8, Nil{}), q(s)) : {List.append(&2, U32, _, y) == Text.quoted(s8, y) : Octets()}
  Equal.sym(Octets(), Text.quoted(s8, y), List.append(&2, U32, Text.quoted(s8, Nil{}), y), Seg.quoted.app(s8, y))

def value(~q: Quoted(), v: Notch.Value, +rest: String, +out: List<&2, T.Token>, after: {M.utf8(rest) == Wire.render(out) : Octets()}) ->
    {M.utf8(Notch.Value.json(v) ++ rest) == Wire.render(T.emit(M.value(v), True{}, out)) : Octets()}:
  match v:
    case Notch.Str{+s}:
      %after : {M.utf8(Notch.quote(s) ++ rest) == Text.quoted(M.utf8(s), _) : Octets()}
      quoted(~q, s, rest)
    case Notch.Num{+n}:
      +digits = U32.show(n)
      %after :
        {M.utf8(digits ++ rest) == List.append(&2, U32, M.utf8(digits), _) : Octets()}
      UTF8.append(digits, rest)
    case Notch.Flag{True{}}:
      %after : {M.utf8("true" ++ rest) == 116 <> 114 <> 117 <> 101 <> _ : Octets()}
      {==}
    case Notch.Flag{False{}}:
      %after : {M.utf8("false" ++ rest) == 102 <> 97 <> 108 <> 115 <> 101 <> _ : Octets()}
      {==}

def suffix(fs: List<&2, Notch.Field>) -> String:
  Notch.fields.json(fs) ++ "}"

def object_tail(fs: List<&2, Notch.Field>) -> List<&2, T.Token>:
  T.emit(T.ObjectOf{M.fields(fs)}, False{}, Nil{})

def fields(~q: Quoted(), fs: List<&2, Notch.Field>) -> {M.utf8(suffix(fs)) == Wire.render(object_tail(fs)) : Octets()}:
  match fs:
    case Nil{}: {==}
    case Con{Notch.Field{+k, +v}, +later}:
      +rest = suffix(later)
      +vt = Notch.Value.json(v) ++ rest
      +key_tail = ":" ++ vt
      +root = M.utf8(k)
      %value(~q, v, rest, object_tail(later), fields(~q, later)) :
        {M.utf8(suffix(Con{Notch.Field{k, v}, later})) == 44 <> Text.quoted(root, 58 <> _) : Octets()}
      +r0 = ":" ++ (Notch.Value.json(v) ++ Notch.fields.json(later))
      +key = Notch.quote(k)
      %Equal.sym(String, (key ++ r0) ++ "}", key ++ (r0 ++ "}"), Str.append_assoc(key, r0, "}")) :
        {M.utf8("," ++ _) == 44 <> Text.quoted(root, 58 <> M.utf8(vt)) : Octets()}
      %Equal.sym(String, (Notch.Value.json(v) ++ Notch.fields.json(later)) ++ "}", vt, Str.append_assoc(Notch.Value.json(v), Notch.fields.json(later), "}")) :
        {M.utf8("," ++ (Notch.quote(k) ++ (":" ++ _))) == 44 <> Text.quoted(root, 58 <> M.utf8(vt)) : Octets()}
      Equal.cong(Octets(), Octets(), x => 44 <> x, M.utf8(Notch.quote(k) ++ key_tail), Text.quoted(root, 58 <> M.utf8(vt)), quoted(~q, k, key_tail))

def text_member(+k: String, +v: String, rest: String) -> String:
  Notch.quote(k) ++ ":" ++ Notch.quote(v) ++ rest

def text_tokens(+k: String, +v: String, tail: List<&2, T.Token>) -> List<&2, T.Token>:
  T.ScalarOf{T.SText{M.utf8(k)}} <> T.Colon{} <> T.ScalarOf{T.SText{M.utf8(v)}} <> tail

def member(~q: Quoted(), +k: String, +v: String, +rest: String, +tail: List<&2, T.Token>, after: {M.utf8(rest) == Wire.render(tail) : Octets()}) ->
    {M.utf8(text_member(k, v, rest)) == Wire.render(text_tokens(k, v, tail)) : Octets()}:
  +mid = Notch.quote(v) ++ rest
  %value(~q, Notch.Str{v}, rest, tail, after) : {M.utf8(text_member(k, v, rest)) == Text.quoted(M.utf8(k), 58 <> _) : Octets()}
  quoted(~q, k, ":" ++ mid)

def comma(+s: String, +tail: List<&2, T.Token>, after: {M.utf8(s) == Wire.render(tail) : Octets()}) ->
    {M.utf8("," ++ s) == Wire.render(T.Comma{} <> tail) : Octets()}:
  Equal.cong(Octets(), Octets(), v => 44 <> v, M.utf8(s), Wire.render(tail), after)

def payload(~q: Quoted(), +msg: String, +fs: List<&2, Notch.Field>) ->
    {M.utf8(text_member("msg", msg, suffix(fs))) == Wire.render(text_tokens("msg", msg, object_tail(fs))) : Octets()}:
  member(~q, "msg", msg, suffix(fs), object_tail(fs), fields(~q, fs))

def body(~q: Quoted(), +lvl: Notch.Level, +msg: String, +fs: List<&2, Notch.Field>) ->
    {M.utf8(text_member("level", Notch.Level.name(lvl), "," ++ text_member("msg", msg, suffix(fs)))) ==
      Wire.render(text_tokens("level", Notch.Level.name(lvl), T.Comma{} <> text_tokens("msg", msg, object_tail(fs)))) : Octets()}:
  +s = text_member("msg", msg, suffix(fs))
  +t = text_tokens("msg", msg, object_tail(fs))
  member(~q, "level", Notch.Level.name(lvl), "," ++ s, T.Comma{} <> t, comma(s, t, payload(~q, msg, fs)))

def line(~q: Quoted(), t: Maybe<&2, String>, +lvl: Notch.Level, +msg: String, +fs: List<&2, Notch.Field>) ->
    {M.utf8(Notch.render.as(Notch.Json{}, t, lvl, msg, fs)) == Wire.encode(M.expected(Nil{}, t, lvl, msg, fs)) : Octets()}:
  match t:
    case None{}:
      +s = text_member("level", Notch.Level.name(lvl), "," ++ text_member("msg", msg, suffix(fs)))
      +ts = text_tokens("level", Notch.Level.name(lvl), T.Comma{} <> text_tokens("msg", msg, object_tail(fs)))
      Equal.cong(Octets(), Octets(), v => 123 <> v, M.utf8(s), Wire.render(ts), body(~q, lvl, msg, fs))
    case Some{+time}:
      +s = text_member("level", Notch.Level.name(lvl), "," ++ text_member("msg", msg, suffix(fs)))
      +ts = text_tokens("level", Notch.Level.name(lvl), T.Comma{} <> text_tokens("msg", msg, object_tail(fs)))
      +a = Notch.quote("time")
      +b = ":" ++ Notch.quote(time) ++ ","
      +u = text_member("time", time, "," ++ s)
      +out = Wire.render(text_tokens("time", time, T.Comma{} <> ts))
      %Equal.sym(String, (a ++ b) ++ s, a ++ (b ++ s), Str.append_assoc(a, b, s)) : {M.utf8("{" ++ _) == 123 <> out : Octets()}
      %Equal.sym(String, (Notch.quote(time) ++ ",") ++ s, Notch.quote(time) ++ ("," ++ s), Str.append_assoc(Notch.quote(time), ",", s)) :
        {M.utf8("{" ++ (a ++ (":" ++ _))) == 123 <> out : Octets()}
      Equal.cong(Octets(), Octets(), v => 123 <> v, M.utf8(u), out,
        member(~q, "time", time, "," ++ s, T.Comma{} <> ts, comma(s, ts, body(~q, lvl, msg, fs))))

def render(+min: Notch.Level, +ctx: List<&2, Notch.Field>, +t: Maybe<&2, String>, +lvl: Notch.Level,
    +msg: String, +fs: List<&2, Notch.Field>) ->
    {M.utf8(Notch.render(Notch.Logger{min, Notch.Json{}, ctx}, t, lvl, msg, fs)) == Wire.encode(M.expected(ctx, t, lvl, msg, fs)) : Octets()}:
  line(~Quote.quote, t, lvl, msg, List.append(&2, Notch.Field, ctx, fs))
