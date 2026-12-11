import Base
import ./notch.bend as Notch
import ./json-line-model.bend as M
import ./json-text-proof.bend as UTF8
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
