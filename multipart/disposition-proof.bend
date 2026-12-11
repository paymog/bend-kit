import Base
import ../bytes/append-proof.bend as Packed
import ./multipart.bend as Mp
import ./escape-proof.bend as Escape
import ./quoted-proof.bend as Quoted

def quoted(+content: String, +key: String, +acc: List<&2, Mp.Param>, +rest: String, clean: Quoted.Plain(content)) ->
    {Mp.params.go((content ++ "\"") ++ rest, Mp.PS{Mp.PQuo{}, key, SNil{}, acc}) ==
      Mp.params.go(rest, Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, Con{Mp.Param{String.reverse(key), content}, acc}}) : Mp.PS}:
  +scan : Mp.PS = Mp.PS{Mp.PQuo{}, key, SNil{}, acc}
  +rev = String.reverse(content)
  +end : Mp.PS = Mp.PS{Mp.PQuo{}, key, rev, acc}
  +named = Mp.params.go(rest, Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, Con{Mp.Param{String.reverse(key), content}, acc}})
  %Equal.sym(String, (content ++ "\"") ++ rest, content ++ ("\"" ++ rest), Packed.append_assoc(content, "\"", rest)) :
    {Mp.params.go(_, scan) == named : Mp.PS}
  %Equal.sym(Mp.PS, Mp.params.go(content ++ ("\"" ++ rest), scan), Mp.params.go("\"" ++ rest, end), Quoted.go(content, "\"" ++ rest, key, SNil{}, acc, clean)) :
    {_ == named : Mp.PS}
  %Escape.undo_reverse(content, SNil{}) :
    {Mp.params.go(rest, Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, Con{Mp.Param{String.reverse(key), String.reverse(rev)}, acc}}) ==
      Mp.params.go(rest, Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, Con{Mp.Param{String.reverse(key), _}, acc}}) : Mp.PS}
  {==}

def filename.params(f: Maybe<&2, String>, +acc: List<&2, Mp.Param>) -> List<&2, Mp.Param>:
  match f:
    case None{}: acc
    case Some{v}: Con{Mp.Param{"filename", Mp.esc(v)}, acc}

def FilenameSafe(f: Maybe<&2, String>) -> Type:
  match f:
    case None{}: Unit
    case Some{s}: Quoted.NoSlash(s)

def filename(f: Maybe<&2, String>, +acc: List<&2, Mp.Param>, h: FilenameSafe(f)) ->
    {Mp.params.go(Mp.enc.fname(f), Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, acc}) ==
      Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, filename.params(f, acc)} : Mp.PS}:
  match f:
    case None{}: {==}
    case Some{+f}:
      +name = Mp.esc(f)
      %Equal.sym(String, ("; filename=\"" ++ name) ++ "\"", "; filename=\"" ++ (name ++ "\""), Packed.append_assoc("; filename=\"", name, "\"")) :
        {Mp.params.go(_, Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, acc}) == Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, Con{Mp.Param{"filename", name}, acc}} : Mp.PS}
      %Packed.append_nil(name ++ "\"") :
        {Mp.params.go(_, Mp.PS{Mp.PQuo{}, "emanelif", SNil{}, acc}) == Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, Con{Mp.Param{"filename", name}, acc}} : Mp.PS}
      quoted(name, "emanelif", acc, SNil{}, Quoted.escaped(f, h))

def params_text(+s: String, +f: Maybe<&2, String>) -> String:
  " name=\"" ++ Mp.esc(s) ++ "\"" ++ Mp.enc.fname(f)

def scanned(+s: String, +f: Maybe<&2, String>, clean: Quoted.NoSlash(s), file: FilenameSafe(f)) ->
    {Mp.params.go(params_text(s, f), Mp.PS{Mp.PKey{}, SNil{}, SNil{}, Nil{}}) ==
      Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, filename.params(f, Con{Mp.Param{"name", Mp.esc(s)}, Nil{}})} : Mp.PS}:
  +name = Mp.esc(s)
  +tail = Mp.enc.fname(f)
  +state : Mp.PS = Mp.PS{Mp.PQuo{}, "eman", SNil{}, Nil{}}
  +acc : List<&2, Mp.Param> = Con{Mp.Param{"name", name}, Nil{}}
  +out : Mp.PS = Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, filename.params(f, acc)}
  %Packed.append_assoc(name, "\"", tail) : {Mp.params.go(_, state) == out : Mp.PS}
  %Equal.sym(Mp.PS, Mp.params.go((name ++ "\"") ++ tail, state), Mp.params.go(tail, Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, acc}), quoted(name, "eman", Nil{}, tail, Quoted.escaped(s, clean))) :
    {_ == out : Mp.PS}
  filename(f, acc, file)

def NameSafe(s: String) -> Type:
  Quoted.NoSlash(s) & Escape.Unambiguous(s, SNil{})

def FileSafe(f: Maybe<&2, String>) -> Type:
  match f:
    case None{}: Unit
    case Some{s}: NameSafe(s)

def fields(f: Maybe<&2, String>, +s: String, +ct: Maybe<&2, String>, safe_name: NameSafe(s), safe_file: FileSafe(f)) ->
    {Mp.head.disp(("form-data", params_text(s, f)), ct) == Done{Mp.Head{s, f, ct}} : Result<&1, &1, String, Mp.Item>}:
  match f:
    case None{}:
      (slash, clean) = safe_name
      +st : Mp.PS = Mp.PS{Mp.PKey{}, SNil{}, SNil{}, Nil{}}
      +out : Mp.PS = Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, Con{Mp.Param{"name", Mp.esc(s)}, Nil{}}}
      %Equal.sym(Mp.PS, Mp.params.go(params_text(s, None{}), st), out, scanned(s, None{}, slash, Unit{})) :
        {Mp.head.form(True{}, List.reverse(&2, Mp.Param, Mp.params.end(_)), ct) == Done{Mp.Head{s, None{}, ct}} : Result<&1, &1, String, Mp.Item>}
      %Equal.sym(String, Mp.unesc(Mp.esc(s)), s, Escape.unesc_esc(s, clean)) :
        {Done{Mp.Head{_, None{}, ct}} == Done{Mp.Head{s, None{}, ct}} : Result<&1, &1, String, Mp.Item>}
      {==}
    case Some{+f}:
      (slash, clean) = safe_name
      (no_slash, plain) = safe_file
      +st : Mp.PS = Mp.PS{Mp.PKey{}, SNil{}, SNil{}, Nil{}}
      +out : Mp.PS = Mp.PS{Mp.PSkip{}, SNil{}, SNil{}, Con{Mp.Param{"filename", Mp.esc(f)}, Con{Mp.Param{"name", Mp.esc(s)}, Nil{}}}}
      %Equal.sym(Mp.PS, Mp.params.go(params_text(s, Some{f}), st), out, scanned(s, Some{f}, slash, no_slash)) :
        {Mp.head.form(True{}, List.reverse(&2, Mp.Param, Mp.params.end(_)), ct) == Done{Mp.Head{s, Some{f}, ct}} : Result<&1, &1, String, Mp.Item>}
      %Equal.sym(String, Mp.unesc(Mp.esc(s)), s, Escape.unesc_esc(s, clean)) :
        {Done{Mp.Head{_, Some{Mp.unesc(Mp.esc(f))}, ct}} == Done{Mp.Head{s, Some{f}, ct}} : Result<&1, &1, String, Mp.Item>}
      %Equal.sym(String, Mp.unesc(Mp.esc(f)), f, Escape.unesc_esc(f, plain)) :
        {Done{Mp.Head{s, Some{_}, ct}} == Done{Mp.Head{s, Some{f}, ct}} : Result<&1, &1, String, Mp.Item>}
      {==}
