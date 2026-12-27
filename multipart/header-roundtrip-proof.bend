import Base
import ../bytes/append-proof.bend as Packed
import ./multipart.bend as Mp
import ./header-text-proof.bend as Text
import ./disposition-proof.bend as Disp

def value(+s: String, +f: Maybe<&2, String>) -> String:
  "form-data;" ++ Disp.params_text(s, f)

def block(+s: String, +f: Maybe<&2, String>, ct: Maybe<&2, String>) -> String:
  match ct:
    case None{}: "Content-Disposition: " ++ value(s, f)
    case Some{c}: "Content-Disposition: " ++ (value(s, f) ++ ("\r\nContent-Type: " ++ c))

def right_quote(+p: String, +s: String) -> {String.trim_end(p ++ (s ++ "\"")) == p ++ (s ++ "\"") : String}:
  %Packed.append_assoc(p, s, "\"") : {String.trim_end(_) == _ : String}
  Text.trim_end_byte(p ++ s, 34, {==})

def trim_filename(+p: String, +n: String, +f: String) ->
    {String.trim_end(p ++ (n ++ ("\"; filename=\"" ++ (f ++ "\"")))) == p ++ (n ++ ("\"; filename=\"" ++ (f ++ "\""))) : String}:
  +middle : String = "\"; filename=\""
  %Packed.append_assoc(n, middle, f ++ "\"") : {String.trim_end(p ++ _) == p ++ _ : String}
  %Packed.append_assoc(p, n ++ middle, f ++ "\"") : {String.trim_end(_) == _ : String}
  right_quote(p ++ (n ++ middle), f)

def trimmed(f: Maybe<&2, String>, +s: String) -> {String.trim_end(value(s, f)) == value(s, f) : String}:
  match f:
    case None{}: right_quote("form-data; name=\"", Mp.esc(s))
    case Some{+f}: trim_filename("form-data; name=\"", Mp.esc(s), Mp.esc(f))

def trimmed_fast(+s: String, +f: Maybe<&2, String>) -> {Mp.trim_end(value(s, f)) == value(s, f) : String}:
  Equal.trans(String, Mp.trim_end(value(s, f)), String.trim_end(value(s, f)), value(s, f), Text.trim_end_same(value(s, f)), trimmed(f, s))

def disp_line_lf(f: Maybe<&2, String>, +n: String) -> Text.NoByte("Content-Disposition: " ++ value(n, f), 10):
  match f:
    case None{}:
      +start : String = "Content-Disposition: form-data; name=\""
      +name = Mp.esc(n)
      +quote : String = "\""
      Text.no_byte_append(start, name ++ quote, 10, Text.no_byte_lit(start, 10, {==}),
        Text.no_byte_append(name, quote, 10, Text.escaped_line(n), Text.no_byte_lit(quote, 10, {==})))
    case Some{+f}:
      +start : String = "Content-Disposition: form-data; name=\""
      +name = Mp.esc(n)
      +quote : String = "\""
      +middle : String = "\"; filename=\""
      +end = Mp.esc(f) ++ quote
      Text.no_byte_append(start, name ++ (middle ++ end), 10, Text.no_byte_lit(start, 10, {==}),
        Text.no_byte_append(name, middle ++ end, 10, Text.escaped_line(n),
          Text.no_byte_append(middle, end, 10, Text.no_byte_lit(middle, 10, {==}),
            Text.no_byte_append(Mp.esc(f), quote, 10, Text.escaped_line(f), Text.no_byte_lit(quote, 10, {==})))))

def lf_with_cr(+s: String, h: Text.NoByte(s, 10)) -> Text.NoByte(s ++ "\r", 10):
  Text.no_byte_append(s, "\r", 10, h, Text.no_byte_lit("\r", 10, {==}))

def CD(+n: String, +f: Maybe<&2, String>, +ct: Maybe<&2, String>, h: Disp.NameSafe(n), hf: Disp.FileSafe(f)) ->
    {Mp.head.meta((Some{value(n, f)}, ct)) == Done{Mp.Head{n, f, ct}} : Result<&1, &1, String, Mp.Item>}:
  Disp.fields(f, n, ct, h, hf)

def bare(+n: String, +f: Maybe<&2, String>, h: Disp.NameSafe(n), hf: Disp.FileSafe(f)) ->
    {Mp.head.parse(block(n, f, None{})) == Done{Mp.Head{n, f, None{}}} : Result<&1, &1, String, Mp.Item>}:
  +s = block(n, f, None{})
  %Equal.sym(List<&2, String>, String.split(s, Chr{10}), Con{s, Nil{}}, Text.unsplit(s, 10, disp_line_lf(f, n))) :
    {Mp.head.meta(Mp.meta.go(_, (None{}, None{}))) == Done{Mp.Head{n, f, None{}}} : Result<&1, &1, String, Mp.Item>}
  %Equal.sym(String, Mp.trim_end(value(n, f)), value(n, f), trimmed_fast(n, f)) :
    {Mp.head.meta((Some{_}, None{})) == Done{Mp.Head{n, f, None{}}} : Result<&1, &1, String, Mp.Item>}
  CD(n, f, None{}, h, hf)

def CTypeSafe(ct: Maybe<&2, String>) -> Type:
  match ct:
    case None{}: Unit
    case Some{+c}: Text.NoByte(c, 10) & {String.trim(c) == c : String}

def typed(+n: String, +f: Maybe<&2, String>, +ctype: String, h: Disp.NameSafe(n), hf: Disp.FileSafe(f), hc: CTypeSafe(Some{ctype})) ->
    {Mp.head.parse(block(n, f, Some{ctype})) == Done{Mp.Head{n, f, Some{ctype}}} : Result<&1, &1, String, Mp.Item>}:
  (lf, trim) = hc
  +s = block(n, f, None{})
  +cd = s ++ "\r"
  +type_prefix : String = "Content-Type: "
  +ct = type_prefix ++ ctype
  +v = value(n, f)
  %Packed.append_assoc(s, "\r", SCon{Chr{10}, ct}) :
    {Mp.head.meta(Mp.meta.go(String.split(_, Chr{10}), (None{}, None{}))) == Done{Mp.Head{n, f, Some{ctype}}} : Result<&1, &1, String, Mp.Item>}
  %Equal.sym(List<&2, String>, String.split(cd ++ SCon{Chr{10}, ct}, Chr{10}), Con{cd, String.split(ct, Chr{10})}, Text.split_first(cd, ct, 10, lf_with_cr(s, disp_line_lf(f, n)))) :
    {Mp.head.meta(Mp.meta.go(_, (None{}, None{}))) == Done{Mp.Head{n, f, Some{ctype}}} : Result<&1, &1, String, Mp.Item>}
  %Equal.sym(List<&2, String>, String.split(ct, Chr{10}), Con{ct, Nil{}}, Text.unsplit(ct, 10, Text.no_byte_append(type_prefix, ctype, 10, Text.no_byte_lit(type_prefix, 10, {==}), lf))) :
    {Mp.head.meta(Mp.meta.go(Con{cd, _}, (None{}, None{}))) == Done{Mp.Head{n, f, Some{ctype}}} : Result<&1, &1, String, Mp.Item>}
  %Equal.sym(String, Mp.trim_end(v ++ "\r"), String.trim_end(v), Equal.trans(String, Mp.trim_end(v ++ "\r"), String.trim_end(v ++ "\r"), String.trim_end(v), Text.trim_end_same(v ++ "\r"), Text.trim_end_cr(v))) :
    {Mp.head.meta((Some{_}, Some{Mp.trim(ctype)})) == Done{Mp.Head{n, f, Some{ctype}}} : Result<&1, &1, String, Mp.Item>}
  %Equal.sym(String, String.trim_end(v), v, trimmed(f, n)) :
    {Mp.head.meta((Some{_}, Some{Mp.trim(ctype)})) == Done{Mp.Head{n, f, Some{ctype}}} : Result<&1, &1, String, Mp.Item>}
  %Equal.sym(String, Mp.trim(ctype), ctype, Equal.trans(String, Mp.trim(ctype), String.trim(ctype), ctype, Text.trim_end_same(String.trim_start(ctype)), trim)) :
    {Mp.head.meta((Some{v}, Some{_})) == Done{Mp.Head{n, f, Some{ctype}}} : Result<&1, &1, String, Mp.Item>}
  CD(n, f, Some{ctype}, h, hf)

def parse(ct: Maybe<&2, String>, +n: String, +f: Maybe<&2, String>, h: Disp.NameSafe(n), hf: Disp.FileSafe(f), hc: CTypeSafe(ct)) ->
    {Mp.head.parse(block(n, f, ct)) == Done{Mp.Head{n, f, ct}} : Result<&1, &1, String, Mp.Item>}:
  match ct:
    case None{}: bare(n, f, h, hf)
    case Some{c}: typed(n, f, c, h, hf, hc)

def boundary_line(+b: String) -> String:
  "--" ++ b ++ "\r\n"

def after_disposition(+n: String, +f: Maybe<&2, String>, +tail: String) ->
    {block(n, f, None{}) ++ tail ==
      "Content-Disposition: form-data; name=\"" ++ (Mp.esc(n) ++ ("\"" ++ (Mp.enc.fname(f) ++ tail))) : String}:
  +line : String = "Content-Disposition: form-data; name=\""
  +name = Mp.esc(n)
  +end = "\"" ++ Mp.enc.fname(f)
  %Equal.sym(String, (line ++ (name ++ end)) ++ tail, line ++ ((name ++ end) ++ tail), Packed.append_assoc(line, name ++ end, tail)) :
    {_ == line ++ (name ++ ("\"" ++ (Mp.enc.fname(f) ++ tail))) : String}
  %Equal.sym(String, (name ++ end) ++ tail, name ++ (end ++ tail), Packed.append_assoc(name, end, tail)) :
    {line ++ _ == line ++ (name ++ ("\"" ++ (Mp.enc.fname(f) ++ tail))) : String}
  {==}

def terminated(ct: Maybe<&2, String>, +n: String, +f: Maybe<&2, String>) ->
    {block(n, f, ct) ++ "\r\n\r\n" == block(n, f, None{}) ++ ("\r\n" ++ Mp.enc.ctype(ct) ++ "\r\n") : String}:
  match ct:
    case None{}: {==}
    case Some{+c}:
      +label : String = "Content-Disposition: "
      +v = value(n, f)
      +t = "\r\nContent-Type: " ++ c
      +suffix : String = "\r\n\r\n"
      +raw = block(n, f, None{})
      %Packed.append_assoc(label, v, t) : {(_ ++ suffix) == raw ++ ("\r\n" ++ Mp.enc.ctype(Some{c}) ++ "\r\n") : String}
      %Equal.sym(String, (raw ++ t) ++ suffix, raw ++ (t ++ suffix), Packed.append_assoc(raw, t, suffix)) :
        {_ == raw ++ ("\r\n" ++ Mp.enc.ctype(Some{c}) ++ "\r\n") : String}
      %Equal.sym(String, t ++ suffix, "\r\nContent-Type: " ++ (c ++ suffix), Packed.append_assoc("\r\nContent-Type: ", c, suffix)) :
        {raw ++ _ == raw ++ ("\r\n" ++ Mp.enc.ctype(Some{c}) ++ "\r\n") : String}
      %Packed.append_assoc(c, "\r\n", "\r\n") :
        {raw ++ ("\r\nContent-Type: " ++ _) == raw ++ ("\r\n" ++ Mp.enc.ctype(Some{c}) ++ "\r\n") : String}
      {==}

def head_wire(+ct: Maybe<&2, String>, +b: String, +n: String, +f: Maybe<&2, String>) ->
    {Mp.enc.head(b, n, f, ct) == boundary_line(b) ++ (block(n, f, ct) ++ "\r\n\r\n") : String}:
  +raw = block(n, f, ct) ++ "\r\n\r\n"
  +tail = "\r\n" ++ Mp.enc.ctype(ct) ++ "\r\n"
  %Equal.sym(String, (b ++ "\r\n") ++ raw, b ++ ("\r\n" ++ raw), Packed.append_assoc(b, "\r\n", raw)) :
    {Mp.enc.head(b, n, f, ct) == "--" ++ _ : String}
  %Equal.sym(String, raw, block(n, f, None{}) ++ tail, terminated(ct, n, f)) :
    {Mp.enc.head(b, n, f, ct) == "--" ++ (b ++ ("\r\n" ++ _)) : String}
  %Equal.sym(String, block(n, f, None{}) ++ tail, "Content-Disposition: form-data; name=\"" ++ (Mp.esc(n) ++ ("\"" ++ (Mp.enc.fname(f) ++ tail))), after_disposition(n, f, tail)) :
    {Mp.enc.head(b, n, f, ct) == "--" ++ (b ++ ("\r\n" ++ _)) : String}
  {==}
