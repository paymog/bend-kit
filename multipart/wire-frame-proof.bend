import Base
import ../bytes/append-proof.bend as Packed
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./encode-frame-proof.bend as Enc
import ./header-roundtrip-proof.bend as Header
import ./header-first-proof.bend as First
import ./disposition-proof.bend as Disp
import ./search-frame-proof.bend as Search

def text(ps: List<&2, Enc.Part>, +b: String) -> String:
  match ps:
    case Nil{}: "--" ++ b ++ "--\r\n"
    case Con{Enc.Part{n, f, c, p}, t}:
      Mp.enc.head(b, n, f, c) ++ (Bytes.observe(p) ++ ("\r\n" ++ text(t, b)))

def delimiter(+b: String) -> String:
  "\r\n--" ++ b

def following(ps: List<&2, Enc.Part>, +b: String) -> String:
  match ps:
    case Nil{}: "--\r\n"
    case Con{Enc.Part{n, f, c, p}, t}:
      "\r\n" ++ (Header.block(n, f, c) ++ ("\r\n\r\n" ++ (Bytes.observe(p) ++ ("\r\n" ++ text(t, b)))))

def prefixed(+ps: List<&2, Enc.Part>, +b: String) -> {"\r\n" ++ text(ps, b) == delimiter(b) ++ following(ps, b) : String}:
  match ps:
    case Nil{}:
      {==}
    case Con{Enc.Part{+n, +f, +c, +p}, +t}:
      +raw = Header.block(n, f, c)
      +h = Mp.enc.head(b, n, f, c)
      +rest = Bytes.observe(p) ++ ("\r\n" ++ text(t, b))
      +tail = raw ++ "\r\n\r\n"
      %Equal.sym(String, h, Header.boundary_line(b) ++ tail, Header.head_wire(c, b, n, f)) : {"\r\n" ++ (_ ++ rest) == delimiter(b) ++ following(ps, b) : String}
      %Equal.sym(String, (Header.boundary_line(b) ++ tail) ++ rest, Header.boundary_line(b) ++ (tail ++ rest), Packed.append_assoc(Header.boundary_line(b), tail, rest)) :
        {"\r\n" ++ _ == delimiter(b) ++ following(ps, b) : String}
      %Equal.sym(String, tail ++ rest, raw ++ ("\r\n\r\n" ++ rest), Packed.append_assoc(raw, "\r\n\r\n", rest)) :
        {"\r\n" ++ (Header.boundary_line(b) ++ _) == delimiter(b) ++ following(ps, b) : String}
      %Equal.sym(String, (b ++ "\r\n") ++ (raw ++ ("\r\n\r\n" ++ rest)), b ++ following(ps, b),
          Packed.append_assoc(b, "\r\n", raw ++ ("\r\n\r\n" ++ rest))) :
        {"\r\n--" ++ _ == delimiter(b) ++ following(ps, b) : String}
      {==}

def Lossless(+ps: List<&2, Enc.Part>, +b: String) -> Type:
  match ps:
    case Nil{}: Unit
    case Con{Enc.Part{+n, +f, +c, +p}, +t}:
      Disp.NameSafe(n) & Disp.FileSafe(f) & Header.CTypeSafe(c) & First.CTypeNoCR(c) &
      Search.NoWindow(delimiter(b), Bytes.observe(p), delimiter(b) ++ following(t, b)) & Lossless(t, b)
