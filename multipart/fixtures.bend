# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import ./multipart.bend as Mp

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def txt(s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

def opt(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "-"
    case Some{s}:
      s

# A part as name|filename|ctype|body; "-" for none.
def part.show(p: Mp.Part) -> String:
  Mp.Part{n, f, c, b} = p
  n ++ "|" ++ opt(f) ++ "|" ++ opt(c) ++ "|" ++ Bytes.to_string(b) ++ ";"

def parts.show(ps: List<&1, Mp.Part>) -> String:
  match ps:
    case Nil{}:
      SNil{}
    case Con{p, t}:
      part.show(p) ++ parts.show(t)

def decoded(r: Result<&1, &1, String, List<&1, Mp.Part>>) -> String:
  match r:
    case Fail{e}:
      "!" ++ e
    case Done{ps}:
      parts.show(ps)

def encoded(r: Result<&1, &1, String, Bytes.Bytes>) -> String:
  match r:
    case Fail{e}:
      "!" ++ e
    case Done{b}:
      Bytes.to_string(b)

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # WHATWG: '"', CR, and LF in a name are percent-escaped, and decoding undoes it.
    fx("encode_escapes_name", encoded(Mp.encode("B", [Mp.Part{"a\"b\r\n", None{}, None{}, txt("")}])), "--B\r\nContent-Disposition: form-data; name=\"a%22b%0D%0A\"\r\n\r\n\r\n--B--\r\n")
    # RFC 2046 §5.1.1: preamble and epilogue are ignored; transport padding may follow a boundary.
    fx("preamble_epilogue", decoded(Mp.decode("B", txt("junk\r\n--B \t\r\ncontent-disposition: FORM-DATA; filename=\"f\"; name=\"a;b\"\r\nX-Other: 1\r\n\r\nv\r\n--B--\r\nafter"))), "a;b|f|-|v;")
    # RFC 2046 §5.1.1: a delimiter is CRLF "--" boundary then "--" or padding and CRLF. With boundary B,
    # "\r\n--Bextra" is data, in the preamble and in a body.
    fx("decode_boundary_prefix_is_data", decoded(Mp.decode("B", txt("--Bx\r\n--B\r\nContent-Disposition: form-data; name=a\r\n\r\nx\r\n--Bextra\r\ny\r\n--B--"))), "a|-|-|x\r\n--Bextra\r\ny;")
    fx("decode_missing_name", decoded(Mp.decode("B", txt("--B\r\nContent-Disposition: form-data\r\n\r\nv\r\n--B--"))), "!multipart: part has no name")
    fx("decode_no_headers", decoded(Mp.decode("B", txt("--B\r\n\r\nv\r\n--B--"))), "!multipart: part has no Content-Disposition")
    fx("decode_not_form_data", decoded(Mp.decode("B", txt("--B\r\nContent-Disposition: attachment; name=a\r\n\r\nv\r\n--B--"))), "!multipart: Content-Disposition is not form-data")
    fx("decode_truncated", decoded(Mp.decode("B", txt("--B\r\nContent-Disposition: form-data; name=a\r\n\r\nv"))), "!multipart: body ends before the close delimiter")

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 7 fixtures")
