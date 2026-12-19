# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./encoding.bend as Enc

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def octets(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{h, t}:
      SCon{Chr{h}, octets(t)}

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # RFC 3629 §7's byte vectors, independent of the executable specification.
    fx("utf8_rfc_mixed", Bytes.to_string(Enc.utf8.encode("A≢Α.")), octets([65, 226, 137, 162, 206, 145, 46]))
    fx("utf8_rfc_korean", Bytes.to_string(Enc.utf8.encode("한국어")), octets([237, 149, 156, 234, 181, 173, 236, 150, 180]))
    fx("utf8_rfc_japanese", Bytes.to_string(Enc.utf8.encode("日本語")), octets([230, 151, 165, 230, 156, 172, 232, 170, 158]))
    fx("utf8_rfc_bom", Bytes.to_string(Enc.utf8.encode("\u{FEFF}\u{233B4}")), octets([239, 187, 191, 240, 163, 142, 180]))
    # WHATWG: bytes that cannot start a sequence decode to U+FFFD.
    fx("utf8_bad_lead", Enc.utf8.decode(Bytes.from_string(octets([255, 65]))), "\u{FFFD}A")
    # WHATWG: a broken sequence yields one U+FFFD and the breaking byte is read again.
    fx("utf8_reprocess", Enc.utf8.decode(Bytes.from_string(octets([195, 65]))), "\u{FFFD}A")
    fx("utf8_truncated", Enc.utf8.decode(Bytes.from_string(octets([226, 130]))), "\u{FFFD}")
    # RFC 3629 §3: overlong forms and surrogates are not UTF-8.
    fx("utf8_overlong", Enc.utf8.decode(Bytes.from_string(octets([192, 128]))), "\u{FFFD}\u{FFFD}")
    fx("utf8_surrogate", Enc.utf8.decode(Bytes.from_string(octets([237, 160, 128]))), "\u{FFFD}\u{FFFD}\u{FFFD}")

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 9 fixtures")
