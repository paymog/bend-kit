# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./json.bend as Json
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import bend-kit-f64@0.1.4.3/f64.bend as F64

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def str(t: String) -> Json.Val:
  Json.Str{Json.utf8(t)}

def num(t: String) -> Json.Val:
  Json.Num{Json.utf8(t)}

def obj1(k: String, v: Json.Val) -> Json.Val:
  Json.Obj{Con{(Json.utf8(k), v), Nil{}}}

# parse.bytes of a byte string, one Char per octet.
def pb(+s: String) -> Maybe<&1, Json.Val>:
  Json.parse.bytes(Bytes.from_string(s))

def show.t3(v: Bytes.Bytes) -> String:
  Bytes.to_hex(v)

def show.t2(v: Json.Val) -> String:
  show.t3(Json.encode.bytes(v))

def show.t1(m: Maybe<&1, Json.Val>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t2(x) ++ "}"

def show.t5(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ U32.show(x) ++ "}"

def show.t7(v: F64.F64) -> String:
  match v:
    case F64.F64{x0, x1}:
      "F64{" ++ U32.show(x0) ++ ", " ++ U32.show(x1) ++ "}"

def show.t6(m: Maybe<&2, F64.F64>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t7(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("at_index", show.t1(Json.at(Json.Arr{Con{str("a"), Con{str("b"), Nil{}}}}, 1n)), show.t1(Some{str("b")}))
    fx("u32_twelve", show.t5(Json.u32(num("12"))), show.t5(Some{12}))
    fx("u32_fraction_none", show.t5(Json.u32(num("1.5"))), show.t5(None{}))
    fx("u32_overflow_none", show.t5(Json.u32(num("4294967296"))), show.t5(None{}))
    # -1.25 is 0xBFF40000_00000000.
    fx("f64_exponent", show.t6(Json.f64(num("-12.5e-1"))), show.t6(Some{F64.F64{3220439040, 0}}))
    fx("f64_nineteen_digits", show.t6(Json.f64(num("-9999999999999999999"))), show.t6(Some{F64.F64{3286325476, 1620131072}}))
    fx("f64_halfway_even", show.t6(Json.f64(num("9007199254740993"))), show.t6(Some{F64.F64{1128267776, 0}}))
    fx("f64_twenty_digits", show.t6(Json.f64(num("18446744073709551617.5"))), show.t6(Some{F64.F64{1139802112, 0}}))
    # §2: one value per text.
    fx("trailing_junk", show.t1(pb("null x")), show.t1(None{}))
    # §2: insignificant whitespace around structural characters.
    fx("parse_ws", show.t1(pb(" \t{ \"a\" :\n[ 1 , 2 ]\r\n} ")), show.t1(Some{obj1("a", Json.Arr{Con{num("1"), Con{num("2"), Nil{}}}})}))
    fx("empty_containers", show.t1(pb("[{},[ ],{ }]")), show.t1(Some{Json.Arr{Con{Json.Obj{Nil{}}, Con{Json.Arr{Nil{}}, Con{Json.Obj{Nil{}}, Nil{}}}}}}))
    # §6: number grammar.
    fx("num_leading_zero_rejects", show.t1(pb("01")), show.t1(None{}))
    fx("num_bare_minus_rejects", show.t1(pb("-")), show.t1(None{}))
    fx("num_dot_end_rejects", show.t1(pb("1.")), show.t1(None{}))
    fx("num_dot_start_rejects", show.t1(pb(".5")), show.t1(None{}))
    fx("num_exp_end_rejects", show.t1(pb("1e")), show.t1(None{}))
    fx("num_plus_rejects", show.t1(pb("+1")), show.t1(None{}))
    # §7: escapes the encoder never writes decode to UTF-8.
    fx("str_escapes", show.t1(pb("\"a\\\"b\\\\c\\/d\\n\\t\"")), show.t1(Some{str("a\"b\\c/d\n\t")}))
    fx("str_unicode_pair", show.t1(pb("\"\\u00e9\\ud83d\\ude00\"")), show.t1(Some{str("é😀")}))
    # §8.2: an unpaired surrogate becomes U+FFFD.
    fx("str_lone_surrogate", show.t1(pb("\"\\ud83dx\"")), show.t1(Some{str("\u{FFFD}x")}))
    fx("str_lone_surrogates", show.t1(pb("\"\\ud83dx\\udc00\"")), show.t1(Some{str("\u{FFFD}x\u{FFFD}")}))
    fx("str_bad_hex_rejects", show.t1(pb("\"\\ud83d\\uzzzz\"")), show.t1(None{}))
    fx("str_raw_control_rejects", show.t1(pb("\"a\nb\"")), show.t1(None{}))
    fx("str_bad_escape_rejects", show.t1(pb("\"\\x\"")), show.t1(None{}))
    fx("str_unterminated_rejects", show.t1(pb("\"abc")), show.t1(None{}))
    fx("short_literal_rejects", show.t1(pb("tru")), show.t1(None{}))
    # The end of input is not a NUL byte.
    fx("nul_rejects", show.t1(pb("1\u{0}")), show.t1(None{}))
    # §5, §4: structure.
    fx("arr_trailing_comma_rejects", show.t1(pb("[1,]")), show.t1(None{}))
    fx("arr_missing_comma_rejects", show.t1(pb("[1 2]")), show.t1(None{}))
    fx("wrong_close_rejects", show.t1(pb("[1}")), show.t1(None{}))
    fx("empty_wrong_close_rejects", show.t1(pb("{]")), show.t1(None{}))
    fx("obj_missing_colon_rejects", show.t1(pb("{\"a\" 1}")), show.t1(None{}))
    fx("obj_trailing_comma_rejects", show.t1(pb("{\"a\":1,}")), show.t1(None{}))
    fx("obj_number_key_rejects", show.t1(pb("{1:2}")), show.t1(None{}))
    fx("unclosed_rejects", show.t1(pb("[{\"a\":[1]")), show.t1(None{}))
    fx("empty_rejects", show.t1(pb("  ")), show.t1(None{}))
    # §8.1: JSON text is UTF-8, so bad UTF-8 rejects.
    fx("utf8_lone_continuation_rejects", show.t1(pb("\"\u{80}\"")), show.t1(None{}))
    fx("utf8_overlong_rejects", show.t1(pb("\"\u{c0}\u{af}\"")), show.t1(None{}))
    fx("utf8_surrogate_rejects", show.t1(pb("\"\u{ed}\u{a0}\u{80}\"")), show.t1(None{}))
    fx("utf8_past_max_rejects", show.t1(pb("\"\u{f4}\u{90}\u{80}\u{80}\"")), show.t1(None{}))
    fx("utf8_truncated_rejects", show.t1(pb("\"\u{c3}\"")), show.t1(None{}))
    fx("utf8_truncated_at_end_rejects", show.t1(pb("\"\u{e2}\u{82}")), show.t1(None{}))
    fx("non_ascii_outside_string_rejects", show.t1(pb("\u{c3}\u{a9}")), show.t1(None{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 40 fixtures")
