import Base
import ./json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-f64@0.1.4.0/f64.bend as F64
import ./last-field.bend as Lookup
import ./value-model.bend as Model
import ./number-proof.bend as Num
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Values that encode and parse back
# ---------------------------------
# A string or key holds the packed octets of valid UTF-8 (RFC 3629), and a
# number holds the packed octets of an RFC 8259 §6 number. Each payload has
# fewer than limit - 3 octets.

def Text(b: Bytes.Bytes, +limit: Nat) -> Type:
  &xs: List<&2, U32> -> {Model.pack(xs) == b : Bytes.Bytes} & Model.Text.valid(xs) & MNat.lt(Nat.add(List.length(&2, U32, xs), 3n), limit)

def Number(b: Bytes.Bytes, +limit: Nat) -> Type:
  &xs: List<&2, U32> -> {Model.pack(xs) == b : Bytes.Bytes} & Model.octets(xs) & Num.valid(xs, 0) & MNat.lt(Nat.add(List.length(&2, U32, xs), 3n), limit)

def Valid(v: Json.Val, +limit: Nat) -> Type:
  match v:
    case Json.Null{}:
      Unit
    case Json.Flag{on}:
      Unit
    case Json.Num{s}:
      Number(s, limit)
    case Json.Str{s}:
      Text(s, limit)
    case Json.Arr{Nil{}}:
      Unit
    case Json.Arr{h <> t}:
      Valid(h, limit) & Valid(Json.Arr{t}, limit)
    case Json.Obj{Nil{}}:
      Unit
    case Json.Obj{(k, h) <> t}:
      Text(k, limit) & Valid(h, limit) & Valid(Json.Obj{t}, limit)

def blen(b: Bytes.Bytes) -> Nat:
  Bytes.Bytes{+len, buf} = b
  U32.to_nat(len)

# An upper bound on the compact text's length: six octets per string octet.
def size(v: Json.Val) -> Nat:
  match v:
    case Json.Null{}:
      4n
    case Json.Flag{on}:
      5n
    case Json.Num{s}:
      blen(s)
    case Json.Str{s}:
      2n+Nat.mul(blen(s), 6n)
    case Json.Arr{Nil{}}:
      2n
    case Json.Arr{h <> t}:
      1n+Nat.add(size(h), size(Json.Arr{t}))
    case Json.Obj{Nil{}}:
      2n
    case Json.Obj{(k, h) <> t}:
      1n+Nat.add(2n+Nat.mul(blen(k), 6n), 1n+Nat.add(size(h), size(Json.Obj{t})))

# Parsing undoes encoding for every valid value whose text fits a U32 length.
law roundtrip:
  for v: Json.Val
  for +limit: Nat
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  for ok: Valid(v, limit)
  for bound: MNat.lt(Nat.add(size(v), 3n), limit)
  {Json.parse.bytes(Json.encode.bytes(v)) == Some{v} : Maybe<&1, Json.Val>}

# The last matching field wins, regardless of earlier duplicate keys.
law get_last:
  for fields: List<&1, Bytes.Bytes & Json.Val>
  for key: String
  {Json.get(Json.Obj{fields}, key) == Lookup.last(fields, key) : Maybe<&1, Json.Val>}

def str(t: String) -> Json.Val:
  Json.Str{Json.utf8(t)}

def num(t: String) -> Json.Val:
  Json.Num{Json.utf8(t)}

def obj1(k: String, v: Json.Val) -> Json.Val:
  Json.Obj{Con{(Json.utf8(k), v), Nil{}}}

def obj2(k: String, v: Json.Val, l: String, w: Json.Val) -> Json.Val:
  Json.Obj{Con{(Json.utf8(k), v), Con{(Json.utf8(l), w), Nil{}}}}

# parse.bytes of a byte string, one Char per octet.
def pb(+s: String) -> Maybe<&1, Json.Val>:
  Json.parse.bytes(Bytes.from_string(s))

# encode.bytes as a byte string.
def eb(v: Json.Val) -> String:
  Bytes.to_string(Json.encode.bytes(v))

law at_index:
  {Json.at(Json.Arr{Con{str("a"), Con{str("b"), Nil{}}}}, 1n) == Some{str("b")} : Maybe<&1, Json.Val>}

law u32_twelve:
  {Json.u32(num("12")) == Some{12} : Maybe<&2, U32>}

law u32_fraction_none:
  {Json.u32(num("1.5")) == None{} : Maybe<&2, U32>}

law u32_overflow_none:
  {Json.u32(num("4294967296")) == None{} : Maybe<&2, U32>}

# -1.25 is 0xBFF40000_00000000.
law f64_exponent:
  {Json.f64(num("-12.5e-1")) == Some{F64.F64{3220439040, 0}} : Maybe<&2, F64.F64>}

# §2: one value per text.
law trailing_junk:
  {pb("null x") == None{} : Maybe<&1, Json.Val>}

# §2: insignificant whitespace around structural characters.
law parse_ws:
  {pb(" \t{ \"a\" :\n[ 1 , 2 ]\r\n} ") == Some{obj1("a", Json.Arr{Con{num("1"), Con{num("2"), Nil{}}}})} : Maybe<&1, Json.Val>}

law empty_containers:
  {pb("[{},[ ],{ }]") == Some{Json.Arr{Con{Json.Obj{Nil{}}, Con{Json.Arr{Nil{}}, Con{Json.Obj{Nil{}}, Nil{}}}}}} : Maybe<&1, Json.Val>}

# §6: number grammar.
law num_leading_zero_rejects:
  {pb("01") == None{} : Maybe<&1, Json.Val>}

law num_bare_minus_rejects:
  {pb("-") == None{} : Maybe<&1, Json.Val>}

law num_dot_end_rejects:
  {pb("1.") == None{} : Maybe<&1, Json.Val>}

law num_dot_start_rejects:
  {pb(".5") == None{} : Maybe<&1, Json.Val>}

law num_exp_end_rejects:
  {pb("1e") == None{} : Maybe<&1, Json.Val>}

law num_plus_rejects:
  {pb("+1") == None{} : Maybe<&1, Json.Val>}

# §7: escapes the encoder never writes decode to UTF-8.
law str_escapes:
  {pb("\"a\\\"b\\\\c\\/d\\n\\t\"") == Some{str("a\"b\\c/d\n\t")} : Maybe<&1, Json.Val>}

law str_unicode_pair:
  {pb("\"\\u00e9\\ud83d\\ude00\"") == Some{str("é😀")} : Maybe<&1, Json.Val>}

# §8.2: an unpaired surrogate becomes U+FFFD.
law str_lone_surrogate:
  {pb("\"\\ud83dx\"") == Some{str("\u{FFFD}x")} : Maybe<&1, Json.Val>}

law str_lone_surrogates:
  {pb("\"\\ud83dx\\udc00\"") == Some{str("\u{FFFD}x\u{FFFD}")} : Maybe<&1, Json.Val>}

law str_bad_hex_rejects:
  {pb("\"\\ud83d\\uzzzz\"") == None{} : Maybe<&1, Json.Val>}

law str_raw_control_rejects:
  {pb("\"a\nb\"") == None{} : Maybe<&1, Json.Val>}

law str_bad_escape_rejects:
  {pb("\"\\x\"") == None{} : Maybe<&1, Json.Val>}

law str_unterminated_rejects:
  {pb("\"abc") == None{} : Maybe<&1, Json.Val>}

law short_literal_rejects:
  {pb("tru") == None{} : Maybe<&1, Json.Val>}

# The end of input is not a NUL byte.
law nul_rejects:
  {pb("1\u{0}") == None{} : Maybe<&1, Json.Val>}

# §5, §4: structure.
law arr_trailing_comma_rejects:
  {pb("[1,]") == None{} : Maybe<&1, Json.Val>}

law arr_missing_comma_rejects:
  {pb("[1 2]") == None{} : Maybe<&1, Json.Val>}

law wrong_close_rejects:
  {pb("[1}") == None{} : Maybe<&1, Json.Val>}

law empty_wrong_close_rejects:
  {pb("{]") == None{} : Maybe<&1, Json.Val>}

law obj_missing_colon_rejects:
  {pb("{\"a\" 1}") == None{} : Maybe<&1, Json.Val>}

law obj_trailing_comma_rejects:
  {pb("{\"a\":1,}") == None{} : Maybe<&1, Json.Val>}

law obj_number_key_rejects:
  {pb("{1:2}") == None{} : Maybe<&1, Json.Val>}

law unclosed_rejects:
  {pb("[{\"a\":[1]") == None{} : Maybe<&1, Json.Val>}

law empty_rejects:
  {pb("  ") == None{} : Maybe<&1, Json.Val>}

# §8.1: JSON text is UTF-8, so bad UTF-8 rejects.
law utf8_lone_continuation_rejects:
  {pb("\"\u{80}\"") == None{} : Maybe<&1, Json.Val>}

law utf8_overlong_rejects:
  {pb("\"\u{c0}\u{af}\"") == None{} : Maybe<&1, Json.Val>}

law utf8_surrogate_rejects:
  {pb("\"\u{ed}\u{a0}\u{80}\"") == None{} : Maybe<&1, Json.Val>}

law utf8_past_max_rejects:
  {pb("\"\u{f4}\u{90}\u{80}\u{80}\"") == None{} : Maybe<&1, Json.Val>}

law utf8_truncated_rejects:
  {pb("\"\u{c3}\"") == None{} : Maybe<&1, Json.Val>}

law utf8_truncated_at_end_rejects:
  {pb("\"\u{e2}\u{82}") == None{} : Maybe<&1, Json.Val>}

law non_ascii_outside_string_rejects:
  {pb("\u{c3}\u{a9}") == None{} : Maybe<&1, Json.Val>}
