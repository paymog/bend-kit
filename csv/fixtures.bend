# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./csv.bend as Csv
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def strs(fs: List<&1, Bytes.Bytes>) -> List<&2, String>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Bytes.to_string(h) <> strs(t)

def recs(rs: List<&1, List<&1, Bytes.Bytes>>) -> List<&2, List<&2, String>>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      strs(h) <> recs(t)

def shown(r: Result<&1, &1, U32, List<&1, List<&1, Bytes.Bytes>>>) -> Result<&2, &2, U32, List<&2, List<&2, String>>>:
  match r:
    case Fail{at}:
      Fail{at}
    case Done{rs}:
      Done{recs(rs)}

# parse of a byte string, one Char per octet, with fields as byte strings.
def ps(+s: String) -> Result<&2, &2, U32, List<&2, List<&2, String>>>:
  shown(Csv.parse(Bytes.from_string(s)))

def bfs(fs: List<&2, String>) -> List<&1, Bytes.Bytes>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Bytes.from_string(h) <> bfs(t)

def brs(rs: List<&2, List<&2, String>>) -> List<&1, List<&1, Bytes.Bytes>>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      bfs(h) <> brs(t)

# encode of records given as byte strings, as a byte string.
def es(rs: List<&2, List<&2, String>>) -> String:
  Bytes.to_string(Csv.encode(brs(rs)))

# The fields of one cursor step and the offset after it; End is (["<end>"], 0).
def step.of(n: Csv.Next) -> Result<&1, &1, U32, List<&2, String> & U32>:
  match n:
    case Csv.Row{fs, Csv.Cur{Bytes.Bytes{+len, buf}, +at}}:
      Done{(strs(fs), at)}
    case Csv.End{}:
      Done{(["<end>"], 0)}
    case Csv.Bad{at}:
      Fail{at}

def after(n: Csv.Next) -> Csv.Next:
  match n:
    case Csv.Row{fs, cur}:
      Csv.next(cur)
    case Csv.End{}:
      Csv.End{}
    case Csv.Bad{at}:
      Csv.Bad{at}

def second(+s: String) -> Result<&1, &1, U32, List<&2, String> & U32>:
  step.of(after(Csv.next(Csv.cursor(Bytes.from_string(s)))))

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t3.go(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.str(h) ++ " " ++ show.t3.go(t)

def show.t3(xs: List<&2, String>) -> String:
  "[" ++ show.t3.go(xs)

def show.t2.go(xs: List<&2, List<&2, String>>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t3(h) ++ " " ++ show.t2.go(t)

def show.t2(xs: List<&2, List<&2, String>>) -> String:
  "[" ++ show.t2.go(xs)

def show.t1(r: Result<&2, &2, U32, List<&2, List<&2, String>>>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ U32.show(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t2(v) ++ "}"

def show.t5(p: List<&2, String> & U32) -> String:
  (a, b) = p
  "(" ++ show.t3(a) ++ ", " ++ U32.show(b) ++ ")"

def show.t4(r: Result<&1, &1, U32, List<&2, String> & U32>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ U32.show(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t5(v) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # RFC 4180 §2.1: records end with CRLF.
    fx("rfc_crlf_records", show.t1(ps("aaa,bbb,ccc\r\nzzz,yyy,xxx\r\n")), show.t1(Done{[["aaa", "bbb", "ccc"], ["zzz", "yyy", "xxx"]]}))
    # RFC 4180 §2.2: the last record may have no line end.
    fx("rfc_last_line_end_optional", show.t1(ps("aaa,bbb,ccc\r\nzzz,yyy,xxx")), show.t1(Done{[["aaa", "bbb", "ccc"], ["zzz", "yyy", "xxx"]]}))
    # RFC 4180 §2.5: fields may be quoted.
    fx("rfc_quoted_fields", show.t1(ps("\"aaa\",\"bbb\",\"ccc\"\r\nzzz,yyy,xxx")), show.t1(Done{[["aaa", "bbb", "ccc"], ["zzz", "yyy", "xxx"]]}))
    # RFC 4180 §2.6: a quoted field may hold CRLF and commas.
    fx("rfc_quoted_line_break", show.t1(ps("\"aaa\",\"b\r\nbb\",\"c,cc\"\r\nzzz,yyy,xxx")), show.t1(Done{[["aaa", "b\r\nbb", "c,cc"], ["zzz", "yyy", "xxx"]]}))
    # RFC 4180 §2.7: "" in a quoted field is one quote.
    fx("rfc_doubled_quote", show.t1(ps("\"aaa\",\"b\"\"bb\",\"ccc\"")), show.t1(Done{[["aaa", "b\"bb", "ccc"]]}))
    fx("only_quotes", show.t1(ps("\"\"\"\"\"\"")), show.t1(Done{[["\"\""]]}))
    fx("lf_and_lone_cr_end_records", show.t1(ps("a\nb\rc\r\nd")), show.t1(Done{[["a"], ["b"], ["c"], ["d"]]}))
    fx("empty_fields", show.t1(ps(",,")), show.t1(Done{[["", "", ""]]}))
    fx("trailing_comma", show.t1(ps("a,\n")), show.t1(Done{[["a", ""]]}))
    fx("empty_line_has_no_fields", show.t1(ps("a\n\nb")), show.t1(Done{[["a"], [], ["b"]]}))
    fx("quoted_empty", show.t1(ps("\"\",x")), show.t1(Done{[["", "x"]]}))
    fx("single_quoted_empty", show.t1(ps("\"\"\r\n")), show.t1(Done{[[""]]}))
    fx("octets_kept", show.t1(ps("\u{ff}\u{0},\u{c3}\u{a9}")), show.t1(Done{[["\u{ff}\u{0}", "\u{c3}\u{a9}"]]}))
    # RFC 4180 §2.5: a quote may not appear in an unquoted field.
    fx("bad_quote_in_unquoted", show.t1(ps("ab\"c")), show.t1(Fail{2}))
    fx("bad_text_after_closing_quote", show.t1(ps("\"a\"b")), show.t1(Fail{3}))
    fx("bad_unclosed_quote", show.t1(ps("\"ab")), show.t1(Fail{3}))
    fx("bad_offset_is_absolute", show.t1(ps("x,y\n\"a\"b")), show.t1(Fail{7}))
    fx("cursor_bad_after_good_row", show.t4(second("a\n\"b")), show.t4(Fail{4}))
    fx("encode_plain", es([["a", "b"], ["c"]]), "a,b\r\nc\r\n")
    fx("encode_one_empty_field", es([[""]]), "\"\"\r\n")
    fx("encode_zero_fields", es([[]]), "\r\n")

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 21 fixtures")
