import Base
import ./parse.bend as P
import ./json.bend as J
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./json-token-proof.bend as Token
import ./json-reference.bend as Projection
import ./json-number-malformed-proof.bend as Number
import ./json-valid.bend as Domain
import ../json/parser-proof.bend as Keyword
import ../json/scan-proof.bend as Scan

# Both public parsers agree on every bounded quote-led document, including
# malformed strings, leading whitespace, and trailing junk.
law quoted_string_agreement:
  for +white: String
  for +s: String
  for +limit: Nat
  for cap: N.le(limit,L.pow2(32n))
  for spaced: Scan.Oks(~J.is_ws,Domain.codes(white))
  for bounded: Domain.Text(white ++ SCon{Chr{34},s},limit)
  {Projection.result(Json.parse.bytes(Json.utf8(white ++ SCon{Chr{34},s}))) ==
    J.parse(white ++ SCon{Chr{34},s}) : Maybe<&2,J.Val>}

# Both public parsers agree on bounded numeric-led documents, including
# malformed numbers, surrounding whitespace, and trailing junk.
law number_document_agreement:
  for +white: String
  for +s: String
  for +limit: Nat
  for cap: N.le(limit,L.pow2(32n))
  for spaced: Scan.Oks(~J.is_ws,Domain.codes(white))
  for bounded: Domain.Text(white ++ s,limit)
  for numeric: Number.leading(s)
  {Projection.result(Json.parse.bytes(Json.utf8(white ++ s))) == J.parse(white ++ s) : Maybe<&2,J.Val>}

# Both public parsers agree on every bounded document whose first non-space
# character is n, t, or f, including incomplete keywords and trailing junk.
law keyword_document_agreement:
  for +white: String
  for +word: Keyword.Literal
  for +tail: String
  for +limit: Nat
  for cap: N.le(limit,L.pow2(32n))
  for spaced: Scan.Oks(~J.is_ws,Domain.codes(white))
  for bounded: Domain.Text(white ++ SCon{Chr{Keyword.literal.first(word)},tail},limit)
  {Projection.result(Json.parse.bytes(Json.utf8(white ++ SCon{Chr{Keyword.literal.first(word)},tail}))) ==
    J.parse(white ++ SCon{Chr{Keyword.literal.first(word)},tail}) : Maybe<&2,J.Val>}

# The public parsers agree on every bounded Unicode scalar document,
# including malformed input, nested containers, and duplicate object keys.
law document_agreement:
  for +s: String
  for +limit: Nat
  for cap: N.le(limit,L.pow2(32n))
  for bounded: Domain.Text(s,limit)
  {Projection.result(Json.parse.bytes(Json.utf8(s))) == J.parse(s) : Maybe<&2,J.Val>}

law map_identity:
  for ~A: Data
  for ~p: P.Cur -> P.Res<A>
  for c: P.Cur
  {P.map(~A, ~A, ~(x => x), ~p, c) == p(c) : P.Res<A>}

law map_composition:
  for ~A: Data
  for ~B: Data
  for ~C: Data
  for ~p: P.Cur -> P.Res<A>
  for ~f: A -> B
  for ~g: B -> C
  for c: P.Cur
  {P.map(~A, ~C, ~(x => g(f(x))), ~p, c) ==
    P.map(~B, ~C, ~g, ~(d => P.map(~A, ~B, ~f, ~p, d)), c) : P.Res<C>}

law bind_left_identity:
  for ~A: Data
  for ~B: Data
  for ~k: A -> P.Cur -> P.Res<B>
  for a: A
  for c: P.Cur
  {P.bind(~A, ~B, ~(d => P.pure(A, a, d)), ~k, c) == k(a, c) : P.Res<B>}

law bind_right_identity:
  for ~A: Data
  for ~p: P.Cur -> P.Res<A>
  for c: P.Cur
  {P.bind(~A, ~A, ~p, ~(x => d => P.pure(A, x, d)), c) == p(c) : P.Res<A>}

law bind_associativity:
  for ~A: Data
  for ~B: Data
  for ~C: Data
  for ~p: P.Cur -> P.Res<A>
  for ~k: A -> P.Cur -> P.Res<B>
  for ~j: B -> P.Cur -> P.Res<C>
  for c: P.Cur
  {P.bind(~B, ~C, ~(d => P.bind(~A, ~B, ~p, ~k, d)), ~j, c) ==
    P.bind(~A, ~C, ~p, ~(x => d => P.bind(~B, ~C, ~(e => k(x, e)), ~j, d)), c) : P.Res<C>}

def reassociate(-A: Data, -B: Data, -C: Data, pair: P.Both(P.Both(A, B), C)) -> P.Both(A, P.Both(B, C)):
  (ab, c) = pair
  (a, b) = ab
  (a, (b, c))

law seq_associativity:
  for ~A: Data
  for ~B: Data
  for ~C: Data
  for ~p: P.Cur -> P.Res<A>
  for ~q: P.Cur -> P.Res<B>
  for ~r: P.Cur -> P.Res<C>
  for c: P.Cur
  {P.map(~P.Both(P.Both(A, B), C), ~P.Both(A, P.Both(B, C)), ~(v => reassociate(A, B, C, v)),
     ~(d => P.seq(~P.Both(A, B), ~C, ~(e => P.seq(~A, ~B, ~p, ~q, e)), ~r, d)), c) ==
    P.seq(~A, ~P.Both(B, C), ~p, ~(d => P.seq(~B, ~C, ~q, ~r, d)), c) : P.Res<P.Both(A, P.Both(B, C))>}

law many_stops_without_progress:
  for ~A: Data
  for ~p: P.Cur -> P.Res<A>
  for +c: P.Cur
  for v: A
  for +d: P.Cur
  for run: {p(c) == P.Ok{v, d} : P.Res<A>}
  for stuck: {U32.is_lt(P.off(c), P.off(d)) == False{} : Bool}
  {P.many(~A, ~p, c) == P.Ok{Nil{}, c} : P.Res<List<&2, A>>}

def result_count(-A: Data, r: P.Res<List<&2, A>>) -> Nat:
  match r:
    case P.Ok{xs, c}: List.length(&2, A, xs)
    case P.Err{o, w}: 0n

law many_bounded:
  for ~A: Data
  for ~p: P.Cur -> P.Res<A>
  for +c: P.Cur
  {Nat.is_le(result_count(A, P.many(~A, ~p, c)), P.fuel(c)) == True{} : Bool}

# Parentheses can change duplicate wording in tied errors; the result,
# success cursor, and furthest failure offset still associate.
def without_want(-A: Data, r: P.Res<A>) -> P.Res<A>:
  match r:
    case P.Ok{v, c}: P.Ok{v,c}
    case P.Err{o, w}: P.Err{o,""}

law alt_associativity:
  for ~A: Data
  for ~p: P.Cur -> P.Res<A>
  for ~q: P.Cur -> P.Res<A>
  for ~r: P.Cur -> P.Res<A>
  for +c: P.Cur
  {without_want(A, P.alt(~A, ~(d => P.alt(~A, ~p, ~q, d)), ~r, c)) ==
    without_want(A, P.alt(~A, ~p, ~(d => P.alt(~A, ~q, ~r, d)), c)) : P.Res<A>}

def cursor_valid(+len: Nat, c: P.Cur) -> Type:
  match c:
    case P.Cur{s, o, +n}:
      {String.length(s) == n : Nat} & {Nat.add(U32.to_nat(o),n) == len : Nat}

def cursor_result(-A: Data, +len: Nat, r: P.Res<A>) -> Type:
  match r:
    case P.Ok{v,c}: cursor_valid(len,c)
    case P.Err{o,w}: Unit

law start_valid:
  for +s: String
  cursor_valid(String.length(s),P.start(s))

law satisfy_preserves_cursor:
  for ~accept: @+c: U32 -> Bool
  for want: String
  for +c: P.Cur
  for +len: Nat
  for cap: N.lt(len,L.pow2(32n))
  for valid: cursor_valid(len,c)
  cursor_result(U32,len,P.satisfy(~accept,want,c))

law lit_preserves_cursor:
  for text: String
  for +c: P.Cur
  for +len: Nat
  for cap: N.lt(len,L.pow2(32n))
  for valid: cursor_valid(len,c)
  cursor_result(String,len,P.lit(text,c))

law take_while_preserves_cursor:
  for ~accept: @+c: U32 -> Bool
  for +c: P.Cur
  for +len: Nat
  for cap: N.lt(len,L.pow2(32n))
  for valid: cursor_valid(len,c)
  cursor_result(String,len,P.take_while(~accept,c))

law lit_consumes_prefix:
  for +text: String
  for +tail: String
  for +off: U32
  for +left: Nat
  {P.lit(text,P.Cur{text ++ tail,off,left}) ==
    P.Ok{text,P.Cur{tail,U32.add(off,U32.from_nat(String.length(text))),Nat.sub(left,String.length(text))}} : P.Res<String>}

law take_while_consumes_run:
  for ~accept: @+c: U32 -> Bool
  for +text: String
  for +tail: String
  for +off: U32
  for +left: Nat
  for run: Token.All(~accept,text)
  for fence: Token.Stopped(~accept,tail)
  {P.take_while(~accept,P.Cur{text ++ tail,off,left}) == P.Ok{text,Token.advance(text,tail,off,left)} : P.Res<String>}

def Preserves(-A: Data, +len: Nat, -p: P.Cur -> P.Res<A>) -> Type:
  @d: P.Cur -> cursor_valid(len,d) -> cursor_result(A,len,p(d))

law bind_preserves_cursor:
  for ~A: Data
  for ~B: Data
  for ~p: P.Cur -> P.Res<A>
  for ~k: A -> P.Cur -> P.Res<B>
  for ~len: Nat
  for ~valid_p: Preserves(A,len,p)
  for ~valid_k: @a: A -> Preserves(B,len,k(a))
  for +c: P.Cur
  for h: cursor_valid(len,c)
  cursor_result(B,len,P.bind(~A,~B,~p,~k,c))

law alt_preserves_cursor:
  for ~A: Data
  for ~p: P.Cur -> P.Res<A>
  for ~q: P.Cur -> P.Res<A>
  for ~len: Nat
  for ~valid_p: Preserves(A,len,p)
  for ~valid_q: Preserves(A,len,q)
  for +c: P.Cur
  for h: cursor_valid(len,c)
  cursor_result(A,len,P.alt(~A,~p,~q,c))

law seq_preserves_cursor:
  for ~A: Data
  for ~B: Data
  for ~p: P.Cur -> P.Res<A>
  for ~q: P.Cur -> P.Res<B>
  for ~len: Nat
  for ~valid_p: Preserves(A,len,p)
  for ~valid_q: Preserves(B,len,q)
  for +c: P.Cur
  for h: cursor_valid(len,c)
  cursor_result(P.Both(A,B),len,P.seq(~A,~B,~p,~q,c))

law many_preserves_cursor:
  for ~A: Data
  for ~p: P.Cur -> P.Res<A>
  for ~len: Nat
  for ~valid_p: Preserves(A,len,p)
  for +c: P.Cur
  for h: cursor_valid(len,c)
  cursor_result(List<&2,A>,len,P.many(~A,~p,c))

law rec_preserves_cursor:
  for ~A: Data
  for ~F: Data
  for ~open: P.Cur -> P.Res<P.Step<A,F>>
  for ~next: F -> A -> P.Cur -> P.Res<P.Step<A,F>>
  for ~len: Nat
  for ~valid_open: Preserves(P.Step<A,F>,len,open)
  for ~valid_next: @f: F -> @a: A -> Preserves(P.Step<A,F>,len,next(f,a))
  for +c: P.Cur
  for h: cursor_valid(len,c)
  cursor_result(A,len,P.rec(~A,~F,~open,~next,c))

def cur(s: String, +o: U32, n: Nat) -> P.Cur:
  P.Cur{s, o, n}

def is_a(+c: U32) -> Bool:
  U32.is_eq(c, 97)

def a(c: P.Cur) -> P.Res<U32>:
  P.char(97, c)

def b(c: P.Cur) -> P.Res<U32>:
  P.char(98, c)

def comma(c: P.Cur) -> P.Res<U32>:
  P.char(44, c)

# Primitives
# ----------

law satisfy_ok:
  {P.satisfy(~is_a, "a", P.start("ax")) == P.Ok{97, cur("x", 1, 1n)} : P.Res<U32>}

law satisfy_err:
  {P.satisfy(~is_a, "an a", P.start("x")) == P.Err{0, "an a"} : P.Res<U32>}

law lit_ok:
  {P.lit("nu", P.start("null")) == P.Ok{"nu", cur("ll", 2, 2n)} : P.Res<String>}

law lit_err:
  {P.lit("nx", P.start("null")) == P.Err{0, "\"nx\""} : P.Res<String>}

law take_while_run:
  {P.take_while(~is_a, P.start("aab")) == P.Ok{"aa", cur("b", 2, 1n)} : P.Res<String>}

law take_while_all:
  {P.take_while(~is_a, P.start("aa")) == P.Ok{"aa", cur("", 2, 0n)} : P.Res<String>}

law take_while_none:
  {P.take_while(~is_a, P.start("b")) == P.Ok{"", cur("b", 0, 1n)} : P.Res<String>}

# Combinators
# -----------

law map_ok:
  {P.map(~U32, ~U32, ~(x => (x + 1 : U32)), ~a, P.start("a")) == P.Ok{98, cur("", 1, 0n)} : P.Res<U32>}

law map_err:
  {P.map(~U32, ~U32, ~(x => (x + 1 : U32)), ~a, P.start("b")) == P.Err{0, "\"a\""} : P.Res<U32>}

law bind_ok:
  {P.bind(~U32, ~U32, ~a, ~(x => c => P.char((x + 1 : U32), c)), P.start("ab")) == P.Ok{98, cur("", 2, 0n)} : P.Res<U32>}

law bind_err:
  {P.bind(~U32, ~U32, ~a, ~(x => c => P.char((x + 1 : U32), c)), P.start("aa")) == P.Err{1, "\"b\""} : P.Res<U32>}

law seq_ok:
  {P.seq(~U32, ~U32, ~a, ~b, P.start("ab")) == P.Ok{(97, 98), cur("", 2, 0n)} : P.Res<P.Both(U32, U32)>}

law seq_err_second:
  {P.seq(~U32, ~U32, ~a, ~b, P.start("aa")) == P.Err{1, "\"b\""} : P.Res<P.Both(U32, U32)>}

law left_ok:
  {P.left(~U32, ~U32, ~a, ~b, P.start("ab")) == P.Ok{97, cur("", 2, 0n)} : P.Res<U32>}

law right_ok:
  {P.right(~U32, ~U32, ~a, ~b, P.start("ab")) == P.Ok{98, cur("", 2, 0n)} : P.Res<U32>}

law alt_first:
  {P.alt(~U32, ~a, ~b, P.start("a")) == P.Ok{97, cur("", 1, 0n)} : P.Res<U32>}

law alt_second:
  {P.alt(~U32, ~a, ~b, P.start("b")) == P.Ok{98, cur("", 1, 0n)} : P.Res<U32>}

# Both fail at the same offset: both wants.
law alt_err_join:
  {P.alt(~U32, ~a, ~b, P.start("c")) == P.Err{0, "\"a\" or \"b\""} : P.Res<U32>}

# The branch that got further names the error.
law alt_err_further:
  {P.alt(~U32, ~(c => P.right(~U32, ~U32, ~a, ~a, c)), ~b, P.start("ac")) == P.Err{1, "\"a\""} : P.Res<U32>}

law opt_some:
  {P.opt(~U32, ~a, P.start("a")) == P.Ok{Some{97}, cur("", 1, 0n)} : P.Res<Maybe<&2, U32>>}

law opt_none:
  {P.opt(~U32, ~a, P.start("b")) == P.Ok{None{}, cur("b", 0, 1n)} : P.Res<Maybe<&2, U32>>}

law many_run:
  {P.many(~U32, ~a, P.start("aab")) == P.Ok{[97, 97], cur("b", 2, 1n)} : P.Res<List<&2, U32>>}

law many_zero:
  {P.many(~U32, ~a, P.start("b")) == P.Ok{Nil{}, cur("b", 0, 1n)} : P.Res<List<&2, U32>>}

law many1_run:
  {P.many1(~U32, ~a, P.start("aa")) == P.Ok{[97, 97], cur("", 2, 0n)} : P.Res<List<&2, U32>>}

law many1_err:
  {P.many1(~U32, ~a, P.start("b")) == P.Err{0, "\"a\""} : P.Res<List<&2, U32>>}

law text_ok:
  {P.text(~List<&2, U32>, ~(c => P.many(~U32, ~a, c)), P.start("aab")) == P.Ok{"aa", cur("b", 2, 1n)} : P.Res<String>}

law sep_by1_run:
  {P.sep_by1(~U32, ~U32, ~a, ~comma, P.start("a,a")) == P.Ok{[97, 97], cur("", 3, 0n)} : P.Res<List<&2, U32>>}

# A trailing separator is left in the input.
law sep_by1_trailing:
  {P.sep_by1(~U32, ~U32, ~a, ~comma, P.start("a,")) == P.Ok{[97], cur(",", 1, 1n)} : P.Res<List<&2, U32>>}

law sep_by_zero:
  {P.sep_by(~U32, ~U32, ~a, ~comma, P.start("b")) == P.Ok{Nil{}, cur("b", 0, 1n)} : P.Res<List<&2, U32>>}

law run_ok:
  {P.run(~U32, ~a, "a") == P.Ok{97, cur("", 1, 0n)} : P.Res<U32>}

law run_extra:
  {P.run(~U32, ~a, "ab") == P.Err{1, "end of input"} : P.Res<U32>}

# rec: the JSON grammar below nests through it.
law rec_error_offset:
  {J.parse.res("[[1,]]") == P.Err{4, "\"[\" or \"{\" or \"null\" or \"true\" or \"false\" or \"\"\" or \"0\" or digit"} : P.Res<J.Val>}

law rec_unclosed_offset:
  {J.parse.res("[[1]") == P.Err{4, "\",\" or \"]\""} : P.Res<J.Val>}

# The JSON laws of json/LAWS.bend, on the grammar in json.bend
# ------------------------------------------------------------

def obj1(k: String, v: J.Val) -> J.Val:
  J.Obj{Map.set(&2, J.Val, Map.new(&2, J.Val), k, v)}

# RFC 8259 §3: literal names.
law parse_null:
  {J.parse("null") == Some{J.Null{}} : Maybe<&2, J.Val>}

law parse_true:
  {J.parse("true") == Some{J.Flag{True{}}} : Maybe<&2, J.Val>}

law parse_false:
  {J.parse("false") == Some{J.Flag{False{}}} : Maybe<&2, J.Val>}

law parse_empty_arr:
  {J.parse("[]") == Some{J.Arr{Nil{}}} : Maybe<&2, J.Val>}

law parse_empty_obj:
  {J.parse("{}") == Some{J.Obj{Map.new(&2, J.Val)}} : Maybe<&2, J.Val>}

# §2: one value per text.
law trailing_junk:
  {J.parse("null x") == None{} : Maybe<&2, J.Val>}

law parse_nested:
  {J.parse("{\"a\":[1,{\"b\":null}],\"c\":\"x\"}") == Some{J.Obj{Map.set(&2, J.Val, Map.set(&2, J.Val, Map.new(&2, J.Val), "a", J.Arr{[J.Num{"1"}, obj1("b", J.Null{})]}), "c", J.Str{"x"})}} : Maybe<&2, J.Val>}

# §2: insignificant whitespace around structural characters.
law parse_ws:
  {J.parse(" \t{ \"a\" :\n[ 1 , 2 ]\r\n} ") == Some{obj1("a", J.Arr{[J.Num{"1"}, J.Num{"2"}]})} : Maybe<&2, J.Val>}

law parse_deep:
  {J.parse("[[[[[]]]]]") == Some{J.Arr{[J.Arr{[J.Arr{[J.Arr{[J.Arr{Nil{}}]}]}]}]}} : Maybe<&2, J.Val>}

# §4: names SHOULD be unique; like most parsers, the last one wins.
law dup_key_last:
  {J.parse("{\"a\":1,\"a\":2}") == Some{obj1("a", J.Num{"2"})} : Maybe<&2, J.Val>}

# §6: number grammar; the text is kept exactly.
law num_neg_frac_exp:
  {J.parse("-12.5e+3") == Some{J.Num{"-12.5e+3"}} : Maybe<&2, J.Val>}

law num_neg_zero:
  {J.parse("-0") == Some{J.Num{"-0"}} : Maybe<&2, J.Val>}

law num_big_exp:
  {J.parse("1E400") == Some{J.Num{"1E400"}} : Maybe<&2, J.Val>}

law num_leading_zero_rejects:
  {J.parse("01") == None{} : Maybe<&2, J.Val>}

law num_bare_minus_rejects:
  {J.parse("-") == None{} : Maybe<&2, J.Val>}

law num_dot_end_rejects:
  {J.parse("1.") == None{} : Maybe<&2, J.Val>}

law num_dot_start_rejects:
  {J.parse(".5") == None{} : Maybe<&2, J.Val>}

law num_exp_end_rejects:
  {J.parse("1e") == None{} : Maybe<&2, J.Val>}

law num_plus_rejects:
  {J.parse("+1") == None{} : Maybe<&2, J.Val>}

# §7: escapes.
law str_escapes:
  {J.parse("\"a\\\"b\\\\c\\/d\\n\\t\"") == Some{J.Str{"a\"b\\c/d\n\t"}} : Maybe<&2, J.Val>}

law str_unicode_pair:
  {J.parse("\"\\u00e9\\ud83d\\ude00\"") == Some{J.Str{"é😀"}} : Maybe<&2, J.Val>}

# §8.2: an unpaired surrogate becomes U+FFFD.
law str_lone_surrogate:
  {J.parse("\"\\ud83dx\"") == Some{J.Str{"\u{FFFD}x"}} : Maybe<&2, J.Val>}

law str_raw_control_rejects:
  {J.parse("\"a\nb\"") == None{} : Maybe<&2, J.Val>}

law str_bad_escape_rejects:
  {J.parse("\"\\x\"") == None{} : Maybe<&2, J.Val>}

law str_unterminated_rejects:
  {J.parse("\"abc") == None{} : Maybe<&2, J.Val>}

# §5, §4: structure.
law arr_trailing_comma_rejects:
  {J.parse("[1,]") == None{} : Maybe<&2, J.Val>}

law arr_missing_comma_rejects:
  {J.parse("[1 2]") == None{} : Maybe<&2, J.Val>}

law obj_missing_colon_rejects:
  {J.parse("{\"a\" 1}") == None{} : Maybe<&2, J.Val>}

law obj_trailing_comma_rejects:
  {J.parse("{\"a\":1,}") == None{} : Maybe<&2, J.Val>}

law obj_number_key_rejects:
  {J.parse("{1:2}") == None{} : Maybe<&2, J.Val>}

law unclosed_rejects:
  {J.parse("[{\"a\":[1]") == None{} : Maybe<&2, J.Val>}

law empty_rejects:
  {J.parse("  ") == None{} : Maybe<&2, J.Val>}

# The Json encoder's text parses back. It writes UTF-8, so the text here is ASCII.
law roundtrip:
  {J.parse(Bytes.to_string(Json.encode.bytes(J.to_json(J.Obj{Map.set(&2, J.Val, Map.new(&2, J.Val), "k\"ey", J.Arr{[J.Str{"a\n\u{1}"}, J.Null{}, J.Num{"-0.5"}]})})))) == Some{J.Obj{Map.set(&2, J.Val, Map.new(&2, J.Val), "k\"ey", J.Arr{[J.Str{"a\n\u{1}"}, J.Null{}, J.Num{"-0.5"}]})}} : Maybe<&2, J.Val>}
