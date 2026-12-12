import Base
import ./pure.bend as R
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./encode-domain.bend as Domain
import ../lemmas/array.bend as Tree
import ../bytes/bytes.bend as Local
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./delimiter-proof.bend as D

# Admission is recursive: no CR/LF in line fields, a three-byte verbatim format,
# complete map pairs, and complete attribute pairs followed by one reply.
law encode_admits_exactly_resp_values:
  for v: R.Val
  {Domain.present(R.encode(v)) == Domain.encodable(v) : Bool}

# A successful decode and an unchunked reader agree on the value and next byte.
law decode_agrees_with_unchunked_next:
  for input: Bytes.Bytes
  for -out: Bytes.Bytes
  for -v: R.Val
  for +end: U32
  for got: {R.decode(input,0) == (out,R.Reply{v,end}) : Bytes.Bytes & R.Step}
  {R.next(R.Reader{input,0,R.SHead{0,Nil{}}}) ==
    (R.Reader{out,end,R.SHead{end,Nil{}}},R.Got{v}) : R.Reader & R.Next}

def buffer(+len: U32,t: Tree.Tree<U32>) -> Bytes.Bytes:
  Bytes.Bytes{len,Tree.reify(U32,t)}

def canonical(+len: U32,t: Tree.Tree<U32>) -> Bool:
  Local.canonical(Local.Bytes{len,Tree.reify(U32,t)})

# Every proper byte prefix of a single valid reply requests more bytes.
law proper_prefix_needs_more:
  for +old: U32
  for +a: Tree.Tree<U32>
  for +len: U32
  for +b: Tree.Tree<U32>
  for +tail: String
  for +count: Nat
  for +limit: Nat
  for ca: {canonical(old,a) == True{} : Bool}
  for cb: {canonical(len,b) == True{} : Bool}
  for sa: N.lt(Nat.add(U32.to_nat(old),3n),limit)
  for sb: N.lt(Nat.add(U32.to_nat(len),3n),limit)
  for fits: N.le(limit,L.pow2(32n))
  for width: N.lt(2n,limit)
  for joined: {Bytes.to_string(buffer(len,b)) == Bytes.to_string(buffer(old,a)) ++ tail : String}
  for nonempty: {String.length(tail) == 1n+count : Nat}
  for +short: N.lt(U32.to_nat(old),U32.to_nat(len))
  for -v: R.Val
  for got: {R.decode(buffer(len,b),0) == (buffer(len,b),R.Reply{v,len}) : Bytes.Bytes & R.Step}
  {R.decode(buffer(old,a),0) == (buffer(old,a),R.More{}) : Bytes.Bytes & R.Step}

def byte_value(r: Bytes.Bytes & U32) -> U32:
  (b,v) = r
  v

# If an item's type byte arrived but its CRLF did not, the actual parked reader
# on an extended buffer behaves like a fresh scan of the same item and stack.
law resume_line_agreement:
  for +fuel: Nat
  for +prior_fuel: Nat
  for +kind: U32
  for +pos: U32
  for -stack: List<&1,R.Frame>
  for +old: U32
  for +a: Tree.Tree<U32>
  for +len: U32
  for +b: Tree.Tree<U32>
  for +tail: String
  for +extra: Nat
  for +limit: Nat
  for +ca: {canonical(old,a) == True{} : Bool}
  for +cb: {canonical(len,b) == True{} : Bool}
  for +sa: N.lt(Nat.add(U32.to_nat(old),3n),limit)
  for +sb: N.lt(Nat.add(U32.to_nat(len),3n),limit)
  for +fits: N.le(limit,L.pow2(32n))
  for extends: N.le(U32.to_nat(old),U32.to_nat(len))
  for joined: {Bytes.to_string(buffer(len,b)) == Bytes.to_string(buffer(old,a)) ++ tail : String}
  for width: N.lt(2n,limit)
  for +inside: N.lt(U32.to_nat(pos),U32.to_nat(old))
  for seen: {byte_value(R.byte(buffer(old,a),pos)) == kind : U32}
  for known: {R.known(kind) == True{} : Bool}
  for more: {String.length(tail) == 1n+extra : Nat}
  for miss: {Bytes.find.from(buffer(old,a),"\r\n",U32.add(pos,1)) == (buffer(old,a),None{}) : Bytes.Bytes & Maybe<&2,U32>}
  {R.run.state(1n+fuel,(buffer(len,b),R.SHead{pos,stack})) ==
    R.run.state(1n+fuel,D.replace_buffer(buffer(len,b),
      R.run.state(2n+prior_fuel,(buffer(old,a),R.SHead{pos,stack})))) : Bytes.Bytes & R.St}

def b(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

def dec.end(ok: Bool, v: R.Val) -> Maybe<&1, R.Val>:
  match ok:
    case True{}:
      Some{v}
    case False{}:
      None{}

def dec.of(r: Bytes.Bytes & R.Step) -> Maybe<&1, R.Val>:
  (buf, s) = r
  Bytes.Bytes{+len, a} = buf
  match s:
    case R.Reply{v, +i}:
      dec.end(U32.is_eq(i, len), v)
    case R.More{}:
      None{}
    case R.Bad{}:
      None{}

# One whole reply that fills the bytes.
def dec(+s: String) -> Maybe<&1, R.Val>:
  dec.of(R.decode(b(s), 0))

def dec.bytes(m: Maybe<&1, Bytes.Bytes>) -> Maybe<&1, R.Val>:
  match m:
    case Some{x}:
      dec.of(R.decode(x, 0))
    case None{}:
      None{}

def rt(v: R.Val) -> Maybe<&1, R.Val>:
  dec.bytes(R.encode(v))

def hexed(m: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, String>:
  match m:
    case Some{x}:
      Some{Bytes.to_string(x)}
    case None{}:
      None{}

def enc(v: R.Val) -> Maybe<&2, String>:
  hexed(R.encode(v))

def step.of(r: Bytes.Bytes & R.Step) -> R.Step:
  (x, s) = r
  s

def step(+s: String, +i: U32) -> R.Step:
  step.of(R.decode(b(s), i))

def int(+hi: U32, +lo: U32) -> R.Val:
  R.Int{hi, lo}

# ---- splits

def text(m: Maybe<&1, Bytes.Bytes>) -> String:
  match m:
    case Some{x}:
      Bytes.to_string(x)
    case None{}:
      "none"

def split.got(+want: String, r: R.Reader & R.Next) -> Bool:
  (rd, n) = r
  match n:
    case R.Got{v}:
      String.eq(text(R.encode(v)), want)
    case R.Want{}:
      False{}
    case R.Broken{}:
      False{}

# At k = len the first piece already holds the whole reply.
def split.fed(rest: Bytes.Bytes, +want: String, r: R.Reader & R.Next) -> Bool:
  (rd, n) = r
  match n:
    case R.Got{v}:
      String.eq(text(R.encode(v)), want)
    case R.Want{}:
      split.got(want, R.next(R.feed(rd, rest)))
    case R.Broken{}:
      False{}

def split.cut(+k: U32, +want: String, r: Bytes.Bytes & Bytes.Bytes) -> Bool:
  (whole, first) = r
  split.fed(Bytes.snd(Bytes.slice(whole, k, 4294967295)), want, R.next(R.feed(R.reader(), first)))

# The first k bytes, a decode attempt, then the rest: the reply comes out as it does whole.
def split.at(+s: String, +want: String, +k: U32) -> Bool:
  split.cut(k, want, Bytes.slice(b(s), 0, k))

def splits.go(n: Nat, +s: String, +want: String, +k: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(split.at(s, want, k), splits.go(p, s, want, (k + 1 : U32)))

def reenc(m: Maybe<&1, R.Val>) -> Maybe<&1, Bytes.Bytes>:
  match m:
    case Some{v}:
      R.encode(v)
    case None{}:
      None{}

# Every split point, 0 through len, against the reply decoded from the whole input.
def splits(+s: String) -> Bool:
  splits.go(U32.to_nat((Bytes.count(s, 0) + 1 : U32)), s, text(reenc(dec(s))), 0)

# ---- fixtures

def nested() -> String:
  "|1\r\n+ttl\r\n:3600\r\n%2\r\n$1\r\nk\r\n*4\r\n:-7\r\n_\r\n#t\r\n$4\r\nv\r\n1\r\n+s\r\n~2\r\n,1.5\r\n=8\r\ntxt:a\r\nb\r\n"

def resp2() -> String:
  "*3\r\n$3\r\nGET\r\n$-1\r\n*-1\r\n"

# Attribute, map, a bulk string holding CRLF, and a nested array, in 38 bytes.
def small() -> String:
  "|1\r\n+a\r\n:1\r\n%1\r\n$4\r\nv\r\n1\r\n*2\r\n:-7\r\n_\r\n"

# ---- decode(encode(v)) == v, one fixture per RESP3 type

law rt_simple:
  {rt(R.Simple{b("OK")}) == Some{R.Simple{b("OK")}} : Maybe<&1, R.Val>}

law rt_error:
  {rt(R.Error{b("ERR wrong type")}) == Some{R.Error{b("ERR wrong type")}} : Maybe<&1, R.Val>}

law rt_int_zero:
  {rt(int(0, 0)) == Some{int(0, 0)} : Maybe<&1, R.Val>}

law rt_int_minus_one:
  {rt(int(4294967295, 4294967295)) == Some{int(4294967295, 4294967295)} : Maybe<&1, R.Val>}

law rt_int_max:
  {rt(int(2147483647, 4294967295)) == Some{int(2147483647, 4294967295)} : Maybe<&1, R.Val>}

law rt_int_min:
  {rt(int(2147483648, 0)) == Some{int(2147483648, 0)} : Maybe<&1, R.Val>}

law rt_bulk:
  {rt(R.Bulk{b("a\r\nb")}) == Some{R.Bulk{b("a\r\nb")}} : Maybe<&1, R.Val>}

law rt_bulk_empty:
  {rt(R.Bulk{b("")}) == Some{R.Bulk{b("")}} : Maybe<&1, R.Val>}

law rt_array:
  {rt(R.Arr{[int(0, 1), R.Arr{[R.Bulk{b("x")}, R.Null{}]}, R.Arr{[]}]}) == Some{R.Arr{[int(0, 1), R.Arr{[R.Bulk{b("x")}, R.Null{}]}, R.Arr{[]}]}} : Maybe<&1, R.Val>}

law rt_null:
  {rt(R.Null{}) == Some{R.Null{}} : Maybe<&1, R.Val>}

law rt_true:
  {rt(R.Boolean{True{}}) == Some{R.Boolean{True{}}} : Maybe<&1, R.Val>}

law rt_false:
  {rt(R.Boolean{False{}}) == Some{R.Boolean{False{}}} : Maybe<&1, R.Val>}

law rt_double:
  {rt(R.Double{b("-1.5e-3")}) == Some{R.Double{b("-1.5e-3")}} : Maybe<&1, R.Val>}

law rt_bignum:
  {rt(R.BigNum{b("3492890328409238509324850943850943825024385")}) == Some{R.BigNum{b("3492890328409238509324850943850943825024385")}} : Maybe<&1, R.Val>}

law rt_bulk_error:
  {rt(R.BulkError{b("SYNTAX invalid\r\nsyntax")}) == Some{R.BulkError{b("SYNTAX invalid\r\nsyntax")}} : Maybe<&1, R.Val>}

law rt_verbatim:
  {rt(R.Verbatim{b("txt"), b("Some string")}) == Some{R.Verbatim{b("txt"), b("Some string")}} : Maybe<&1, R.Val>}

law rt_dict:
  {rt(R.Dict{[R.Simple{b("a")}, int(0, 1), R.Bulk{b("b")}, R.Dict{[R.Simple{b("c")}, R.Arr{[R.Null{}]}]}]}) == Some{R.Dict{[R.Simple{b("a")}, int(0, 1), R.Bulk{b("b")}, R.Dict{[R.Simple{b("c")}, R.Arr{[R.Null{}]}]}]}} : Maybe<&1, R.Val>}

law rt_dict_empty:
  {rt(R.Dict{[]}) == Some{R.Dict{[]}} : Maybe<&1, R.Val>}

law rt_set:
  {rt(R.Set{[R.Bulk{b("x")}, int(0, 2)]}) == Some{R.Set{[R.Bulk{b("x")}, int(0, 2)]}} : Maybe<&1, R.Val>}

law rt_attr:
  {rt(R.Attr{[R.Simple{b("key-popularity")}, R.Dict{[R.Bulk{b("a")}, R.Double{b("0.1923")}]}, R.Arr{[int(0, 2039123), int(0, 9543892)]}]}) == Some{R.Attr{[R.Simple{b("key-popularity")}, R.Dict{[R.Bulk{b("a")}, R.Double{b("0.1923")}]}, R.Arr{[int(0, 2039123), int(0, 9543892)]}]}} : Maybe<&1, R.Val>}

law rt_push:
  {rt(R.Push{[R.Bulk{b("message")}, R.Bulk{b("chan")}, R.Bulk{b("hi")}]}) == Some{R.Push{[R.Bulk{b("message")}, R.Bulk{b("chan")}, R.Bulk{b("hi")}]}} : Maybe<&1, R.Val>}

# ---- the wire form

law enc_nested:
  {enc(R.Attr{[R.Simple{b("ttl")}, int(0, 3600), R.Dict{[R.Bulk{b("k")}, R.Arr{[int(4294967295, 4294967289), R.Null{}, R.Boolean{True{}}, R.Bulk{b("v\r\n1")}]}, R.Simple{b("s")}, R.Set{[R.Double{b("1.5")}, R.Verbatim{b("txt"), b("a\r\nb")}]}]}]}) == Some{nested()} : Maybe<&2, String>}

law enc_command:
  {Bytes.to_string(R.encode.command(R.args(["SET", "k", "v"]))) == "*3\r\n$3\r\nSET\r\n$1\r\nk\r\n$1\r\nv\r\n" : String}

# ---- RESP2 replies and malformed input

law dec_resp2_nulls:
  {dec(resp2()) == Some{R.Arr{[R.Bulk{b("GET")}, R.Null{}, R.Null{}]}} : Maybe<&1, R.Val>}

law dec_int_overflow:
  {dec(":9223372036854775808\r\n") == None{} : Maybe<&1, R.Val>}

law dec_int_min:
  {dec(":-9223372036854775808\r\n") == Some{int(2147483648, 0)} : Maybe<&1, R.Val>}

law dec_next:
  {step("+a\r\n:1\r\n", 4) == R.Reply{int(0, 1), 8} : R.Step}

law dec_bad_type:
  {step("?\r\n", 0) == R.Bad{} : R.Step}

law dec_bad_length:
  {step("$3\r\nabcd\r\n", 0) == R.Bad{} : R.Step}

law dec_bad_digit:
  {step("*1x\r\n", 0) == R.Bad{} : R.Step}

# ---- a reply split at any point decodes as it does whole

law split_small:
  {splits(small()) == True{} : Bool}

law split_resp2:
  {splits(resp2()) == True{} : Bool}
