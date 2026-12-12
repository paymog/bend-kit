import Base
import ./pure.bend as R
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./encode-domain.bend as Domain
import ../lemmas/array.bend as Tree
import ../bytes/bytes.bend as Local
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./delimiter-proof.bend as D
import ./stream-trace.bend as Trace
import ./stream-trace-proof.bend as Stream
import ./trace-buffer-proof.bend as TraceBuf
import ./encode-view.bend as View
import ./roundtrip-wire.bend as Wire
import ./decode-wire-forest-proof.bend as Walk

# Admission is recursive: no CR/LF in line fields, a three-byte verbatim format,
# complete map pairs, and complete attribute pairs followed by one reply.
law encode_admits_exactly_resp_values:
  for v: R.Val
  {Domain.present(R.encode(v)) == Domain.encodable(v) : Bool}

# A representable value with canonical payloads decodes from its encoding
# with the original buffer and value, and a cursor at the end of the buffer.
law decode_encode_roundtrip:
  for -v: R.Val
  for +view: View.V
  for -buf: Bytes.Bytes
  for +limit: Nat
  for fits: N.le(limit,L.pow2(32n))
  for domain: Wire.Domain(Con{view,Nil{}},limit)
  for room: Wire.Fits(Con{view,Nil{}},limit)
  for same: {Walk.value(view) == v : R.Val}
  for accepted: {R.encode(v) == Some{buf} : Maybe<&1,Bytes.Bytes>}
  {R.decode(buf,0) == Wire.reply(buf,v) : Bytes.Bytes & R.Step}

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

# Every emitted reply or rejection agrees with the reader fed once. Earlier
# Wants leave that reader alone; after the last feed even Want must agree.
law feed_next_chunking:
  for +trace: Trace.Trace
  for +len: U32
  for +a: Tree.Tree<U32>
  for +limit: Nat
  for +valid: TraceBuf.Valid<len,a,limit>
  for domain: Stream.Admissible(trace,limit)
  for +fits: N.le(limit,L.pow2(32n))
  for +empty: N.lt(3n,limit)
  for joined: {TraceBuf.Text(len,a) == Trace.unseen(trace) : String}
  Trace.agrees(trace,R.reader(),R.feed(R.reader(),buffer(len,a)))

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

# ---- fixtures

def nested() -> String:
  "|1\r\n+ttl\r\n:3600\r\n%2\r\n$1\r\nk\r\n*4\r\n:-7\r\n_\r\n#t\r\n$4\r\nv\r\n1\r\n+s\r\n~2\r\n,1.5\r\n=8\r\ntxt:a\r\nb\r\n"

def resp2() -> String:
  "*3\r\n$3\r\nGET\r\n$-1\r\n*-1\r\n"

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
