# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import ./hash.bend as Hash

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def b(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

def v32(r: Bytes.Bytes & U32) -> U32:
  (x, h) = r
  h

def v64(r: Bytes.Bytes & Hash.W64) -> Hash.W64:
  (x, h) = r
  h

def iota.go(n: Nat, +i: U32) -> String:
  match n:
    case 0n:
      SNil{}
    case 1n+p:
      SCon{Chr{i}, iota.go(p, (i + 1 : U32))}

# The bytes 0, 1, ..., n - 1.
def iota(n: Nat) -> Bytes.Bytes:
  b(iota.go(n, 0))

def ones.go(n: Nat) -> String:
  match n:
    case 0n:
      SNil{}
    case 1n+p:
      SCon{Chr{255}, ones.go(p)}

# n bytes of 0xff: enough of them push both Adler sums past 65521.
def ones(n: Nat) -> Bytes.Bytes:
  b(ones.go(n))

# SipHash-1-3 with the reference key 00 01 .. 0f.
def sip(n: Nat) -> Hash.W64:
  v64(Hash.siphash13(iota(n), Hash.W64{117835012, 50462976}, Hash.W64{252579084, 185207048}))

def sip24(n: Nat) -> Hash.W64:
  v64(Hash.siphash24(iota(n), Hash.W64.of(117835012, 50462976), Hash.W64.of(252579084, 185207048)))

def show.t1(v: Hash.W64) -> String:
  match v:
    case Hash.W64{x0, x1}:
      "W64{" ++ U32.show(x0) ++ ", " ++ U32.show(x1) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # A W64 is {hi, lo}: 0xcbf29ce484222325 is {0xcbf29ce4, 0x84222325}, in decimal.
    # FNV-1a: the published vectors of draft-eastlake-fnv §B.
    fx("fnv1a32_empty", U32.show(v32(Hash.fnv1a32(b("")))), U32.show(2166136261))
    fx("fnv1a32_a", U32.show(v32(Hash.fnv1a32(b("a")))), U32.show(3826002220))
    fx("fnv1a32_foobar", U32.show(v32(Hash.fnv1a32(b("foobar")))), U32.show(3214735720))
    fx("fnv1a64_empty", show.t1(v64(Hash.fnv1a64(b("")))), show.t1(Hash.W64{3421674724, 2216829733}))
    fx("fnv1a64_a", show.t1(v64(Hash.fnv1a64(b("a")))), show.t1(Hash.W64{2942557260, 2248273036}))
    fx("fnv1a64_foobar", show.t1(v64(Hash.fnv1a64(b("foobar")))), show.t1(Hash.W64{2241085809, 4147734504}))
    # xxHash: the reference implementation's values. Inputs of 16 and 32 bytes or more take the striped path.
    fx("xxh32_empty", U32.show(v32(Hash.xxh32(b(""), 0))), U32.show(46947589))
    fx("xxh32_a", U32.show(v32(Hash.xxh32(b("a"), 0))), U32.show(1426945110))
    fx("xxh32_abc", U32.show(v32(Hash.xxh32(b("abc"), 0))), U32.show(852579327))
    fx("xxh32_16", U32.show(v32(Hash.xxh32(b("0123456789abcdef"), 0))), U32.show(3267648361))
    fx("xxh32_spam", U32.show(v32(Hash.xxh32(b("Nobody inspects the spammish repetition"), 0))), U32.show(3794352943))
    fx("xxh32_fox", U32.show(v32(Hash.xxh32(b("The quick brown fox jumps over the lazy dog"), 0))), U32.show(3898516702))
    fx("xxh32_seed", U32.show(v32(Hash.xxh32(b("Nobody inspects the spammish repetition"), 1))), U32.show(1396992490))
    fx("xxh64_empty", show.t1(v64(Hash.xxh64(b(""), Hash.W64{0, 0}))), show.t1(Hash.W64{4014398263, 1373170073}))
    fx("xxh64_a", show.t1(v64(Hash.xxh64(b("a"), Hash.W64{0, 0}))), show.t1(Hash.W64{3528377585, 2844552795}))
    fx("xxh64_foobar", show.t1(v64(Hash.xxh64(b("foobar"), Hash.W64{0, 0}))), show.t1(Hash.W64{2729051629, 2424679161}))
    fx("xxh64_16", show.t1(v64(Hash.xxh64(b("0123456789abcdef"), Hash.W64{0, 0}))), show.t1(Hash.W64{1549504707, 1312255243}))
    fx("xxh64_spam", show.t1(v64(Hash.xxh64(b("Nobody inspects the spammish repetition"), Hash.W64{0, 0}))), show.t1(Hash.W64{4224624700, 2318896113}))
    fx("xxh64_fox", show.t1(v64(Hash.xxh64(b("The quick brown fox jumps over the lazy dog"), Hash.W64{0, 0}))), show.t1(Hash.W64{186920246, 534409660}))
    fx("xxh64_seed", show.t1(v64(Hash.xxh64(b("The quick brown fox jumps over the lazy dog"), Hash.W64{0, 1}))), show.t1(Hash.W64{3746599350, 3671246555}))
    # SipHash-1-3: Rust's reference vectors, message 00 01 .. n-1 under key 00 01 .. 0f.
    fx("siphash13_0", show.t1(sip(0n)), show.t1(Hash.W64{2880176472, 84919516}))
    fx("siphash13_1", show.t1(sip(1n)), show.t1(Hash.W64{3388251123, 2102905491}))
    fx("siphash13_7", show.t1(sip(7n)), show.t1(Hash.W64{3549592984, 2612072768}))
    fx("siphash13_8", show.t1(sip(8n)), show.t1(Hash.W64{915445009, 2368313998}))
    fx("siphash13_15", show.t1(sip(15n)), show.t1(Hash.W64{3542145133, 709990742}))
    fx("siphash13_63", show.t1(sip(63n)), show.t1(Hash.W64{2635698274, 3082531752}))
    # SipHash-2-4: the paper's reference vectors, key 00..0f and message 00..n-1.
    fx("siphash24_0", show.t1(sip24(0n)), show.t1(Hash.W64.of(1919933255, 3708685873)))
    fx("siphash24_1", show.t1(sip24(1n)), show.t1(Hash.W64.of(1962424773, 2480695293)))
    fx("siphash24_7", show.t1(sip24(7n)), show.t1(Hash.W64.of(2869035253, 2332152119)))
    fx("siphash24_8", show.t1(sip24(8n)), show.t1(Hash.W64.of(2482369913, 2593334370)))
    fx("siphash24_15", show.t1(sip24(15n)), show.t1(Hash.W64.of(2703870561, 1237206501)))
    fx("siphash24_63", show.t1(sip24(63n)), show.t1(Hash.W64.of(2508862028, 3943056754)))
    # CRC-32 and Adler-32: the values zlib computes.
    fx("crc32_empty", U32.show(v32(Hash.crc32(b("")))), U32.show(0))
    fx("crc32_hello", U32.show(v32(Hash.crc32(b("hello")))), U32.show(907060870))
    fx("crc32_fox", U32.show(v32(Hash.crc32(b("The quick brown fox jumps over the lazy dog")))), U32.show(1095738169))
    fx("adler32_empty", U32.show(v32(Hash.adler32(b("")))), U32.show(1))
    fx("adler32_hello", U32.show(v32(Hash.adler32(b("hello")))), U32.show(103547413))
    fx("adler32_fox", U32.show(v32(Hash.adler32(b("The quick brown fox jumps over the lazy dog")))), U32.show(1541148634))
    fx("adler32_ff512", U32.show(v32(Hash.adler32(ones(512n)))), U32.show(519175696))
    # Python zlib.adler32: two maximal blocks and a three-byte tail.
    fx("adler32_ff11107", U32.show(v32(Hash.adler32(ones(11107n)))), U32.show(2867477027))
    fx("crc32_ff127", U32.show(v32(Hash.crc32(ones(127n)))), U32.show(2464676481))
    fx("crc32_ff128", U32.show(v32(Hash.crc32(ones(128n)))), U32.show(1697469516))
    fx("crc32_ff149", U32.show(v32(Hash.crc32(ones(149n)))), U32.show(2129308468))
    fx("crc32_ff512", U32.show(v32(Hash.crc32(ones(512n)))), U32.show(3179004831))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 44 fixtures")
