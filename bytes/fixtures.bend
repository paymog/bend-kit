# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./bytes.bend as Bytes
import bend-kit-int@0.3.3.0/int.bend as Int

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def bytes(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{h, t}:
      SCon{Chr{h}, bytes(t)}

def of(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

def str(b: Bytes.Bytes) -> String:
  Bytes.to_string(b)

def val(r: Bytes.Bytes & Maybe<&2, U32>) -> Maybe<&2, U32>:
  (b, x) = r
  x

def val64(r: Bytes.Bytes & Maybe<&2, Int.U64>) -> Maybe<&2, Int.U64>:
  (b, x) = r
  x

def w64(+hi: U32, +lo: U32) -> Int.U64:
  Int.U64.or(Int.U64.shl(Int.U64.from_u32(hi), 32n), Int.U64.from_u32(lo))

def num(r: Bytes.Bytes & U32) -> U32:
  (b, n) = r
  n

def rightb(r: Bytes.Bytes & Bytes.Bytes) -> Bytes.Bytes:
  Bytes.snd(r)

def same(r: Bytes.Bytes & Bytes.Bytes & Bool) -> Bool:
  (a, b, ok) = r
  ok

def yes(r: Bytes.Bytes & Bool) -> Bool:
  (b, ok) = r
  ok

def strs(xs: List<&1, Bytes.Bytes>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      Con{str(x), strs(t)}

def order(r: Bytes.Bytes & Bytes.Bytes & Cmp) -> Cmp:
  (a, b, c) = r
  c

def dec(m: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{b}:
      Some{str(b)}

def same.dec(m: Maybe<&1, Bytes.Bytes>, +s: String) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{b}:
      same(Bytes.eq(b, of(s)))

def show.cmp(c: Cmp) -> String:
  match c:
    case LT{}:
      "LT"
    case EQ{}:
      "EQ"
    case GT{}:
      "GT"

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t1(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ U32.show(x) ++ "}"

def show.t3(v: Int.U64) -> String:
  Int.U64.show(v)

def show.t2(m: Maybe<&2, Int.U64>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t3(x) ++ "}"

def show.t4.go(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.str(h) ++ " " ++ show.t4.go(t)

def show.t4(xs: List<&2, String>) -> String:
  "[" ++ show.t4.go(xs)

def show.t5(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.str(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("new_zeros", str(Bytes.new(5)), bytes([0, 0, 0, 0, 0]))
    fx("length_of", U32.show(num(Bytes.length(of("hello")))), U32.show(5))
    fx("get_first", show.t1(val(Bytes.get(of("hello"), 0))), show.t1(Some{104}))
    fx("get_second_word", show.t1(val(Bytes.get(of("hello"), 4))), show.t1(Some{111}))
    # The word has room for 4 bytes, but index 2 is past len.
    fx("get_past_len", show.t1(val(Bytes.get(of("hi"), 2))), show.t1(None{}))
    fx("set_middle", str(Bytes.set(of("abc"), 1, 120)), "axc")
    fx("set_second_word", str(Bytes.set(of("hello"), 4, 33)), "hell!")
    fx("set_past_len", str(Bytes.set(of("abc"), 3, 120)), "abc")
    # RFC 9112 §2.1: the header section ends at the first empty line.
    fx("find_header_end", show.t1(val(Bytes.find(of("GET / HTTP/1.1\r\n\r\nbody"), "\r\n\r\n"))), show.t1(Some{14}))
    fx("find_across_words", show.t1(val(Bytes.find(of("abc\r\n\r\nx"), "\r\n\r\n"))), show.t1(Some{3}))
    fx("find_first_of_two", show.t1(val(Bytes.find(of("xabab"), "ab"))), show.t1(Some{1}))
    fx("find_at_end", show.t1(val(Bytes.find(of("xyzab"), "ab"))), show.t1(Some{3}))
    fx("find_missing", show.t1(val(Bytes.find(of("hello"), "lx"))), show.t1(None{}))
    fx("find_needle_too_long", show.t1(val(Bytes.find(of("ab"), "abc"))), show.t1(None{}))
    fx("find_empty_needle", show.t1(val(Bytes.find(of("ab"), ""))), show.t1(Some{0}))
    fx("eq_same", Bool.show(same(Bytes.eq(of("hello"), of("hello")))), Bool.show(True{}))
    fx("eq_last_byte", Bool.show(same(Bytes.eq(of("hello"), of("hellp")))), Bool.show(False{}))
    fx("eq_length", Bool.show(same(Bytes.eq(of("hell"), of("hello")))), Bool.show(False{}))
    fx("eq_empty", Bool.show(same(Bytes.eq(of(""), of("")))), Bool.show(True{}))
    # A buffer that was written to equals a fresh one with the same bytes.
    fx("eq_after_set", Bool.show(same(Bytes.eq(Bytes.set(of("abc"), 1, 98), of("abc")))), Bool.show(True{}))
    fx("push_grow_and_mask", Bytes.to_string(Bytes.push(Bytes.push(of("abc"), 100), 357)), "abcde")
    fx("push_empty", Bytes.to_string(Bytes.push(Bytes.new(0), 97)), "a")
    fx("push_next_growth", Bytes.to_string(Bytes.push(of("abcdefgh"), 105)), "abcdefghi")
    fx("eq_after_append", Bool.show(same(Bytes.eq(Bytes.append(of("ab"), of("cde")), of("abcde")))), Bool.show(True{}))
    # Word copies leave the bytes past len at 0, so eq still compares whole words.
    fx("eq_after_slice", Bool.show(same(Bytes.eq(rightb(Bytes.slice(of("xhello, world"), 1, 12)), of("hello, world")))), Bool.show(True{}))
    fx("eq_after_aligned_append", Bool.show(same(Bytes.eq(Bytes.append(of("abcd"), of("efg")), of("abcdefg")))), Bool.show(True{}))
    fx("eq_after_appends", Bool.show(same(Bytes.eq(Bytes.append(Bytes.append(of("a"), of("bc")), of("defgh")), of("abcdefgh")))), Bool.show(True{}))
    # Integers in both byte orders, inside a word, across words, and past len.
    fx("u16be_at", show.t1(val(Bytes.get.u16be(of(bytes([1, 2, 3])), 1))), show.t1(Some{515}))
    fx("u16le_at", show.t1(val(Bytes.get.u16le(of(bytes([1, 2, 3])), 1))), show.t1(Some{770}))
    fx("u32be_across_words", show.t1(val(Bytes.get.u32be(of(bytes([0, 1, 2, 3, 4, 5])), 1))), show.t1(Some{16909060}))
    fx("u32le_across_words", show.t1(val(Bytes.get.u32le(of(bytes([0, 1, 2, 3, 4, 5])), 1))), show.t1(Some{67305985}))
    fx("u32be_top", show.t1(val(Bytes.get.u32be(of(bytes([255, 255, 255, 255])), 0))), show.t1(Some{4294967295}))
    fx("u32_past_len", show.t1(val(Bytes.get.u32le(of("abc"), 0))), show.t1(None{}))
    fx("u16_past_len", show.t1(val(Bytes.get.u16be(of("abc"), 2))), show.t1(None{}))
    fx("set_u16be_at", str(Bytes.set.u16be(of("xxxx"), 1, 258)), bytes([120, 1, 2, 120]))
    fx("set_u16le_masks", str(Bytes.set.u16le(of("ab"), 0, 65601)), bytes([65, 0]))
    fx("set_u32be_across_words", str(Bytes.set.u32be(Bytes.new(6), 2, 16909060)), bytes([0, 0, 1, 2, 3, 4]))
    fx("set_u32le_across_words", str(Bytes.set.u32le(Bytes.new(6), 1, 16909060)), bytes([0, 4, 3, 2, 1, 0]))
    fx("set_u16_past_len", str(Bytes.set.u16le(of("abc"), 2, 0)), "abc")
    fx("u16be_roundtrip", show.t1(val(Bytes.get.u16be(Bytes.set.u16be(Bytes.new(7), 3, 48879), 3))), show.t1(Some{48879}))
    fx("u16le_roundtrip", show.t1(val(Bytes.get.u16le(Bytes.set.u16le(Bytes.new(7), 3, 48879), 3))), show.t1(Some{48879}))
    fx("u32be_roundtrip", show.t1(val(Bytes.get.u32be(Bytes.set.u32be(Bytes.new(7), 3, 3735928559), 3))), show.t1(Some{3735928559}))
    fx("u32le_roundtrip", show.t1(val(Bytes.get.u32le(Bytes.set.u32le(Bytes.new(7), 3, 3735928559), 3))), show.t1(Some{3735928559}))

def run.part1() -> IO(Unit):
  do IO<Unit>:
    # 0x0102030405060708 and 0xDEADBEEFCAFEBABE, as high and low words.
    fx("u64be_across_words", show.t2(val64(Bytes.get.u64be(of(bytes([0, 1, 2, 3, 4, 5, 6, 7, 8, 9])), 1))), show.t2(Some{w64(16909060, 84281096)}))
    fx("u64le_across_words", show.t2(val64(Bytes.get.u64le(of(bytes([0, 8, 7, 6, 5, 4, 3, 2, 1, 9])), 1))), show.t2(Some{w64(16909060, 84281096)}))
    fx("u64be_top", show.t2(val64(Bytes.get.u64be(of(bytes([255, 255, 255, 255, 255, 255, 255, 255])), 0))), show.t2(Some{Int.U64.MAX()}))
    fx("u64_past_len", show.t2(val64(Bytes.get.u64le(of("abcdefg"), 0))), show.t2(None{}))
    fx("u64_half_past_len", show.t2(val64(Bytes.get.u64be(of("abcdefghi"), 2))), show.t2(None{}))
    fx("set_u64be_across_words", str(Bytes.set.u64be(Bytes.new(10), 1, w64(16909060, 84281096))), bytes([0, 1, 2, 3, 4, 5, 6, 7, 8, 0]))
    fx("set_u64le_across_words", str(Bytes.set.u64le(Bytes.new(10), 1, w64(16909060, 84281096))), bytes([0, 8, 7, 6, 5, 4, 3, 2, 1, 0]))
    fx("set_u64_half_past_len", str(Bytes.set.u64be(of("abcdefghi"), 2, Int.U64.MAX())), "abcdefghi")
    fx("u64be_roundtrip", show.t2(val64(Bytes.get.u64be(Bytes.set.u64be(Bytes.new(12), 3, w64(3735928559, 3405691582)), 3))), show.t2(Some{w64(3735928559, 3405691582)}))
    fx("u64le_roundtrip", show.t2(val64(Bytes.get.u64le(Bytes.set.u64le(Bytes.new(12), 3, w64(3735928559, 3405691582)), 3))), show.t2(Some{w64(3735928559, 3405691582)}))
    fx("find_from_later", show.t1(val(Bytes.find.from(of("abcabc"), "bc", 2))), show.t1(Some{4}))
    fx("find_from_at_start", show.t1(val(Bytes.find.from(of("abcabc"), "bc", 1))), show.t1(Some{1}))
    fx("find_from_too_late", show.t1(val(Bytes.find.from(of("abcabc"), "bc", 5))), show.t1(None{}))
    fx("find_from_empty_at_len", show.t1(val(Bytes.find.from(of("ab"), "", 2))), show.t1(Some{2}))
    fx("find_from_past_len", show.t1(val(Bytes.find.from(of("ab"), "", 3))), show.t1(None{}))
    fx("rfind_last", show.t1(val(Bytes.rfind(of("abcabc"), "bc"))), show.t1(Some{4}))
    fx("rfind_at_end", show.t1(val(Bytes.rfind(of("abcabc"), "abc"))), show.t1(Some{3}))
    fx("rfind_at_zero", show.t1(val(Bytes.rfind(of("abcx"), "ab"))), show.t1(Some{0}))
    fx("rfind_missing", show.t1(val(Bytes.rfind(of("hello"), "lx"))), show.t1(None{}))
    fx("rfind_too_long", show.t1(val(Bytes.rfind(of("ab"), "abc"))), show.t1(None{}))
    fx("rfind_empty", show.t1(val(Bytes.rfind(of("ab"), ""))), show.t1(Some{2}))
    fx("starts_with_method", Bool.show(yes(Bytes.starts_with(of("GET / HTTP/1.1"), "GET "))), Bool.show(True{}))
    fx("starts_with_other", Bool.show(yes(Bytes.starts_with(of("GET / HTTP/1.1"), "GEX"))), Bool.show(False{}))
    fx("starts_with_too_long", Bool.show(yes(Bytes.starts_with(of("GE"), "GET"))), Bool.show(False{}))
    fx("starts_with_empty", Bool.show(yes(Bytes.starts_with(of(""), ""))), Bool.show(True{}))
    fx("ends_with_crlf", Bool.show(yes(Bytes.ends_with(of("abcde\r\n"), "\r\n"))), Bool.show(True{}))
    fx("ends_with_other", Bool.show(yes(Bytes.ends_with(of("abcde\r\n"), "e\n"))), Bool.show(False{}))
    fx("ends_with_too_long", Bool.show(yes(Bytes.ends_with(of("ab"), "xab"))), Bool.show(False{}))
    fx("split_fields", show.t4(strs(Bytes.split(of("a,b,,c"), ","))), show.t4(["a", "b", "", "c"]))
    fx("split_ends", show.t4(strs(Bytes.split(of(",a,"), ","))), show.t4(["", "a", ""]))
    # Matches do not overlap: the second "aa" in "aaa" starts inside the first.
    fx("split_no_overlap", show.t4(strs(Bytes.split(of("aaa"), "aa"))), show.t4(["", "a"]))
    fx("split_lines", show.t4(strs(Bytes.split(of("k: v\r\nx: y"), "\r\n"))), show.t4(["k: v", "x: y"]))
    fx("split_empty_sep", show.t4(strs(Bytes.split(of("abc"), ""))), show.t4(["abc"]))
    fx("split_empty", show.t4(strs(Bytes.split(of(""), ","))), show.t4([""]))
    fx("split_sep_too_long", show.t4(strs(Bytes.split(of("ab"), "abc"))), show.t4(["ab"]))
    # Byte order, not word order: the first byte decides, and bytes are unsigned.
    fx("cmp_first_byte", show.cmp(order(Bytes.cmp(of("ba"), of("ab")))), show.cmp(GT{}))
    fx("cmp_last_byte", show.cmp(order(Bytes.cmp(of("abc"), of("abd")))), show.cmp(LT{}))
    fx("cmp_second_word", show.cmp(order(Bytes.cmp(of("abcde"), of("abcdf")))), show.cmp(LT{}))
    fx("cmp_unsigned", show.cmp(order(Bytes.cmp(of(bytes([255])), of(bytes([1]))))), show.cmp(GT{}))
    fx("cmp_prefix", show.cmp(order(Bytes.cmp(of("ab"), of("abc")))), show.cmp(LT{}))

def run.part2() -> IO(Unit):
  do IO<Unit>:
    # A 0 byte past the shorter one's end still makes the longer one greater.
    fx("cmp_zero_tail", show.cmp(order(Bytes.cmp(of(bytes([97, 98, 0])), of("ab")))), show.cmp(GT{}))
    fx("cmp_equal", show.cmp(order(Bytes.cmp(of("hello"), of("hello")))), show.cmp(EQ{}))
    fx("to_hex_octets", Bytes.to_hex(of(bytes([0, 15, 16, 171, 255]))), "000f10abff")
    fx("to_hex_empty", Bytes.to_hex(of("")), "")
    fx("from_hex_either_case", show.t5(dec(Bytes.from_hex("000F10abff"))), show.t5(Some{bytes([0, 15, 16, 171, 255])}))
    fx("from_hex_odd", show.t5(dec(Bytes.from_hex("abc"))), show.t5(None{}))
    fx("from_hex_bad_char", show.t5(dec(Bytes.from_hex("0g"))), show.t5(None{}))
    # RFC 4648 §10 test vectors.
    fx("base64_empty", Bytes.to_base64(of("")), "")
    fx("base64_f", Bytes.to_base64(of("f")), "Zg==")
    fx("base64_fo", Bytes.to_base64(of("fo")), "Zm8=")
    fx("base64_foo", Bytes.to_base64(of("foo")), "Zm9v")
    fx("base64_foob", Bytes.to_base64(of("foob")), "Zm9vYg==")
    fx("base64_fooba", Bytes.to_base64(of("fooba")), "Zm9vYmE=")
    fx("base64_foobar", Bytes.to_base64(of("foobar")), "Zm9vYmFy")
    fx("base64_high_octets", Bytes.to_base64(of(bytes([251, 255]))), "+/8=")
    fx("from_base64_f", show.t5(dec(Bytes.from_base64("Zg=="))), show.t5(Some{"f"}))
    fx("from_base64_fo", show.t5(dec(Bytes.from_base64("Zm8="))), show.t5(Some{"fo"}))
    fx("from_base64_foobar", show.t5(dec(Bytes.from_base64("Zm9vYmFy"))), show.t5(Some{"foobar"}))
    fx("from_base64_fooba", show.t5(dec(Bytes.from_base64("Zm9vYmE="))), show.t5(Some{"fooba"}))
    fx("from_base64_empty", show.t5(dec(Bytes.from_base64(""))), show.t5(Some{""}))
    fx("from_base64_length", show.t5(dec(Bytes.from_base64("Zg="))), show.t5(None{}))
    fx("from_base64_inner_pad", show.t5(dec(Bytes.from_base64("Zg=a"))), show.t5(None{}))
    fx("from_base64_three_pads", show.t5(dec(Bytes.from_base64("Z==="))), show.t5(None{}))
    fx("from_base64_bad_char", show.t5(dec(Bytes.from_base64("Zm9*"))), show.t5(None{}))
    # The last group writes only the bytes before len: 4 bytes fill one word, so a fifth would wrap onto byte 0.
    fx("from_base64_foob", show.t5(dec(Bytes.from_base64("Zm9vYg=="))), show.t5(Some{"foob"}))
    # Pad bits that are not 0 are dropped (RFC 4648 §3.5 lets a decoder accept them), and stay out of the buffer.
    fx("from_base64_pad_bits", Bool.show(same.dec(Bytes.from_base64("Zh=="), "f")), Bool.show(True{}))
    # Decimal U32: both ends of the range, a digit-count step, and each way to fail.
    fx("u32_read_zero", show.t1(Bytes.u32.read(of("0"))), show.t1(Some{0}))
    fx("u32_read_leading_zeros", show.t1(Bytes.u32.read(of("007"))), show.t1(Some{7}))
    fx("u32_read_max", show.t1(Bytes.u32.read(of("4294967295"))), show.t1(Some{4294967295}))
    fx("u32_read_overflow", show.t1(Bytes.u32.read(of("4294967296"))), show.t1(None{}))
    fx("u32_read_overflow_wide", show.t1(Bytes.u32.read(of("10000000000"))), show.t1(None{}))
    fx("u32_read_empty", show.t1(Bytes.u32.read(of(""))), show.t1(None{}))
    fx("u32_read_non_digit", show.t1(Bytes.u32.read(of("12a"))), show.t1(None{}))
    fx("u32_read_sign", show.t1(Bytes.u32.read(of("-1"))), show.t1(None{}))
    fx("u32_read_colon", show.t1(Bytes.u32.read(of("1:"))), show.t1(None{}))
    fx("u32_show_zero", str(Bytes.u32.show(0)), "0")
    fx("u32_show_nine", str(Bytes.u32.show(9)), "9")
    fx("u32_show_ten", str(Bytes.u32.show(10)), "10")
    fx("u32_show_max", str(Bytes.u32.show(4294967295)), "4294967295")

def search.case(+s: String, +needle: String) -> IO(Unit):
  fx("find " ++ needle ++ " in " ++ s, show.t1(val(Bytes.find(of(s), needle))), show.t1(val(Bytes.find.from(of(s), needle, 0))))

def search.lengths(n: Nat, +prefix: String, +needle: String) -> IO(Unit):
  match n:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+p:
      do IO<Unit>:
        search.case(prefix ++ needle, needle)
        search.case(prefix ++ needle ++ "aaaaaaaaaaaaaaaa", needle)
        search.case(prefix, needle)
        search.lengths(p, prefix, SCon{'b', needle})

def search.offsets(n: Nat, +prefix: String) -> IO(Unit):
  match n:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+p:
      do IO<Unit>:
        search.lengths(10n, prefix, "")
        search.offsets(p, SCon{'a', prefix})

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    run.part1()
    run.part2()
    search.offsets(32n, "")
    search.case("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabaaaaaaaaaaaaaaaa", "aab")
    search.case("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "aaab")
    search.case("aaaaaaaaaaaaaaaaxaaaaaaaaaaaaaaaa", bytes([376]))
    IO.print("PASS 1082 fixtures")
