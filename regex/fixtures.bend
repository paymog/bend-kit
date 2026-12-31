# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./regex.bend as R
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def show.span(m: Maybe<&2, R.Span>) -> String:
  match m:
    case None{}:
      "-"
    case Some{R.Span{a, b}}:
      U32.show(a) ++ ":" ++ U32.show(b)

def show.spans(xs: List<&2, Maybe<&2, R.Span>>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{h, t}:
      show.span(h) ++ " " ++ show.spans(t)

def show.caps(m: Maybe<&2, List<&2, Maybe<&2, R.Span>>>) -> String:
  match m:
    case None{}:
      "None"
    case Some{xs}:
      "Some " ++ show.spans(xs)

def show.bit(m: Maybe<&2, Bool>) -> String:
  match m:
    case None{}:
      "None"
    case Some{b}:
      "Some " ++ Bool.show(b)

def show.both(p: Maybe<&2, Bool> & Bool) -> String:
  (m, b) = p
  show.bit(m) ++ " " ++ Bool.show(b)

def found(r: Maybe<&2, R.Regex>, s: String) -> Maybe<&2, List<&2, Maybe<&2, R.Span>>>:
  match r:
    case None{}:
      None{}
    case Some{re}:
      R.find(re, s)

# Compile pat and find its leftmost match in s.
def m(+pat: String, s: String) -> Maybe<&2, List<&2, Maybe<&2, R.Span>>>:
  found(R.compile(pat), s)

def sp(a: U32, b: U32) -> Maybe<&2, R.Span>:
  Some{R.Span{a, b}}

def ok(+pat: String) -> Bool:
  Maybe.is_some(&2, R.Regex, R.compile(pat))

def hit(r: Maybe<&2, R.Regex>, s: String) -> Bool:
  match r:
    case None{}:
      False{}
    case Some{re}:
      R.is_match(re, s)

def yes() -> Maybe<&2, Bool> & Bool:
  (Some{True{}}, True{})

def no() -> Maybe<&2, Bool> & Bool:
  (Some{False{}}, False{})

def found.bytes(p: Bytes.Bytes & Maybe<&2, List<&2, Maybe<&2, R.Span>>>) -> Maybe<&2, List<&2, Maybe<&2, R.Span>>>:
  (b, x) = p
  x

def fb(r: Maybe<&2, R.Regex>, +s: String) -> Maybe<&2, List<&2, Maybe<&2, R.Span>>>:
  match r:
    case None{}:
      None{}
    case Some{re}:
      found.bytes(R.find.bytes(re, Bytes.from_string(s)))

# Compile pat and find its leftmost match in s, a byte string (one Char per octet) read as UTF-8.
def mb(+pat: String, +s: String) -> Maybe<&2, List<&2, Maybe<&2, R.Span>>>:
  fb(R.compile(pat), s)

def hb(p: Bytes.Bytes & Bool) -> Bool:
  (b, x) = p
  x

def hbm(p: Bytes.Bytes & Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  (b, x) = p
  x

# is_match over bytes on both paths, as both does over a String.
def bboth(r: Maybe<&2, R.Regex>, +s: String) -> Maybe<&2, Bool> & Bool:
  match r:
    case None{}:
      (None{}, False{})
    case Some{+re}:
      (hbm(R.is_match.bytes.bits(re, Bytes.from_string(s))), hb(R.is_match.bytes.vm(re, Bytes.from_string(s))))

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # Matches and captures. The expected spans are what Go's regexp (RE2) answers.
    fx("literal", show.caps(m("b", "abc")), show.caps(Some{[sp(1, 2)]}))
    fx("no_match", show.caps(m("x", "abc")), show.caps(None{}))
    fx("empty_pattern", show.caps(m("", "abc")), show.caps(Some{[sp(0, 0)]}))
    fx("leftmost_first", show.caps(m("a|ab", "ab")), show.caps(Some{[sp(0, 1)]}))
    fx("leftmost_start", show.caps(m("b+|a", "xab")), show.caps(Some{[sp(1, 2)]}))
    fx("greedy_star", show.caps(m("a*", "aaa")), show.caps(Some{[sp(0, 3)]}))
    fx("lazy_star", show.caps(m("a*?", "aaa")), show.caps(Some{[sp(0, 0)]}))
    fx("lazy_plus", show.caps(m("a+?b", "aaab")), show.caps(Some{[sp(0, 4)]}))
    fx("quest", show.caps(m("colou?r", "color")), show.caps(Some{[sp(0, 5)]}))
    fx("count_exact", show.caps(m("a{3}", "aaaa")), show.caps(Some{[sp(0, 3)]}))
    fx("count_range", show.caps(m("a{2,3}", "aaaa")), show.caps(Some{[sp(0, 3)]}))
    fx("count_open", show.caps(m("a{2,}", "aaaaa")), show.caps(Some{[sp(0, 5)]}))
    fx("count_lazy", show.caps(m("a{2,3}?", "aaaa")), show.caps(Some{[sp(0, 2)]}))
    fx("brace_literal", show.caps(m("a{,2}", "a{,2}")), show.caps(Some{[sp(0, 5)]}))
    fx("captures", show.caps(m("(a+)(b+)", "xaabbby")), show.caps(Some{[sp(1, 6), sp(1, 3), sp(3, 6)]}))
    fx("capture_unset", show.caps(m("(a)|(b)", "b")), show.caps(Some{[sp(0, 1), None{}, sp(0, 1)]}))
    fx("capture_last_iteration", show.caps(m("(a|b)+", "ab")), show.caps(Some{[sp(0, 2), sp(1, 2)]}))
    fx("capture_nested", show.caps(m("((a)b)", "ab")), show.caps(Some{[sp(0, 2), sp(0, 2), sp(0, 1)]}))
    fx("capture_alternatives", show.caps(m("(a|ab)(c|bcd)(d*)", "abcd")), show.caps(Some{[sp(0, 4), sp(0, 1), sp(1, 4), sp(4, 4)]}))
    fx("noncapturing", show.caps(m("(?:ab)+(c)", "ababc")), show.caps(Some{[sp(0, 5), sp(4, 5)]}))
    # An empty iteration cannot loop: x* runs as (x+)?, as in RE2.
    fx("empty_loop", show.caps(m("(|a)*", "aa")), show.caps(Some{[sp(0, 0), sp(0, 0)]}))
    fx("anchor_start", show.caps(m("^b", "ab")), show.caps(None{}))
    fx("anchor_end", show.caps(m("a$", "aba")), show.caps(Some{[sp(2, 3)]}))
    fx("anchor_text", show.caps(m("\\Aab\\z", "abc")), show.caps(None{}))
    fx("word_boundary", show.caps(m("\\bcat\\b", "concat cat")), show.caps(Some{[sp(7, 10)]}))
    fx("not_word_boundary", show.caps(m("\\Bcat", "cat concat")), show.caps(Some{[sp(7, 10)]}))
    fx("dot_no_newline", show.caps(m("a.c", "a\nc abc")), show.caps(Some{[sp(4, 7)]}))
    fx("escape_meta", show.caps(m("\\.\\*", "a.*b")), show.caps(Some{[sp(1, 3)]}))
    fx("class_range", show.caps(m("[a-c]+", "xxbcay")), show.caps(Some{[sp(2, 5)]}))
    fx("class_negated", show.caps(m("[^a-c]+", "abxyc")), show.caps(Some{[sp(2, 4)]}))
    fx("class_bracket_dash", show.caps(m("[]a-]+", "x]-a")), show.caps(Some{[sp(1, 4)]}))
    fx("perl_digit", show.caps(m("\\d+", "ab123c")), show.caps(Some{[sp(2, 5)]}))
    fx("perl_word", show.caps(m("\\w+", "  foo_1 ")), show.caps(Some{[sp(2, 7)]}))
    fx("perl_in_class", show.caps(m("[^\\d\\s]+", "1 ab2")), show.caps(Some{[sp(2, 4)]}))
    # Positions count code points: "é" is one.
    fx("unicode_letter", show.caps(m("\\p{L}+", "12héllo!")), show.caps(Some{[sp(2, 7)]}))
    fx("unicode_short", show.caps(m("\\pN", "x\u{663}")), show.caps(Some{[sp(1, 2)]}))
    fx("unicode_negated", show.caps(m("\\P{L}+", "ab12cd")), show.caps(Some{[sp(2, 4)]}))
    fx("unicode_in_class", show.caps(m("[\\p{Lu}\\d]+", "abC1Dx")), show.caps(Some{[sp(2, 5)]}))
    # A backtracker takes exponential time here; the Pike VM steps each char once.
    fx("pathological", show.caps(m("(a*)*b", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")), show.caps(None{}))
    fx("pathological_hit", show.caps(m("(a*)*b", "aaab")), show.caps(Some{[sp(0, 4), sp(0, 3)]}))

def run.part1() -> IO(Unit):
  do IO<Unit>:
    fx("is_match_hit", Bool.show(hit(R.compile("b+"), "abbc")), Bool.show(True{}))
    fx("is_match_miss", Bool.show(hit(R.compile("^b+"), "abbc")), Bool.show(False{}))
    # The matcher skips chars that cannot start a match; these check the skip keeps the leftmost-first answer.
    fx("literal_prefix", show.caps(m("abc", "ababcabc")), show.caps(Some{[sp(2, 5)]}))
    fx("literal_prefix_end", show.caps(m("ab", "xxxa")), show.caps(None{}))
    fx("negated_start", show.caps(m("[^x]y", "xxzy")), show.caps(Some{[sp(2, 4)]}))
    # A pattern that matches the empty string may start at any char.
    fx("empty_start", show.caps(m("b*", "aab")), show.caps(Some{[sp(0, 0)]}))
    # Over Bytes, positions are byte offsets into the UTF-8 text, as Go's regexp gives them.
    fx("bytes_utf8_offsets", show.caps(mb("l+", "h\u{c3}\u{a9}llo")), show.caps(Some{[sp(3, 5)]}))
    fx("bytes_dot_multibyte", show.caps(mb("h.l", "h\u{c3}\u{a9}llo")), show.caps(Some{[sp(0, 4)]}))
    fx("bytes_four_byte", show.caps(mb("a.b", "a\u{f0}\u{9f}\u{98}\u{80}b")), show.caps(Some{[sp(0, 6)]}))
    # An invalid byte is one U+FFFD, as in RE2.
    fx("bytes_invalid", show.caps(mb(".a", "\u{ff}a")), show.caps(Some{[sp(0, 2)]}))
    fx("bytes_truncated", show.caps(mb("\\p{L}", "\u{c3}")), show.caps(None{}))
    fx("bytes_overlong", show.caps(mb("..", "\u{c0}\u{af}")), show.caps(Some{[sp(0, 2)]}))
    fx("bytes_skip_multibyte", show.caps(mb("abc", "\u{c3}\u{a9}xabc")), show.caps(Some{[sp(3, 6)]}))
    fx("bytes_empty_text", show.caps(mb("", "")), show.caps(Some{[sp(0, 0)]}))
    # is_match over Bytes: the bit NFA and the Pike VM agree.
    fx("bytes_bits_hit", show.both(bboth(R.compile("b+"), "abbc")), show.both(yes()))
    fx("bytes_bits_miss", show.both(bboth(R.compile("x"), "abc")), show.both(no()))
    fx("bytes_bits_start", show.both(bboth(R.compile("^b"), "ab")), show.both(no()))
    fx("bytes_bits_empty_at_end", show.both(bboth(R.compile("$"), "abc")), show.both(yes()))
    fx("bytes_bits_empty_text", show.both(bboth(R.compile("^$"), "")), show.both(yes()))
    fx("bytes_bits_skip_miss", show.both(bboth(R.compile("xy"), "xxxxx")), show.both(no()))
    fx("bytes_bits_skip_hit", show.both(bboth(R.compile("xy"), "xxxxy")), show.both(yes()))
    fx("bytes_bits_utf8", show.both(bboth(R.compile("\\p{L}"), "12\u{c3}\u{a9}")), show.both(yes()))
    fx("bytes_bits_skip_multibyte", show.both(bboth(R.compile("abc"), "\u{c3}\u{a9}abc")), show.both(yes()))
    fx("bytes_bits_word_boundary", show.both(bboth(R.compile("\\bcat"), "concat cat")), show.both((None{}, True{})))
    # The lazy DFA runs find.bytes on patterns without word boundaries. A text repeats a match
    # so that later chars replay learned transitions; the String Pike VM is the reference.
    fx("dfa_captures_replay", show.caps(mb("(a+)(b+)", "xaabbbyaabb")), show.caps(Some{[sp(1, 6), sp(1, 3), sp(3, 6)]}))
    fx("dfa_capture_run_end", show.caps(mb("(a+)(b+)", "xaaaaaaaaabbbbbbbbb")), show.caps(Some{[sp(1, 19), sp(1, 10), sp(10, 19)]}))
    fx("dfa_capture_run_utf8", show.caps(mb("(a+)\u{e9}", "xaaaaaaaaa\u{c3}\u{a9}")), show.caps(Some{[sp(1, 12), sp(1, 10)]}))
    fx("dfa_capture_alternatives", show.caps(mb("(a|ab)(c|bcd)(d*)", "xxabcdxx")), show.caps(Some{[sp(2, 6), sp(2, 3), sp(3, 6), sp(6, 6)]}))
    fx("dfa_capture_last_iteration", show.caps(mb("(a|b)+", "xxababab")), show.caps(Some{[sp(2, 8), sp(7, 8)]}))
    fx("dfa_capture_unset", show.caps(mb("x(a)|x(b)", "xxxb")), show.caps(Some{[sp(2, 4), None{}, sp(3, 4)]}))
    fx("dfa_email", show.caps(mb("(\\w+)@(\\w+)\\.com", "xx user@host.com xx")), show.caps(Some{[sp(3, 16), sp(3, 7), sp(8, 12)]}))
    fx("dfa_lazy", show.caps(mb("a+?b", "xaaab")), show.caps(Some{[sp(1, 5)]}))
    fx("dfa_leftmost_first", show.caps(mb("a|ab", "xxab")), show.caps(Some{[sp(2, 3)]}))
    fx("dfa_anchored", show.caps(mb("^(a+)$", "aaaa")), show.caps(Some{[sp(0, 4), sp(0, 4)]}))
    fx("dfa_anchored_miss", show.caps(mb("^a+$", "aaab")), show.caps(None{}))
    # Non-ASCII chars take the plain step between cached ones.
    fx("dfa_non_ascii", show.caps(mb("(a+)\u{e9}(b+)", "xaa\u{c3}\u{a9}bbaa\u{c3}\u{a9}b")), show.caps(Some{[sp(1, 7), sp(1, 3), sp(5, 7)]}))
    fx("dfa_same_run", show.caps(mb("(\\w+)@(\\w+)\\.com", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx user@host.com")), show.caps(Some{[sp(33, 46), sp(33, 37), sp(38, 42)]}))
    fx("dfa_same_non_ascii", show.caps(mb("(\\w+)@(\\w+)\\.com", "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\u{c3}\u{a9} user@host.com")), show.caps(Some{[sp(35, 48), sp(35, 39), sp(40, 44)]}))
    fx("dfa_same_last_byte", show.caps(mb("(a+)b", "aaaaaaaaaaaaaaaab")), show.caps(Some{[sp(0, 17), sp(0, 16)]}))
    # is_match.bytes on a program over 32 instructions: the DFA with no captures.
    fx("dfa_any_large_hit", show.both(bboth(R.compile("a{40}"), "baaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab")), show.both((None{}, True{})))
    fx("dfa_any_large_miss", show.both(bboth(R.compile("a{40}"), "baaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab")), show.both((None{}, False{})))
    # Syntax errors.
    fx("bad_unclosed", Bool.show(ok("(a")), Bool.show(False{}))

def run.part2() -> IO(Unit):
  do IO<Unit>:
    fx("bad_repeat_repeat", Bool.show(ok("a**")), Bool.show(False{}))
    fx("bad_posix_class", Bool.show(ok("[[:alpha:]]")), Bool.show(False{}))
    fx("class_literal_posix_prefix", show.caps(m("[[:x]", "x")), show.caps(Some{[sp(0, 1)]}))
    fx("bad_range", Bool.show(ok("[z-a]")), Bool.show(False{}))
    fx("bad_trailing_escape", Bool.show(ok("a\\")), Bool.show(False{}))
    fx("bad_count", Bool.show(ok("a{1001}")), Bool.show(False{}))
    fx("bad_flag_inside", Bool.show(ok("a(?i)b")), Bool.show(False{}))
    fx("bad_flag_group", Bool.show(ok("(?i:a)")), Bool.show(False{}))
    # (?i): Unicode simple case folding, as in RE2. The expected spans are what Go's regexp answers.
    # U+212A (Kelvin sign) folds with k, U+017F (long s) with s; \w and [a-z] take them in, \W leaves them out.
    fx("fold_literal", show.caps(m("(?i)hello", "say HeLLo")), show.caps(Some{[sp(4, 9)]}))
    fx("fold_off_by_default", show.caps(m("hello", "say HeLLo")), show.caps(None{}))
    fx("fold_empty", show.caps(m("(?i)", "abc")), show.caps(Some{[sp(0, 0)]}))
    fx("fold_class_range", show.caps(m("(?i)[a-c]+", "xxABcz")), show.caps(Some{[sp(2, 5)]}))
    fx("fold_class_range_non_ascii", show.caps(m("(?i)[a-z]+", "\u{17f}\u{212a}!")), show.caps(Some{[sp(0, 2)]}))
    fx("fold_negated_class", show.caps(m("(?i)[^a]+", "aAAbB")), show.caps(Some{[sp(3, 5)]}))
    fx("fold_negated_class_non_ascii", show.caps(m("(?i)[^k]", "\u{212a}x")), show.caps(Some{[sp(1, 2)]}))
    fx("fold_word", show.caps(m("(?i)\\w", "\u{212a}")), show.caps(Some{[sp(0, 1)]}))
    fx("word_no_fold", show.caps(m("\\w", "\u{212a}")), show.caps(None{}))
    fx("fold_not_word", show.caps(m("(?i)\\W", "\u{212a}x!")), show.caps(Some{[sp(2, 3)]}))
    fx("fold_not_word_in_class", show.caps(m("(?i)[\\W]", "\u{212a}x!")), show.caps(Some{[sp(2, 3)]}))
    fx("fold_digit", show.caps(m("(?i)\\d+", "a12")), show.caps(Some{[sp(1, 3)]}))
    fx("fold_upper", show.caps(m("(?i)\\p{Lu}+", "abC1")), show.caps(Some{[sp(0, 3)]}))
    fx("fold_not_upper", show.caps(m("(?i)\\P{Lu}", "aB1")), show.caps(Some{[sp(2, 3)]}))
    fx("fold_kelvin", show.caps(m("(?i)k", "\u{212a}")), show.caps(Some{[sp(0, 1)]}))
    fx("fold_long_s", show.caps(m("(?i)S", "\u{17f}")), show.caps(Some{[sp(0, 1)]}))
    fx("fold_sigma", show.caps(m("(?i)\u{3c3}+", "\u{3a3}\u{3c2}")), show.caps(Some{[sp(0, 2)]}))
    fx("fold_accent", show.caps(m("(?i)\u{e9}", "x\u{c9}")), show.caps(Some{[sp(1, 2)]}))
    fx("fold_simple_only", show.caps(m("(?i)ss", "\u{df}")), show.caps(None{}))
    fx("fold_sharp_s", show.caps(m("(?i)\u{df}", "\u{1e9e}")), show.caps(Some{[sp(0, 1)]}))
    fx("fold_captures", show.caps(m("(?i)(a+)(B+)", "xAabBy")), show.caps(Some{[sp(1, 5), sp(1, 3), sp(3, 5)]}))
    fx("fold_word_boundary", show.caps(m("(?i)\\bK\\b", "ak k b")), show.caps(Some{[sp(3, 4)]}))
    fx("fold_bytes_literal", show.caps(mb("(?i)fold_unit", "xx FOLD_UNIT yy")), show.caps(Some{[sp(3, 12)]}))
    fx("fold_bytes_not_word", show.caps(mb("(?i)\\W+", "\u{e2}\u{84}\u{aa}\u{c5}\u{bf}-")), show.caps(Some{[sp(5, 6)]}))
    fx("fold_bits_bytes", show.both(bboth(R.compile("(?i)[k]"), "\u{e2}\u{84}\u{aa}")), show.both(yes()))
    # A pattern led by an assertion still skips: a char outside the sets past the assertions starts
    # no match. The seed after a skip sees the char before it, so \b and \B still hold. Spans from Go's regexp.
    fx("lead_boundary", show.caps(m("\\bfoo\\b", "xfoo, foo")), show.caps(Some{[sp(6, 9)]}))
    fx("lead_boundary_after_wide", show.caps(m("\\bfoo", "\u{e9}foo")), show.caps(Some{[sp(1, 4)]}))
    fx("lead_not_boundary", show.caps(m("\\Bfoo", "foo xfoo")), show.caps(Some{[sp(5, 8)]}))
    fx("lead_digits", show.caps(m("\\b\\d+\\b", "a1 22b 333")), show.caps(Some{[sp(7, 10)]}))
    fx("lead_fold_boundary", show.caps(m("(?i)\\bk", "xk \u{212a}")), show.caps(None{}))
    # The capture-free DFA: its cache filling, the idle point it hands to the Pike VM, wide chars,
    # and is_match by the DFA alone. Spans from Go's regexp.
    # A text under 4096 chars caches 8 states; this pattern needs more, so the Pike VM takes over from the idle point.
    fx("dfa_full", show.caps(m("[ab]*a[ab]{3}x", String.repeat("abba", 40n) ++ "aabbx" ++ String.repeat("ab", 10n))), show.caps(Some{[sp(0, 165)]}))
    fx("dfa_full_none", show.caps(m("[ab]*a[ab]{3}x", String.repeat("ab", 50n))), show.caps(None{}))

def run.part3() -> IO(Unit):
  do IO<Unit>:
    # The Pike VM starts at an idle point and must see the char before it.
    fx("dfa_idle_prev", show.caps(m("\\bab", "xab ab")), show.caps(Some{[sp(4, 6)]}))
    # Steps on wide chars are not cached.
    fx("dfa_wide", show.caps(m("[^a]+b", "a\u{4e2d}\u{6587}b")), show.caps(Some{[sp(1, 4)]}))
    fx("dfa_wide_lit", show.caps(m("\u{e9}+x", "a\u{e9}\u{e9}x")), show.caps(Some{[sp(1, 4)]}))
    # Captures come from the Pike VM after the DFA finds a match.
    fx("dfa_groups", show.caps(m("(a+)(b+)", "xxaab")), show.caps(Some{[sp(2, 5), sp(2, 4), sp(4, 5)]}))
    # A match seen only at the end of the text.
    fx("dfa_end", show.caps(m("a$", "ba")), show.caps(Some{[sp(1, 2)]}))
    fx("dfa_empty_text", show.caps(m("x*", "")), show.caps(Some{[sp(0, 0)]}))
    # A wide char outside lead is skipped by its sets, not by the ASCII table.
    fx("dfa_fold_wide", show.caps(m("(?i)\\w+@\\w+", "\u{4e2d} a@b")), show.caps(Some{[sp(2, 5)]}))
    # is_match through the DFA alone, where the bit NFA does not apply.
    fx("dfa_hit_boundary_bytes", show.both(bboth(R.compile("\\bk\\b"), "xk k")), show.both((None{}, True{})))
    fx("dfa_miss_boundary_bytes", show.both(bboth(R.compile("(?i)\\bK"), "xk")), show.both((None{}, False{})))
    # Additional independent vectors for byte assertions, folding, and malformed UTF-8.
    fx("need_landing_boundary_hit_bytes", show.both(bboth(R.compile("\\b\\w{2}foo"), "xabfoo")), show.both((None{}, False{})))
    fx("need_fold_case_hit_bytes", show.both(bboth(R.compile("(?i)zqxjv"), "ZQXJ zQxJv")), show.both(yes()))
    fx("need_wide_before_bytes", show.caps(mb(".{2}foo", "abcd\u{c3}\u{a9}\u{e4}\u{b8}\u{ad}foo")), show.caps(Some{[sp(4, 12)]}))
    fx("need_wide_letters", show.caps(m("\\p{L}{2}foo", "x\u{4e2d}\u{4e2d}foo")), show.caps(Some{[sp(1, 6)]}))
    fx("need_wide_align_bytes", show.caps(mb("\u{fffd}foo", "\u{f0}\u{9f}\u{98}\u{80}foo")), show.caps(None{}))
    fx("need_wide_invalid_bytes", show.caps(mb("\u{fffd}foo", "\u{ff}foo")), show.caps(Some{[sp(0, 4)]}))
    fx("need_alt_far", show.caps(m("foo|\\w{2}bar", "xxbar foo")), show.caps(Some{[sp(0, 5)]}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    run.part1()
    run.part2()
    run.part3()
    IO.print("PASS 138 fixtures")
