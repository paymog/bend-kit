# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./text.bend as T
import bend-kit-tty@0.1.0.2/text.bend as Tty

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

# Every edit that is not Same.
def changes(-A: Data, es: List<&2, T.Edit<A>>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{T.Same{_, _}, t}:
      changes(A, t)
    case Con{_, t}:
      1n+changes(A, t)

def fits.go(ls: List<&2, String>, +width: U32) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{l, t}:
      U32.is_le(Tty.width(l), width) && fits.go(t, width)

def fits(ls: List<&2, String>, +width: U32) -> Bool:
  fits.go(ls, width)

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t1.go(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.str(h) ++ " " ++ show.t1.go(t)

def show.t1(xs: List<&2, String>) -> String:
  "[" ++ show.t1.go(xs)

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # The example from Myers' paper: the shortest script has 5 edits.
    fx("myers_paper", Nat.show(changes(Char, T.diff_chars("ABCABBA", "CBABAC"))), Nat.show(5n))
    fx("diff_same", Nat.show(changes(String, T.diff_lines("a\nb\nc\n", "a\nb\nc\n"))), Nat.show(0n))
    # A line that gains or loses its final newline changes.
    fx("diff_final_newline", Nat.show(changes(String, T.diff_lines("a\nb", "a\nb\n"))), Nat.show(2n))
    fx("lines_final_newline", show.t1(T.lines("a\nb\n")), show.t1(["a\n", "b\n"]))
    fx("lines_no_final_newline", show.t1(T.lines("a\n\nb")), show.t1(["a\n", "\n", "b"]))
    # ---- Levenshtein
    fx("distance_kitten", U32.show(T.distance("kitten", "sitting")), U32.show(3))
    fx("distance_flaw", U32.show(T.distance("flaw", "lawn")), U32.show(2))
    fx("distance_gumbo", U32.show(T.distance("gumbo", "gambol")), U32.show(2))
    fx("distance_from_empty", U32.show(T.distance("", "abc")), U32.show(3))
    fx("distance_to_empty", U32.show(T.distance("abc", "")), U32.show(3))
    fx("distance_code_points", U32.show(T.distance("café", "cafe")), U32.show(1))
    # ---- wrap
    # A space followed by VS16 is one 2-column cluster; summing word widths would call this line 3 wide.
    fx("wrap_fits_vs16", Bool.show(fits(T.wrap("a \u{FE0F}b", 3), 3)), Bool.show(True{}))
    fx("wrap_words", show.t1(T.wrap("The quick  brown fox jumps over the lazy dog", 10)), show.t1(["The quick", "brown fox", "jumps over", "the lazy", "dog"]))
    fx("wrap_long_word", show.t1(T.wrap("a supercalifragilistic b", 10)), show.t1(["a", "supercalif", "ragilistic", "b"]))
    fx("wrap_wide", show.t1(T.wrap("日本語の文章", 5)), show.t1(["日本", "語の", "文章"]))
    fx("wrap_empty", show.t1(T.wrap(" \n\t ", 10)), show.t1([]))
    fx("wrap_fits_words", Bool.show(fits(T.wrap("The quick  brown fox jumps over the lazy dog", 10), 10)), Bool.show(True{}))
    fx("wrap_fits_long_word", Bool.show(fits(T.wrap("a supercalifragilistic b", 4), 4)), Bool.show(True{}))
    fx("wrap_fits_wide", Bool.show(fits(T.wrap("日本語 の 文章です", 3), 3)), Bool.show(True{}))
    fx("wrap_fits_combining", Bool.show(fits(T.wrap("e\u{301}e\u{301}e\u{301}e\u{301} x", 2), 2)), Bool.show(True{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 20 fixtures")
