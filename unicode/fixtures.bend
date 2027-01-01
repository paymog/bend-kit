# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./unicode.bend as U

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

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
    # CaseFolding.txt: C folds one code point, F folds to several.
    fx("fold_ascii", U.fold("HeLLo"), "hello")
    fx("fold_sharp_s", U.fold("Straße"), "strasse")
    fx("fold_dotted_i", U.fold("\u{130}"), "i\u{307}")
    fx("fold_sigma", U.fold("ΣΑΣ ς"), "σασ σ")
    # NormalizationTest.txt line 44.
    fx("nfc_part0", U.nfc("\u{1E0A}"), "\u{1E0A}")
    fx("nfd_part0", U.nfd("\u{1E0A}"), "\u{44}\u{307}")
    # NormalizationTest.txt line 66.
    fx("nfc_part0_order", U.nfc("\u{592}\u{5B7}\u{5BC}\u{5A5}\u{5B0}\u{5C0}\u{5C4}\u{5AD}"), "\u{5B0}\u{5B7}\u{5BC}\u{5A5}\u{592}\u{5C0}\u{5AD}\u{5C4}")
    fx("nfd_part0_order", U.nfd("\u{592}\u{5B7}\u{5BC}\u{5A5}\u{5B0}\u{5C0}\u{5C4}\u{5AD}"), "\u{5B0}\u{5B7}\u{5BC}\u{5A5}\u{592}\u{5C0}\u{5AD}\u{5C4}")
    # NormalizationTest.txt line 508.
    fx("nfc_exclusion", U.nfc("\u{958}"), "\u{915}\u{93C}")
    fx("nfd_exclusion", U.nfd("\u{958}"), "\u{915}\u{93C}")
    # NormalizationTest.txt line 8636.
    fx("nfc_hangul", U.nfc("\u{C431}"), "\u{C431}")
    fx("nfd_hangul", U.nfd("\u{C431}"), "\u{110A}\u{116C}\u{11AC}")
    # NormalizationTest.txt line 17182.
    fx("nfc_part2_order", U.nfc("\u{61}\u{315}\u{300}\u{5AE}\u{300}\u{62}"), "\u{E0}\u{5AE}\u{300}\u{315}\u{62}")
    fx("nfd_part2_order", U.nfd("\u{61}\u{315}\u{300}\u{5AE}\u{300}\u{62}"), "\u{61}\u{5AE}\u{300}\u{300}\u{315}\u{62}")
    # NormalizationTest.txt line 19121.
    fx("nfc_part3", U.nfc("\u{9C7}\u{334}\u{9BE}"), "\u{9C7}\u{334}\u{9BE}")
    fx("nfd_part3", U.nfd("\u{9C7}\u{334}\u{9BE}"), "\u{9C7}\u{334}\u{9BE}")
    # NormalizationTest.txt line 19318.
    fx("nfc_part4", U.nfc("\u{DC}\u{304}"), "\u{1D5}")
    fx("nfd_part4", U.nfd("\u{DC}\u{304}"), "\u{55}\u{308}\u{304}")
    # NormalizationTest.txt line 20075.
    fx("nfc_part5", U.nfc("\u{1611E}\u{16121}\u{1611F}"), "\u{16121}\u{16123}")
    fx("nfd_part5", U.nfd("\u{1611E}\u{16121}\u{1611F}"), "\u{1611E}\u{1611E}\u{1611E}\u{1611F}")
    # GraphemeBreakTest.txt line 29.
    fx("graphemes_crlf", show.t1(U.graphemes("\u{D}\u{A}")), show.t1(["\u{D}\u{A}"]))
    # GraphemeBreakTest.txt line 435.
    fx("graphemes_hangul", show.t1(U.graphemes("\u{1100}\u{AC01}")), show.t1(["\u{1100}\u{AC01}"]))
    # GraphemeBreakTest.txt line 756.
    fx("graphemes_flags", show.t1(U.graphemes("\u{1F1E6}\u{1F1E7}\u{1F1E8}\u{62}")), show.t1(["\u{1F1E6}\u{1F1E7}", "\u{1F1E8}", "\u{62}"]))
    # GraphemeBreakTest.txt line 768.
    fx("graphemes_emoji_zwj", show.t1(U.graphemes("\u{1F476}\u{1F3FF}\u{308}\u{200D}\u{1F476}\u{1F3FF}")), show.t1(["\u{1F476}\u{1F3FF}\u{308}\u{200D}\u{1F476}\u{1F3FF}"]))
    # GraphemeBreakTest.txt line 774.
    fx("graphemes_conjunct", show.t1(U.graphemes("\u{915}\u{94D}\u{924}")), show.t1(["\u{915}\u{94D}\u{924}"]))
    # GraphemeBreakTest.txt line 785.
    fx("graphemes_conjunct_break", show.t1(U.graphemes("\u{1019}\u{1039}\u{1018}\u{102C}\u{1037}")), show.t1(["\u{1019}\u{1039}\u{1018}", "\u{102C}\u{1037}"]))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 26 fixtures")
