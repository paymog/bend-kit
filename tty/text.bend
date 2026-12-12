# Pure terminal text: ANSI SGR styling and Unicode 17 display width.
import Base
import bend-kit-unicode@0.1.0.0/unicode.bend as Unicode
import bend-kit-unicode@0.1.0.0/tables.bend as Tables
import ./width.bend as W

# Wrap text in one numeric SGR code and a reset when enabled; otherwise return it unchanged.
def style(enabled: Bool, code: U32, text: String) -> String:
  match enabled:
    case True{}:
      String.concat(["\u{1B}[", U32.show(code), "m", text, "\u{1B}[0m"])
    case False{}:
      text

def vs16(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{+c}, t}:
      U32.is_eq(c, 65039) || vs16(t)

# A grapheme cluster takes its first code point's columns (W.w); VS16 makes a narrow base an emoji, 2 wide.
def cluster(g: String) -> U32:
  match g:
    case SNil{}:
      0
    case SCon{Chr{+c}, t}:
      +w = W.w(c)
      Bool.pick(U32, U32.is_eq(w, 1) && vs16(t), 2, w)

def width.go(gs: List<&2, String>, +acc: U32) -> U32:
  match gs:
    case Nil{}:
      acc
    case Con{g, t}:
      width.go(t, (acc + cluster(g) : U32))

# Display columns: East Asian Wide and Fullwidth clusters are 2, marks and controls 0, Ambiguous 1.
# Escape sequences are not stripped: style()'s output is wider than what the terminal shows.
def width(text: String) -> U32:
  width.go(Unicode.graphemes(text), 0)

def pad.seed(+c: U32) -> Unicode.Gr:
  +q = Tables.gb(c)
  Unicode.Gr{q, Unicode.next.ri(0, q, False{}), Unicode.next.ep(q, 0), Unicode.next.incb(q, 0), SCon{Chr{c}, SNil{}}, Nil{}}

def pad.scan(s: String, z: Unicode.Gr) -> Unicode.Gr:
  match s:
    case SNil{}: z
    case SCon{Chr{+c}, t}: pad.scan(t, Unicode.gr.step(z, c))

def pad.break(z: Unicode.Gr) -> Bool:
  match z:
    case Unicode.Gr{p, ri, ep, i, cur, out}: Unicode.brk(p, 0, ri, ep, i)

def pad.adjust(split: Bool, n: Nat) -> Nat:
  match split:
    case True{}: n
    case False{}: 1n+n

def pad.count(need: Bool, +w: U32, +cols: U32, z: Unicode.Gr) -> Nat:
  match need:
    case False{}: 0n
    case True{}:
      +n = U32.to_nat(U32.sub(cols, w))
      # A space absorbed by the final cluster contributes no columns.
      pad.adjust(pad.break(z), n)

def pad.width(z: Unicode.Gr) -> U32:
  match z:
    case Unicode.Gr{p, ri, ep, i, cur, out}:
      width.go(List.reverse(&2, String, Con{String.reverse(cur), out}), 0)

def pad.finish(text: String, +cols: U32, +z: Unicode.Gr) -> String:
  +w = pad.width(z)
  String.append(text, String.repeat(" ", pad.count(U32.is_lt(w, cols), w, cols, z)))

# Append spaces until text occupies at least cols display columns.
def pad_right(+text: String, +cols: U32) -> String:
  match text:
    case SNil{}: String.repeat(" ", U32.to_nat(cols))
    case SCon{Chr{+c}, +t}: pad.finish(SCon{Chr{c}, t}, cols, pad.scan(t, pad.seed(c)))
