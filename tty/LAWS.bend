import Base
import ./tty.bend as Tty
import ./grapheme-proof.bend as Grapheme
import ./padding-proof.bend as Padding
import ./padding-target-proof.bend as Target
import ./style-proof.bend as Sgr

# If the first padding space joins the final cluster, only that space is
# absorbed. Otherwise the padded width is the usual maximum.
law pad_width:
  for +s: String
  for +cols: U32
  {Tty.pad_right(s, cols) == String.append(s, Padding.blanks(Target.fill_count(Tty.width(s), cols))) : String} &
  {Tty.width(Tty.pad_right(s, cols)) == Target.target(s, cols) : U32} &
  ({Padding.space_break(s) == True{} : Bool} ->
    {Tty.width(Tty.pad_right(s, cols)) == U32.max(Tty.width(s), cols) : U32})

law width_at_boundary:
  for +a: String
  for +b: String
  (Grapheme.Split(a, b) -> {Tty.width(String.append(a, b)) == U32.add(Tty.width(a), Tty.width(b)) : U32}) &
  (Grapheme.Boundary(a, b) -> Grapheme.Split(a, b))

law style_text:
  for +code: U32
  for +s: String
  {Sgr.unwrap(code, Tty.style(True{}, code, s)) == s : String} &
  {Tty.style(False{}, code, s) == s : String}

law wide:
  {Tty.width("A界") == 3 : U32}

law combining:
  {Tty.width("e\u{301}") == 1 : U32}
