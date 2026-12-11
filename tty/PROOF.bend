import Base
import ./LAWS.bend as Laws
import ./padding-target-proof.bend as Target
import ./width-proof.bend as Width
import ./style-proof.bend as Sgr
import ./grapheme-proof.bend as Grapheme

def Laws.pad_width(s, cols):
  ({==}, Target.width(s, cols), e => Target.width_at_break(s, cols, e))

def Laws.width_at_boundary(a, b):
  (e => Width.append(a, b, e), e => Grapheme.concatenate(a, b, e))

def Laws.style_text(code, s):
  (Sgr.recover(code, s), {==})

def Laws.wide():
  {==}

def Laws.combining():
  {==}
