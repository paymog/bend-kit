import Base
import ./LAWS.bend as Laws
import ./pad-proof.bend as Pad
import ./format-proof.bend as Format

def Laws.padding(s, w, c):
  (Pad.left(s, w, c), Pad.right(s, w, c), Pad.center(s, w, c), ({==}, {==}, {==}))

def Laws.format_interleaves(tpl, args):
  Format.splice(tpl, args)

def Laws.format_unbraced(tpl, args, h):
  Format.plain(tpl, args, h)
