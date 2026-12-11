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

def Laws.build_order():
  {==}

def Laws.short_tenth():
  {==}

def Laws.short_one():
  {==}

def Laws.short_min_subnormal():
  {==}

def Laws.short_max_subnormal():
  {==}

def Laws.short_min_normal():
  {==}

def Laws.short_max():
  {==}

def Laws.short_one_ulp():
  {==}

def Laws.short_pow2_24():
  {==}

def Laws.short_third():
  {==}

def Laws.short_tie_even():
  {==}

def Laws.short_neg():
  {==}

def Laws.short_plain_top():
  {==}

def Laws.short_sci_top():
  {==}

def Laws.short_plain_bottom():
  {==}

def Laws.short_sci_bottom():
  {==}

def Laws.short_neg_zero():
  {==}

def Laws.short_neg_inf():
  {==}
