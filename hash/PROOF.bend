import Base
import ./LAWS.bend as Laws
import ./prefix-proof.bend as Prefix

def Laws.dirty_prefix(len, n, buf, s32, s64, k0, k1, lim, le, upper, fit):
  Prefix.hash(len, n, buf, s32, s64, k0, k1, lim, le, upper, fit)

def Laws.str_wrappers(s, seed32, seed64, k0, k1):
  {==}
