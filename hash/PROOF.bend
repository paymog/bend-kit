import Base
import ./LAWS.bend as Laws
import ./prefix-proof.bend as Prefix

def Laws.dirty_prefix(len, n, buf, s32, s64, k0, k1, lim, le, upper, fit):
  Prefix.hash(len, n, buf, s32, s64, k0, k1, lim, le, upper, fit)

def Laws.str_wrappers(s, seed32, seed64, k0, k1):
  {==}

def Laws.fnv1a32_empty():
  {==}

def Laws.fnv1a32_a():
  {==}

def Laws.fnv1a32_foobar():
  {==}

def Laws.fnv1a64_empty():
  {==}

def Laws.fnv1a64_a():
  {==}

def Laws.fnv1a64_foobar():
  {==}

def Laws.xxh32_empty():
  {==}

def Laws.xxh32_a():
  {==}

def Laws.xxh32_abc():
  {==}

def Laws.xxh32_16():
  {==}

def Laws.xxh32_spam():
  {==}

def Laws.xxh32_fox():
  {==}

def Laws.xxh32_seed():
  {==}

def Laws.xxh64_empty():
  {==}

def Laws.xxh64_a():
  {==}

def Laws.xxh64_foobar():
  {==}

def Laws.xxh64_16():
  {==}

def Laws.xxh64_spam():
  {==}

def Laws.xxh64_fox():
  {==}

def Laws.xxh64_seed():
  {==}

def Laws.siphash13_0():
  {==}

def Laws.siphash13_1():
  {==}

def Laws.siphash13_7():
  {==}

def Laws.siphash13_8():
  {==}

def Laws.siphash13_15():
  {==}

def Laws.siphash13_63():
  {==}

def Laws.siphash24_0():
  {==}

def Laws.siphash24_1():
  {==}

def Laws.siphash24_7():
  {==}

def Laws.siphash24_8():
  {==}

def Laws.siphash24_15():
  {==}

def Laws.siphash24_63():
  {==}

def Laws.crc32_empty():
  {==}

def Laws.crc32_hello():
  {==}

def Laws.crc32_fox():
  {==}

def Laws.adler32_empty():
  {==}

def Laws.adler32_hello():
  {==}

def Laws.adler32_fox():
  {==}

def Laws.adler32_ff512():
  {==}

def Laws.crc32_ff512():
  {==}
