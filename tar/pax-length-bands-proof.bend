import Base
import ./tar.bend as Tar
import ./pax-length-proof.bend as P
import ./pax-width-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N
import ./pax-decimal-proof.bend as Dec

def fixed10(+b: U32, lo: {U32.is_le(1000000000, b) == True{} : Bool}, cap: {U32.is_le(b, 4294967047) == True{} : Bool}) -> P.Fixed(b):
  P.stable(9n, 0n, b, 1000000000, 4294967047, 4294967295, 4294967295,
    {==}, Dec.nine.small(4294967295), {==}, lo, cap, {==}, {==}, {==}, {==})

def fixed9(+b: U32, lo: {U32.is_le(100000000, b) == True{} : Bool}, cap: {U32.is_le(b, 4294967047) == True{} : Bool}) -> P.Fixed(b):
  P.band(8n, 1n, 0n, b, 100000000, 999999990, 999999999, 1000000000, 4294967295, lo,
    P.PaxBand{{==}, {==}, {==}, {==}, Dec.nine.small(4294967295), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}},
    next => fixed10(b, next, cap))

def fixed8(+b: U32, lo: {U32.is_le(10000000, b) == True{} : Bool}, cap: {U32.is_le(b, 4294967047) == True{} : Bool}) -> P.Fixed(b):
  P.band(7n, 2n, 1n, b, 10000000, 99999991, 99999999, 100000000, 999999999, lo,
    P.PaxBand{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}},
    next => fixed9(b, next, cap))

def fixed7(+b: U32, lo: {U32.is_le(1000000, b) == True{} : Bool}, cap: {U32.is_le(b, 4294967047) == True{} : Bool}) -> P.Fixed(b):
  P.band(6n, 3n, 2n, b, 1000000, 9999992, 9999999, 10000000, 99999999, lo,
    P.PaxBand{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}},
    next => fixed8(b, next, cap))

def fixed6(+b: U32, lo: {U32.is_le(100000, b) == True{} : Bool}, cap: {U32.is_le(b, 4294967047) == True{} : Bool}) -> P.Fixed(b):
  P.band(5n, 4n, 3n, b, 100000, 999993, 999999, 1000000, 9999999, lo,
    P.PaxBand{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}},
    next => fixed7(b, next, cap))

def fixed5(+b: U32, lo: {U32.is_le(10000, b) == True{} : Bool}, cap: {U32.is_le(b, 4294967047) == True{} : Bool}) -> P.Fixed(b):
  P.band(4n, 5n, 4n, b, 10000, 99994, 99999, 100000, 999999, lo,
    P.PaxBand{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}},
    next => fixed6(b, next, cap))

def fixed4(+b: U32, lo: {U32.is_le(1000, b) == True{} : Bool}, cap: {U32.is_le(b, 4294967047) == True{} : Bool}) -> P.Fixed(b):
  P.band(3n, 6n, 5n, b, 1000, 9995, 9999, 10000, 99999, lo,
    P.PaxBand{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}},
    next => fixed5(b, next, cap))

def fixed3(+b: U32, lo: {U32.is_le(100, b) == True{} : Bool}, cap: {U32.is_le(b, 4294967047) == True{} : Bool}) -> P.Fixed(b):
  P.band(2n, 7n, 6n, b, 100, 996, 999, 1000, 9999, lo,
    P.PaxBand{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}},
    next => fixed4(b, next, cap))

def record_length(+nl: U32, long: {U32.is_lt(100, nl) == True{} : Bool}, +cap: {U32.is_le(nl, 4294967040) == True{} : Bool}) ->
    {Tar.rec.len(nl) == U32.add(U32.add(nl, 7), Tar.digits(Tar.rec.len(nl))) : U32}:
  +b = U32.add(nl, 7)
  fixed3(b,
    W.le_trans(100, nl, b,
      Dec.le.word(100, nl, N.le_of_lt(100n, U32.to_nat(nl), W.lt_nat(100, nl, long))),
      P.before_shift(nl, 7, 4294967295, {==}, W.le_trans(nl, 4294967040, U32.sub(4294967295, 7), cap, {==}))),
    P.shifted_le(nl, 4294967040, 7, 4294967295, cap, {==}, {==}))
