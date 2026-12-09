# A slice that starts at the end of the buffer has length 0.
import Base
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ./frame-len-proof.bend as Len

def cmp_self(+n: U32) -> {U32.cmp(n, n) == EQ{} : Cmp}:
  match n:
    case U32{+w}:
      Len.cmp_refl(32n, w)

def min_self(+n: U32) -> {U32.min(n, n) == n : U32}:
  %Equal.sym(U32, U32.min(n, n), Bool.pick(U32, U32.is_lt(n, n), n, n), Lane.min_pick(n, n)) :
    {_ == n : U32}
  %Equal.sym(Cmp, U32.cmp(n, n), EQ{}, cmp_self(n)) :
    {Bool.pick(U32, Cmp.is_lt(_), n, n) == n : U32}
  {==}

def count(+n: U32) -> {Slice.slice_count(n, 0, n) == 0 : U32}:
  %Equal.sym(U32, U32.min(n, n), n, min_self(n)) :
    {U32.min(0, U32.sub(n, _)) == 0 : U32}
  %Equal.sym(U32, U32.sub(n, n), 0, Model.sub_self(n)) :
    {U32.min(0, _) == 0 : U32}
  min_self(0)
