import Base
import ./regex.bend as R
import ./utf8-cursor-proof.bend as Read
import ./utf8-proof.bend as U
import ./byte-boundary-tag-proof.bend as Tag
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as A
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def ByteTag(+t: T.Tree<U32>, +len: U32, +i: U32, +tag: Bool) -> Data:
  {R.cont(Read.read(t, len, i)) == tag : Bool}

def first(+t: T.Tree<U32>, +len: U32, +i: U32, +b: U32, +size: Nat,
    total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), size) : Nat}, some: N.lt(0n, size),
    got: {Packed.peek(t, i) == b : U32}, lead: {R.cont(b) == False{} : Bool}) -> ByteTag(t, len, i, False{}):
  %Equal.sym(U32, Read.read(t, len, i), Packed.peek(t, i), Read.read.in(t, len, i, Read.head.in(len, i, size, total, some))) :
    {R.cont(_) == False{} : Bool}
  %Equal.sym(U32, Packed.peek(t, i), b, got) : {R.cont(_) == False{} : Bool}
  lead

def digit(+t: T.Tree<U32>, +len: U32, +i: U32, +off: U32, +size: Nat, +c: U32, +shift: Nat,
    total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), size) : Nat}, within: N.lt(U32.to_nat(off), size),
    got: {Packed.peek(t, Packed.advance(U32.to_nat(off), i)) == S.digit(c, shift) : U32}) ->
    ByteTag(t, len, (i + off : U32), True{}):
  +b = S.digit(c, shift)
  %Equal.sym(U32, Read.read(t, len, (i + off : U32)), b, Read.byte.at(t, len, i, off, size, b, total, within, got)) :
    {R.cont(_) == True{} : Bool}
  Tag.digit(c, shift)

def When(need: Bool, +t: T.Tree<U32>, +len: U32, +i: U32) -> Data:
  match need:
    case False{}:
      Unit
    case True{}:
      ByteTag(t, len, i, True{})

# A lead byte followed by precisely the continuation bytes inside this scalar.
def Tags(+w: U32, +t: T.Tree<U32>, +len: U32, +i: U32) -> Type:
  ByteTag(t, len, i, False{}) &
  When(U32.is_lt(1, w), t, len, (i + 1 : U32)) &
  When(U32.is_lt(2, w), t, len, (i + 2 : U32)) &
  When(U32.is_lt(3, w), t, len, (i + 3 : U32))

def one(+t: T.Tree<U32>, +len: U32, +i: U32, +c: U32, +rest: String,
    small: {U32.is_lt(c, 128) == True{} : Bool},
    total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(S.one(c, rest))) : Nat},
    got: Packed.Reads(S.one(c, rest), t, i)) -> Tags(1, t, len, i):
  (e0, _) = got
  (first(t, len, i, c, String.length(S.one(c, rest)), total, {==}, e0, Tag.ascii(c, small)),
    (Unit{}, (Unit{}, Unit{})))

def two(+t: T.Tree<U32>, +len: U32, +i: U32, +c: U32, +rest: String,
    small: {U32.is_lt(c, 2048) == True{} : Bool},
    +total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(S.two(c, rest))) : Nat},
    got: Packed.Reads(S.two(c, rest), t, i)) -> Tags(2, t, len, i):
  (e0, (+e1, _)) = got
  +n = String.length(S.two(c, rest))
  (first(t, len, i, U.two.lead(c), n, total, {==}, e0, Tag.two(c, A.lt.prev(c, 2048, 2047, {==}, {==}, small))),
    (digit(t, len, i, 1, n, c, 0n, total, {==}, e1), (Unit{}, Unit{})))

def three(+t: T.Tree<U32>, +len: U32, +i: U32, +c: U32, +rest: String,
    small: {U32.is_lt(c, 65536) == True{} : Bool},
    +total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(S.three(c, rest))) : Nat},
    got: Packed.Reads(S.three(c, rest), t, i)) -> Tags(3, t, len, i):
  (e0, (+e1, (+e2, _))) = got
  +n = String.length(S.three(c, rest))
  (first(t, len, i, U.three.lead(c), n, total, {==}, e0, Tag.three(c, A.lt.prev(c, 65536, 65535, {==}, {==}, small))),
    (digit(t, len, i, 1, n, c, 6n, total, {==}, e1),
      (digit(t, len, i, 2, n, c, 0n, total, {==}, e2), Unit{})))

def four(+t: T.Tree<U32>, +len: U32, +i: U32, +c: U32, +rest: String,
    fits: {U32.is_le(c, 1114111) == True{} : Bool},
    +total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(S.four(c, rest))) : Nat},
    got: Packed.Reads(S.four(c, rest), t, i)) -> Tags(4, t, len, i):
  (e0, (+e1, (+e2, (+e3, _)))) = got
  +n = String.length(S.four(c, rest))
  (first(t, len, i, U.four.lead(c), n, total, {==}, e0, Tag.four(c, fits)),
    (digit(t, len, i, 1, n, c, 12n, total, {==}, e1),
      (digit(t, len, i, 2, n, c, 6n, total, {==}, e2), digit(t, len, i, 3, n, c, 0n, total, {==}, e3))))

def choose.three(+small: Bool, +t: T.Tree<U32>, +len: U32, +i: U32, +c: U32, +rest: String,
    eq: {U32.is_lt(c, 65536) == small : Bool}, valid: S.scalar(c),
    total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(S.point.three(small, c, rest))) : Nat},
    got: Packed.Reads(S.point.three(small, c, rest), t, i)) ->
    Tags(Bool.pick(U32, small, 3, 4), t, len, i):
  match small:
    case True{}:
      three(t, len, i, c, rest, eq, total, got)
    case False{}:
      (hi, _) = valid
      four(t, len, i, c, rest, hi, total, got)

def choose.two(+small: Bool, +t: T.Tree<U32>, +len: U32, +i: U32, +c: U32, +rest: String,
    eq: {U32.is_lt(c, 2048) == small : Bool}, valid: S.scalar(c),
    total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(S.point.two(small, c, rest))) : Nat},
    got: Packed.Reads(S.point.two(small, c, rest), t, i)) ->
    Tags(Bool.pick(U32, small, 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4)), t, len, i):
  match small:
    case True{}:
      two(t, len, i, c, rest, eq, total, got)
    case False{}:
      choose.three(U32.is_lt(c, 65536), t, len, i, c, rest, {==}, valid, total, got)

def choose.one(+ascii: Bool, +t: T.Tree<U32>, +len: U32, +i: U32, +c: U32, +rest: String,
    eq: {U32.is_lt(c, 128) == ascii : Bool}, valid: S.scalar(c),
    total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(S.point(ascii, c, rest))) : Nat},
    got: Packed.Reads(S.point(ascii, c, rest), t, i)) ->
    Tags(Bool.pick(U32, ascii, 1, Bool.pick(U32, U32.is_lt(c, 2048), 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4))), t, len, i):
  match ascii:
    case True{}:
      one(t, len, i, c, rest, eq, total, got)
    case False{}:
      choose.two(U32.is_lt(c, 2048), t, len, i, c, rest, {==}, valid, total, got)

def scalar(+t: T.Tree<U32>, +len: U32, +i: U32, +c: U32, +rest: String, valid: S.scalar(c),
    total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(S.point(U32.is_lt(c, 128), c, rest))) : Nat},
    got: Packed.Reads(S.point(U32.is_lt(c, 128), c, rest), t, i)) ->
    Tags(R.u8w(c), t, len, i):
  choose.one(U32.is_lt(c, 128), t, len, i, c, rest, {==}, valid, total, got)
