import Base
import ./http2.bend as H
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/b64rt-proof.bend as PackedRead
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def buf(+n: U32, +t: Tree.Tree<U32>) -> Bytes.Bytes:
  Bytes.Bytes{n, Tree.reify(U32, t)}

def get(+n: U32, +t: Tree.Tree<U32>, +i: U32, e: {U32.is_lt(i, n) == True{} : Bool}) ->
    {Bytes.get(buf(n, t), i) == (buf(n, t), Some{Packed.peek(t, i)}) : Bytes.Bytes & Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_lt(i, n), True{}, e) :
    {Bytes.get.if(_, n, Tree.reify(U32, t), i) == (buf(n, t), Some{Packed.peek(t, i)}) : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), Hub.peek(t, i)) :
    {Bytes.get.some(n, _) == (buf(n, t), Some{Packed.peek(t, i)}) : Bytes.Bytes & Maybe<&2, U32>}
  {==}

def read(+t: Tree.Tree<U32>, +i: U32, +width: U32) -> U32:
  PackedRead.ugo(U32.to_nat(width), t, i, True{}, 0, Packed.peek(t, i))

def uint(+n: U32, +t: Tree.Tree<U32>, +i: U32, +width: U32, e: {Bytes.fits(n, i, width) == True{} : Bool}) ->
    {Bytes.uint(buf(n, t), i, width, True{}) == (buf(n, t), Some{read(t, i, width)}) : Bytes.Bytes & Maybe<&2, U32>}:
  -a = Tree.reify(U32, t)
  %Equal.sym(Bool, Bytes.fits(n, i, width), True{}, e) :
    {Bytes.uint.if(_, n, a, i, width, True{}) == (buf(n, t), Some{read(t, i, width)}) : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, Bytes.peek(a, i), (a, Packed.peek(t, i)), Hub.peek(t, i)) :
    {Bytes.get.some(n, Bytes.uint.go(U32.to_nat(width), _, i, True{}, 0)) == (buf(n, t), Some{read(t, i, width)}) : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, Bytes.uint.go(U32.to_nat(width), (a, Packed.peek(t, i)), i, True{}, 0),
    (a, read(t, i, width)), Hub.ugo(U32.to_nat(width), t, i, True{}, 0, Packed.peek(t, i))) :
    {Bytes.get.some(n, _) == (buf(n, t), Some{read(t, i, width)}) : Bytes.Bytes & Maybe<&2, U32>}
  {==}

def fits(+n: U32, +i: U32, +width: U32, h: MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(width)), U32.to_nat(n))) ->
    {Bytes.fits(n, i, width) == True{} : Bool}:
  %Equal.sym(Bool, Bytes.fits(n, i, width), Nat.is_le(Nat.add(U32.to_nat(i), U32.to_nat(width)), U32.to_nat(n)), Lemmas.u32_fits_nat(n, i, width)) :
    {_ == True{} : Bool}
  h

def byte_fits(+n: U32, +i: U32, h: MNat.lt(U32.to_nat(i), U32.to_nat(n))) -> {U32.is_lt(i, n) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(i, n), Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), Lemmas.u32_is_lt_nat(i, n)) : {_ == True{} : Bool}
  h

def header_dispatch(+max: U32, +len: U32, +kind: U32, +flags: U32, +stream: U32, b: Bytes.Bytes) -> H.Decode:
  H.parse.size(U32.is_gt(len, max), max, len, kind, flags, U32.and(stream, 2147483647), b)

def header_reads(+max: U32, +n: U32, +t: Tree.Tree<U32>, +h: MNat.le(9n, U32.to_nat(n))) ->
    {H.parse.header(max, buf(n, t)) == header_dispatch(max, read(t, 0, 3), Packed.peek(t, 3), Packed.peek(t, 4), read(t, 5, 4), buf(n, t)) : H.Decode}:
  -b = buf(n, t)
  +len = read(t, 0, 3)
  +kind = Packed.peek(t, 3)
  +flags = Packed.peek(t, 4)
  +stream = read(t, 5, 4)
  -out = header_dispatch(max, len, kind, flags, stream, b)
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.uint(b, 0, 3, True{}), (b, Some{len}),
    uint(n, t, 0, 3, fits(n, 0, 3, MNat.le_trans(3n, 9n, U32.to_nat(n), {==}, h)))) :
    {H.with_number(H.Decode, _, b => +l => H.with_number(H.Decode, Bytes.get(b, 3), b => k => H.with_number(H.Decode, Bytes.get(b, 4), b => f =>
      H.with_number(H.Decode, Bytes.get.u32be(b, 5), b => s => header_dispatch(max, l, k, f, s, b))))) == out : H.Decode}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get(b, 3), (b, Some{kind}),
    get(n, t, 3, byte_fits(n, 3, MNat.lt_of_lt_of_le(3n, 9n, U32.to_nat(n), {==}, h)))) :
    {H.with_number(H.Decode, _, b => k => H.with_number(H.Decode, Bytes.get(b, 4), b => f =>
      H.with_number(H.Decode, Bytes.get.u32be(b, 5), b => s => header_dispatch(max, len, k, f, s, b)))) == out : H.Decode}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get(b, 4), (b, Some{flags}),
    get(n, t, 4, byte_fits(n, 4, MNat.lt_of_lt_of_le(4n, 9n, U32.to_nat(n), {==}, h)))) :
    {H.with_number(H.Decode, _, b => f => H.with_number(H.Decode, Bytes.get.u32be(b, 5), b => s => header_dispatch(max, len, kind, f, s, b))) == out : H.Decode}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get.u32be(b, 5), (b, Some{stream}), uint(n, t, 5, 4, fits(n, 5, 4, h))) :
    {H.with_number(H.Decode, _, b => s => header_dispatch(max, len, kind, flags, s, b)) == out : H.Decode}
  {==}

def short(+max: U32, +n: U32, -a: Array<U32>, h: MNat.lt(U32.to_nat(n), 9n)) ->
    {H.parse(max, Bytes.Bytes{n, a}) == H.Need{Bytes.Bytes{n, a}} : H.Decode}:
  %Equal.sym(Bool, U32.is_lt(n, 9), True{}, byte_fits(9, n, h)) :
    {H.parse.start(_, max, Bytes.Bytes{n, a}) == H.Need{Bytes.Bytes{n, a}} : H.Decode}
  {==}

def full_header(+max: U32, +n: U32, +t: Tree.Tree<U32>, +h: MNat.le(9n, U32.to_nat(n))) ->
    {H.parse(max, buf(n, t)) == header_dispatch(max, read(t, 0, 3), Packed.peek(t, 3), Packed.peek(t, 4), read(t, 5, 4), buf(n, t)) : H.Decode}:
  +e : {U32.is_lt(n, 9) == False{} : Bool} = (
    %Equal.sym(Bool, U32.is_lt(n, 9), Nat.is_lt(U32.to_nat(n), 9n), Lemmas.u32_is_lt_nat(n, 9)) : {_ == False{} : Bool}
    MNat.not_lt_of_le(9n, U32.to_nat(n), h))
  %Equal.sym(Bool, U32.is_lt(n, 9), False{}, e) :
    {H.parse.start(_, max, buf(n, t)) == header_dispatch(max, read(t, 0, 3), Packed.peek(t, 3), Packed.peek(t, 4), read(t, 5, 4), buf(n, t)) : H.Decode}
  header_reads(max, n, t, h)
