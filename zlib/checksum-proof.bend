# Hashing reads the buffer without changing it.
import Base
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-hash@0.3.2.4/hash.bend as H

type Preservation<-A: Type, -a: A, -r: A & U32> is Type:
  Preserved{value: U32, eq: {r == (a, value) : A & U32}}

def Preserved(-A: Type, -a: A, -r: A & U32) -> Type:
  Preservation<A, a, r>

def words(~step: U32 -> @+c: U32 -> U32, n: Nat, +t: Tree.Tree<U32>, +i: U32, +w: U32, +h: U32) -> Preserved(Array<U32>, Tree.reify(U32, t), H.wfold(~U32, ~step, n, (Tree.reify(U32, t), w), i, h)):
  match n:
    case 0n:
      Preserved{h, {==}}
    case 1n+p:
      +j = (i + 1 : U32)
      %Tree.tree_get(U32, t, j) : Preserved(Array<U32>, Tree.reify(U32, t), H.wfold(~U32, ~step, p, _, j, step(h, w)))
      words(~step, p, t, j, Tree.read(U32, t, j), step(h, w))

def wfrom(~step: U32 -> @+c: U32 -> U32, +n: Nat, +t: Tree.Tree<U32>, +i: U32, +h: U32) -> Preserved(Array<U32>, Tree.reify(U32, t), H.wfrom(~U32, ~step, n, Tree.reify(U32, t), i, h)):
  %Tree.tree_get(U32, t, i) : Preserved(Array<U32>, Tree.reify(U32, t), H.wfold(~U32, ~step, n, _, i, h))
  words(~step, n, t, i, Tree.read(U32, t, i), h)

def lane(+t: Tree.Tree<U32>, +i: U32) -> {H.get2(Tree.reify(U32, t), i) == (Tree.reify(U32, t), H.W64{Tree.read(U32, t, (i + 1 : U32)), Tree.read(U32, t, i)}) : Array<U32> & H.W64}:
  %Tree.tree_get(U32, t, i) : {H.get2.lo(i, _) == (Tree.reify(U32, t), H.W64{Tree.read(U32, t, (i + 1 : U32)), Tree.read(U32, t, i)}) : Array<U32> & H.W64}
  %Tree.tree_get(U32, t, (i + 1 : U32)) : {H.get2.of(Tree.read(U32, t, i), _) == (Tree.reify(U32, t), H.W64{Tree.read(U32, t, (i + 1 : U32)), Tree.read(U32, t, i)}) : Array<U32> & H.W64}
  {==}

def lanes(n: Nat, +t: Tree.Tree<U32>, +i: U32, +m: H.W64, +h: U32) -> Preserved(Array<U32>, Tree.reify(U32, t), H.dfold(~U32, ~H.crc.lane, n, (Tree.reify(U32, t), m), i, h)):
  match n:
    case 0n:
      Preserved{h, {==}}
    case 1n+p:
      +j = (i + 2 : U32)
      %Equal.sym(Array<U32> & H.W64, H.get2(Tree.reify(U32, t), j), (Tree.reify(U32, t), H.W64{Tree.read(U32, t, (j + 1 : U32)), Tree.read(U32, t, j)}), lane(t, j)) : Preserved(Array<U32>, Tree.reify(U32, t), H.dfold(~U32, ~H.crc.lane, p, _, j, H.crc.lane(h, m)))
      lanes(p, t, j, H.W64{Tree.read(U32, t, (j + 1 : U32)), Tree.read(U32, t, j)}, H.crc.lane(h, m))

def dfrom(+n: Nat, +t: Tree.Tree<U32>, +i: U32, +h: U32) -> Preserved(Array<U32>, Tree.reify(U32, t), H.dfrom(~U32, ~H.crc.lane, n, Tree.reify(U32, t), i, h)):
  %Equal.sym(Array<U32> & H.W64, H.get2(Tree.reify(U32, t), i), (Tree.reify(U32, t), H.W64{Tree.read(U32, t, (i + 1 : U32)), Tree.read(U32, t, i)}), lane(t, i)) : Preserved(Array<U32>, Tree.reify(U32, t), H.dfold(~U32, ~H.crc.lane, n, _, i, h))
  lanes(n, t, i, H.W64{Tree.read(U32, t, (i + 1 : U32)), Tree.read(U32, t, i)}, h)

def rest(~byte: U32 -> @+c: U32 -> U32, +len: U32, +t: Tree.Tree<U32>, -r: Array<U32> & U32, w: Preserved(Array<U32>, Tree.reify(U32, t), r)) -> Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.bytewise.rest(~U32, ~byte, len, r)):
  match w:
    case Preserved{+h, e}:
      %Equal.sym(Array<U32> & U32, r, (Tree.reify(U32, t), h), e) : Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.bytewise.rest(~U32, ~byte, len, _))
      %Tree.tree_get(U32, t, (len >> 2n : U32)) : Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.bytewise.last(~U32, ~byte, len, h, _))
      Preserved{H.tail(~U32, ~byte, U32.to_nat((len .&. 3 : U32)), Tree.read(U32, t, (len >> 2n : U32)), h), {==}}

def bytewise(~byte: U32 -> @+c: U32 -> U32, ~word: U32 -> @+c: U32 -> U32, +len: U32, +t: Tree.Tree<U32>, +h: U32) -> Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.bytewise(~U32, ~byte, ~word, Bytes.Bytes{len, Tree.reify(U32, t)}, h)):
  rest(~byte, len, t, H.wfrom(~U32, ~word, U32.to_nat((len >> 2n : U32)), Tree.reify(U32, t), 0, h), wfrom(~word, U32.to_nat((len >> 2n : U32)), t, 0, h))

def adler32(+len: U32, +t: Tree.Tree<U32>) -> Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.adler32(Bytes.Bytes{len, Tree.reify(U32, t)})):
  bytewise(~H.adler.byte, ~H.adler.word, len, t, 1)

def crc16(n: Nat, +t: Tree.Tree<U32>, +i: U32, +h: U32) -> Preserved(Array<U32>, Tree.reify(U32, t), H.crc.fold16(n, (Tree.reify(U32, t), h), i)):
  match n:
    case 0n:
      Preserved{h, {==}}
    case 1n+p:
      +j = (i + 2 : U32)
      +mi : H.W64 = H.W64{Tree.read(U32, t, (i + 1 : U32)), Tree.read(U32, t, i)}
      +mj : H.W64 = H.W64{Tree.read(U32, t, (j + 1 : U32)), Tree.read(U32, t, j)}
      %Equal.sym(Array<U32> & H.W64, H.get2(Tree.reify(U32, t), i), (Tree.reify(U32, t), mi), lane(t, i)) : Preserved(Array<U32>, Tree.reify(U32, t), H.crc.fold16(p, H.crc.read16.lo(h, i, _), (i + 4 : U32)))
      %Equal.sym(Array<U32> & H.W64, H.get2(Tree.reify(U32, t), j), (Tree.reify(U32, t), mj), lane(t, j)) : Preserved(Array<U32>, Tree.reify(U32, t), H.crc.fold16(p, H.crc.read16.hi(h, mi, _), (i + 4 : U32)))
      crc16(p, t, (i + 4 : U32), H.crc.block(h, mi, mj))

def crc_rest(+len: U32, +t: Tree.Tree<U32>, -r: Array<U32> & U32, p: Preserved(Array<U32>, Tree.reify(U32, t), r)) -> Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.crc.rest(len, r)):
  match p:
    case Preserved{+h, e}:
      +n = U32.to_nat(((len >> 2n) .&. 1 : U32))
      +i = ((len >> 3n) << 1n : U32)
      %Equal.sym(Array<U32> & U32, r, (Tree.reify(U32, t), h), e) : Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.crc.rest(len, _))
      rest(~H.crc.byte, len, t, H.wfrom(~U32, ~H.crc.word, n, Tree.reify(U32, t), i, h), wfrom(~H.crc.word, n, t, i, h))

def crc_rest16(+len: U32, +t: Tree.Tree<U32>, -r: Array<U32> & U32, p: Preserved(Array<U32>, Tree.reify(U32, t), r)) -> Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.crc.rest16(len, r)):
  match p:
    case Preserved{+h, e}:
      +n = U32.to_nat(((len >> 3n) .&. 1 : U32))
      +i = ((len >> 4n) << 2n : U32)
      %Equal.sym(Array<U32> & U32, r, (Tree.reify(U32, t), h), e) : Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.crc.rest16(len, _))
      crc_rest(len, t, H.dfrom(~U32, ~H.crc.lane, n, Tree.reify(U32, t), i, h), dfrom(n, t, i, h))

def crc_fin(-b: Bytes.Bytes, -r: Bytes.Bytes & U32, p: Preserved(Bytes.Bytes, b, r)) -> Preserved(Bytes.Bytes, b, H.crc.fin(r)):
  match p:
    case Preserved{+h, e}:
      %Equal.sym(Bytes.Bytes & U32, r, (b, h), e) : Preserved(Bytes.Bytes, b, H.crc.fin(_))
      Preserved{(h .^. 4294967295 : U32), {==}}

def crc_choose(short: Bool, +len: U32, +t: Tree.Tree<U32>) -> Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.crc.choose(short, len, Tree.reify(U32, t))):
  match short:
    case True{}:
      -b : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
      crc_fin(b, H.bytewise(~U32, ~H.crc.byte, ~H.crc.word, b, 4294967295), bytewise(~H.crc.byte, ~H.crc.word, len, t, 4294967295))
    case False{}:
      +n = U32.to_nat((len >> 4n : U32))
      -r = H.crc.fold16(n, (Tree.reify(U32, t), 4294967295), 0)
      crc_fin(Bytes.Bytes{len, Tree.reify(U32, t)}, H.crc.rest16(len, r), crc_rest16(len, t, r, crc16(n, t, 0, 4294967295)))

def crc32(+len: U32, +t: Tree.Tree<U32>) -> Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.crc32(Bytes.Bytes{len, Tree.reify(U32, t)})):
  crc_choose(U32.is_lt(len, 32), len, t)
