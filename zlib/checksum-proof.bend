# Hashing reads the buffer without changing it.
import Base
import ../lemmas/array.bend as Tree
import ../journal/crc-proof.bend as CRC
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-kit-hash@0.4.6.0/hash.bend as H

type Preservation<-A: Type, -S: Data, -a: A, -r: A & S> is Type:
  Preserved{value: S, eq: {r == (a, value) : A & S}}

def Kept(-A: Type, -S: Data, -a: A, -r: A & S) -> Type:
  Preservation<A, S, a, r>

def Preserved(-A: Type, -a: A, -r: A & U32) -> Type:
  Preservation<A, U32, a, r>

def words(~S: Data, ~step: S -> @+c: U32 -> S, n: Nat, +t: Tree.Tree<U32>, +i: U32, +w: U32, +h: S) -> Kept(Array<U32>, S, Tree.reify(U32, t), H.wfold(~S, ~step, n, (Tree.reify(U32, t), w), i, h)):
  match n:
    case 0n:
      Preserved{h, {==}}
    case 1n+p:
      +j = (i + 1 : U32)
      %Tree.tree_get(U32, t, j) : Kept(Array<U32>, S, Tree.reify(U32, t), H.wfold(~S, ~step, p, _, j, step(h, w)))
      words(~S, ~step, p, t, j, Tree.read(U32, t, j), step(h, w))

def wfrom(~S: Data, ~step: S -> @+c: U32 -> S, +n: Nat, +t: Tree.Tree<U32>, +i: U32, +h: S) -> Kept(Array<U32>, S, Tree.reify(U32, t), H.wfrom(~S, ~step, n, Tree.reify(U32, t), i, h)):
  %Tree.tree_get(U32, t, i) : Kept(Array<U32>, S, Tree.reify(U32, t), H.wfold(~S, ~step, n, _, i, h))
  words(~S, ~step, n, t, i, Tree.read(U32, t, i), h)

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

def rest(~S: Data, ~byte: S -> @+c: U32 -> S, +len: U32, +t: Tree.Tree<U32>, -r: Array<U32> & S, w: Kept(Array<U32>, S, Tree.reify(U32, t), r)) -> Kept(Bytes.Bytes, S, Bytes.Bytes{len, Tree.reify(U32, t)}, H.bytewise.rest(~S, ~byte, len, r)):
  match w:
    case Preserved{+h, e}:
      %Equal.sym(Array<U32> & S, r, (Tree.reify(U32, t), h), e) : Kept(Bytes.Bytes, S, Bytes.Bytes{len, Tree.reify(U32, t)}, H.bytewise.rest(~S, ~byte, len, _))
      %Tree.tree_get(U32, t, (len >> 2n : U32)) : Kept(Bytes.Bytes, S, Bytes.Bytes{len, Tree.reify(U32, t)}, H.bytewise.last(~S, ~byte, len, h, _))
      Preserved{H.tail(~S, ~byte, U32.to_nat((len .&. 3 : U32)), Tree.read(U32, t, (len >> 2n : U32)), h), {==}}

def bytewise(~S: Data, ~byte: S -> @+c: U32 -> S, ~word: S -> @+c: U32 -> S, +len: U32, +t: Tree.Tree<U32>, +h: S) -> Kept(Bytes.Bytes, S, Bytes.Bytes{len, Tree.reify(U32, t)}, H.bytewise(~S, ~byte, ~word, Bytes.Bytes{len, Tree.reify(U32, t)}, h)):
  rest(~S, ~byte, len, t, H.wfrom(~S, ~word, U32.to_nat((len >> 2n : U32)), Tree.reify(U32, t), 0, h), wfrom(~S, ~word, U32.to_nat((len >> 2n : U32)), t, 0, h))

def adler_fin(-b: Bytes.Bytes, -r: Bytes.Bytes & H.Adler, p: Kept(Bytes.Bytes, H.Adler, b, r)) -> Preserved(Bytes.Bytes, b, H.adler.fin(r)):
  match p:
    case Preserved{+h, e}:
      %Equal.sym(Bytes.Bytes & H.Adler, r, (b, h), e) : Preserved(Bytes.Bytes, b, H.adler.fin(_))
      Preserved{H.adler.pack(h), {==}}

def adler32(+len: U32, +t: Tree.Tree<U32>) -> Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.adler32(Bytes.Bytes{len, Tree.reify(U32, t)})):
  +start = {H.Adler{1, 0, 1388} : H.Adler}
  -b : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
  adler_fin(b, H.bytewise(~H.Adler, ~H.adler.step, ~H.adler.add, b, start), bytewise(~H.Adler, ~H.adler.step, ~H.adler.add, len, t, start))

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
      rest(~U32, ~H.crc.byte, len, t, H.wfrom(~U32, ~H.crc.word, n, Tree.reify(U32, t), i, h), wfrom(~U32, ~H.crc.word, n, t, i, h))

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
      crc_fin(b, H.bytewise(~U32, ~H.crc.byte, ~H.crc.word, b, 4294967295), bytewise(~U32, ~H.crc.byte, ~H.crc.word, len, t, 4294967295))
    case False{}:
      +n = U32.to_nat((len >> 4n : U32))
      -r = H.crc.fold16(n, (Tree.reify(U32, t), 4294967295), 0)
      %CRC.braid.long(len, t) : Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, _)
      crc_fin(Bytes.Bytes{len, Tree.reify(U32, t)}, H.crc.rest16(len, r), crc_rest16(len, t, r, crc16(n, t, 0, 4294967295)))

def crc32(+len: U32, +t: Tree.Tree<U32>) -> Preserved(Bytes.Bytes, Bytes.Bytes{len, Tree.reify(U32, t)}, H.crc32(Bytes.Bytes{len, Tree.reify(U32, t)})):
  crc_choose(U32.is_lt(len, 32), len, t)
