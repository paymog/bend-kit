import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-hash@0.3.2.4/hash.bend as Hash
import ../lemmas/array.bend as Tree

# Model the read-only array traversals without normalizing the CRC tables.
def lane(+t: Tree.Tree<U32>, +i: U32) -> Hash.W64:
  Hash.W64{Tree.read(U32, t, U32.add(i, 1)), Tree.read(U32, t, i)}

def get2(+t: Tree.Tree<U32>, +i: U32) -> {(Tree.reify(U32, t), lane(t, i)) == Hash.get2(Tree.reify(U32, t), i) : Array<U32> & Hash.W64}:
  %Tree.tree_get(U32, t, i) : {(Tree.reify(U32, t), lane(t, i)) == Hash.get2.lo(i, _) : Array<U32> & Hash.W64}
  %Tree.tree_get(U32, t, U32.add(i, 1)) : {(Tree.reify(U32, t), lane(t, i)) == Hash.get2.of(Tree.read(U32, t, i), _) : Array<U32> & Hash.W64}
  {==}

def words(~f: U32 -> @+c:U32 -> U32, n: Nat, +t: Tree.Tree<U32>, +i: U32, h: U32) -> U32:
  match n:
    case 0n:
      h
    case 1n+p:
      words(~f, p, t, U32.add(i, 1), f(h, Tree.read(U32, t, i)))

def wfold(~f: U32 -> @+c:U32 -> U32, n: Nat, +t: Tree.Tree<U32>, +i: U32, h: U32) -> {(Tree.reify(U32, t), words(~f, n, t, i, h)) == Hash.wfrom(~U32, ~f, n, Tree.reify(U32, t), i, h) : Array<U32> & U32}:
  match n:
    case 0n:
      %Tree.tree_get(U32, t, i) : {(Tree.reify(U32, t), h) == Hash.wfold(~U32, ~f, 0n, _, i, h) : Array<U32> & U32}
      {==}
    case 1n+p:
      %Tree.tree_get(U32, t, i) : {(Tree.reify(U32, t), words(~f, 1n+p, t, i, h)) == Hash.wfold(~U32, ~f, 1n+p, _, i, h) : Array<U32> & U32}
      wfold(~f, p, t, U32.add(i, 1), f(h, Tree.read(U32, t, i)))

def lanes(~f: U32 -> @+m:Hash.W64 -> U32, n: Nat, +t: Tree.Tree<U32>, +i: U32, h: U32) -> U32:
  match n:
    case 0n:
      h
    case 1n+p:
      lanes(~f, p, t, U32.add(i, 2), f(h, lane(t, i)))

def dfold(~f: U32 -> @+m:Hash.W64 -> U32, n: Nat, +t: Tree.Tree<U32>, +i: U32, h: U32) -> {(Tree.reify(U32, t), lanes(~f, n, t, i, h)) == Hash.dfrom(~U32, ~f, n, Tree.reify(U32, t), i, h) : Array<U32> & U32}:
  match n:
    case 0n:
      %get2(t, i) : {(Tree.reify(U32, t), h) == Hash.dfold(~U32, ~f, 0n, _, i, h) : Array<U32> & U32}
      {==}
    case 1n+p:
      %get2(t, i) : {(Tree.reify(U32, t), lanes(~f, 1n+p, t, i, h)) == Hash.dfold(~U32, ~f, 1n+p, _, i, h) : Array<U32> & U32}
      dfold(~f, p, t, U32.add(i, 2), f(h, lane(t, i)))

def block(+t: Tree.Tree<U32>, +i: U32, h: U32) -> U32:
  Hash.crc.block(h, lane(t, i), lane(t, U32.add(i, 2)))

def read16(+t: Tree.Tree<U32>, +i: U32, +h: U32) -> {(Tree.reify(U32, t), block(t, i, h)) == Hash.crc.read16(i, (Tree.reify(U32, t), h)) : Array<U32> & U32}:
  %get2(t, i) : {(Tree.reify(U32, t), block(t, i, h)) == Hash.crc.read16.lo(h, i, _) : Array<U32> & U32}
  %get2(t, U32.add(i, 2)) : {(Tree.reify(U32, t), block(t, i, h)) == Hash.crc.read16.hi(h, lane(t, i), _) : Array<U32> & U32}
  {==}

def blocks(n: Nat, +t: Tree.Tree<U32>, +i: U32, h: U32) -> U32:
  match n:
    case 0n:
      h
    case 1n+p:
      blocks(p, t, U32.add(i, 4), block(t, i, h))

def fold16(n: Nat, +t: Tree.Tree<U32>, +i: U32, +h: U32) -> {(Tree.reify(U32, t), blocks(n, t, i, h)) == Hash.crc.fold16(n, (Tree.reify(U32, t), h), i) : Array<U32> & U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %read16(t, i, h) : {(Tree.reify(U32, t), blocks(1n+p, t, i, h)) == Hash.crc.fold16(p, _, U32.add(i, 4)) : Array<U32> & U32}
      fold16(p, t, U32.add(i, 4), block(t, i, h))

def tail(+len: U32, +t: Tree.Tree<U32>, h: U32) -> U32:
  Hash.tail(~U32, ~Hash.crc.byte, U32.to_nat(U32.and(len, 3)), Tree.read(U32, t, U32.shrn(len, 2n)), h)

def tail_model(+len: U32, +t: Tree.Tree<U32>, +h: U32) -> {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, h), 4294967295)) == Hash.crc.fin(Hash.bytewise.rest(~U32, ~Hash.crc.byte, len, (Tree.reify(U32, t), h))) : Bytes.Bytes & U32}:
  %Tree.tree_get(U32, t, U32.shrn(len, 2n)) : {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, h), 4294967295)) == Hash.crc.fin(Hash.bytewise.last(~U32, ~Hash.crc.byte, len, h, _)) : Bytes.Bytes & U32}
  {==}

def after_lanes(+len: U32, +t: Tree.Tree<U32>, h: U32) -> U32:
  words(~Hash.crc.word, U32.to_nat(((len >> 2n) .&. 1 : U32)), t, ((len >> 3n) << 1n : U32), h)

def after_blocks(+len: U32, +t: Tree.Tree<U32>, h: U32) -> U32:
  lanes(~Hash.crc.lane, U32.to_nat(((len >> 3n) .&. 1 : U32)), t, ((len >> 4n) << 2n : U32), h)

def rest(+len: U32, +t: Tree.Tree<U32>, +h: U32) -> {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, after_lanes(len, t, h)), 4294967295)) == Hash.crc.fin(Hash.crc.rest(len, (Tree.reify(U32, t), h))) : Bytes.Bytes & U32}:
  %wfold(~Hash.crc.word, U32.to_nat(((len >> 2n) .&. 1 : U32)), t, ((len >> 3n) << 1n : U32), h) : {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, after_lanes(len, t, h)), 4294967295)) == Hash.crc.fin(Hash.bytewise.rest(~U32, ~Hash.crc.byte, len, _)) : Bytes.Bytes & U32}
  tail_model(len, t, after_lanes(len, t, h))

def rest16(+len: U32, +t: Tree.Tree<U32>, +h: U32) -> {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, after_lanes(len, t, after_blocks(len, t, h))), 4294967295)) == Hash.crc.fin(Hash.crc.rest16(len, (Tree.reify(U32, t), h))) : Bytes.Bytes & U32}:
  %dfold(~Hash.crc.lane, U32.to_nat(((len >> 3n) .&. 1 : U32)), t, ((len >> 4n) << 2n : U32), h) : {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, after_lanes(len, t, after_blocks(len, t, h))), 4294967295)) == Hash.crc.fin(Hash.crc.rest(len, _)) : Bytes.Bytes & U32}
  rest(len, t, after_blocks(len, t, h))

def initial(short: Bool, +len: U32, +t: Tree.Tree<U32>, h: U32) -> U32:
  match short:
    case True{}:
      words(~Hash.crc.word, U32.to_nat(U32.shrn(len, 2n)), t, 0, h)
    case False{}:
      after_lanes(len, t, after_blocks(len, t, blocks(U32.to_nat(U32.shrn(len, 4n)), t, 0, h)))

def choose(short: Bool, +len: U32, +t: Tree.Tree<U32>) -> {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, initial(short, len, t, 4294967295)), 4294967295)) == Hash.crc.choose(short, len, Tree.reify(U32, t)) : Bytes.Bytes & U32}:
  match short:
    case True{}:
      %wfold(~Hash.crc.word, U32.to_nat(U32.shrn(len, 2n)), t, 0, 4294967295) : {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, initial(True{}, len, t, 4294967295)), 4294967295)) == Hash.crc.fin(Hash.bytewise.rest(~U32, ~Hash.crc.byte, len, _)) : Bytes.Bytes & U32}
      tail_model(len, t, initial(True{}, len, t, 4294967295))
    case False{}:
      %fold16(U32.to_nat(U32.shrn(len, 4n)), t, 0, 4294967295) : {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, initial(False{}, len, t, 4294967295)), 4294967295)) == Hash.crc.fin(Hash.crc.rest16(len, _)) : Bytes.Bytes & U32}
      rest16(len, t, blocks(U32.to_nat(U32.shrn(len, 4n)), t, 0, 4294967295))

def crc(+len: U32, +t: Tree.Tree<U32>) -> U32:
  U32.xor(tail(len, t, initial(U32.is_lt(len, 32), len, t, 4294967295)), 4294967295)

def crc_tree(+len: U32, +t: Tree.Tree<U32>) -> {(Bytes.Bytes{len, Tree.reify(U32, t)}, crc(len, t)) == Hash.crc32(Bytes.Bytes{len, Tree.reify(U32, t)}) : Bytes.Bytes & U32}:
  choose(U32.is_lt(len, 32), len, t)
