import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-kit-hash@0.4.6.0/hash.bend as Hash
import ../lemmas/array.bend as Tree
import ./crc-linear-proof.bend as GF
import ./crc-word-proof.bend as Poly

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

def braid.move(+x: U32) -> {Hash.crc.move(x) == GF.advance(128n, x) : U32}:
  Poly.tables_poly(~(+i => Hash.crc.tab15(i)), ~(+i => Hash.crc.tab14(i)), ~(+i => Hash.crc.tab13(i)), ~(+i => Hash.crc.tab12(i)), ~96n, x, {==}, {==}, {==}, {==})

def braid.shift(+x: U32) -> {Hash.crc.shift(x) == GF.advance(256n, x) : U32}:
  Poly.tables_poly(~Hash.crc.double0, ~Hash.crc.double1, ~Hash.crc.double2, ~Hash.crc.double3, ~224n, x, {==}, {==}, {==}, {==})

def braid.zero(+v: U32) -> {U32.xor(0, v) == v : U32}:
  match v:
    case U32{+w}:
      Equal.cong(Word(32n), U32, t => U32{t}, Word.xor(32n, Word.zero(32n), w), w, GF.xor_zero_left(32n, w))

def braid.shuffle(+a: U32, +b: U32) -> {U32.xor(U32.xor(0, a), U32.xor(b, 0)) == U32.xor(U32.xor(0, b), U32.xor(a, 0)) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      +z = Word.zero(32n)
      Equal.cong(Word(32n), U32, t => U32{t}, Word.xor(32n, Word.xor(32n, z, x), Word.xor(32n, y, z)),
        Word.xor(32n, Word.xor(32n, z, y), Word.xor(32n, x, z)), GF.xor_shuffle(32n, z, x, y, z))

def braid.swap(+a: U32, +b: U32) -> {U32.xor(a, b) == U32.xor(b, a) : U32}:
  %braid.zero(a) : {U32.xor(_, b) == U32.xor(b, a) : U32}
  %Poly.xor_zero(b) : {U32.xor(U32.xor(0, a), _) == U32.xor(b, a) : U32}
  %braid.zero(b) : {U32.xor(U32.xor(0, a), U32.xor(b, 0)) == U32.xor(_, a) : U32}
  %Poly.xor_zero(a) : {U32.xor(U32.xor(0, a), U32.xor(b, 0)) == U32.xor(U32.xor(0, b), _) : U32}
  braid.shuffle(a, b)

def braid.linear(+a: U32, +b: U32) -> {Hash.crc.move(U32.xor(a, b)) == U32.xor(Hash.crc.move(a), Hash.crc.move(b)) : U32}:
  %Equal.sym(U32, Hash.crc.move(U32.xor(a, b)), GF.advance(128n, U32.xor(a, b)), braid.move(U32.xor(a, b))) : {_ == U32.xor(Hash.crc.move(a), Hash.crc.move(b)) : U32}
  %Equal.sym(U32, Hash.crc.move(a), GF.advance(128n, a), braid.move(a)) : {GF.advance(128n, U32.xor(a, b)) == U32.xor(_, Hash.crc.move(b)) : U32}
  %Equal.sym(U32, Hash.crc.move(b), GF.advance(128n, b), braid.move(b)) : {GF.advance(128n, U32.xor(a, b)) == U32.xor(GF.advance(128n, a), _) : U32}
  GF.linear(128n, a, b)

def braid.twice(+a: U32) -> {Hash.crc.move(Hash.crc.move(a)) == Hash.crc.shift(a) : U32}:
  %Equal.sym(U32, Hash.crc.move(a), GF.advance(128n, a), braid.move(a)) : {Hash.crc.move(_) == Hash.crc.shift(a) : U32}
  %Equal.sym(U32, Hash.crc.shift(a), GF.advance(256n, a), braid.shift(a)) : {Hash.crc.move(GF.advance(128n, a)) == _ : U32}
  braid.move(GF.advance(128n, a))

def braid.merged(+a: U32, +b: U32) -> {Hash.crc.move(Hash.crc.merge(a, b)) == U32.xor(Hash.crc.move(b), Hash.crc.shift(a)) : U32}:
  +x = Hash.crc.move(Hash.crc.move(a))
  +y = Hash.crc.move(b)
  %Equal.sym(U32, Hash.crc.move(Hash.crc.merge(a, b)), U32.xor(x, y), braid.linear(Hash.crc.move(a), b)) : {_ == U32.xor(y, Hash.crc.shift(a)) : U32}
  %braid.twice(a) : {U32.xor(x, y) == U32.xor(y, _) : U32}
  braid.swap(x, y)

def braid.push(+a: U32, +b: U32, +c: U32, +d: U32) ->
    {U32.xor(U32.xor(U32.xor(a, b), c), d) == U32.xor(a, U32.xor(U32.xor(b, c), d)) : U32}:
  %Equal.sym(U32, U32.xor(U32.xor(a, b), c), U32.xor(a, U32.xor(b, c)), GF.xor_assoc(a, b, c)) : {U32.xor(_, d) == U32.xor(a, U32.xor(U32.xor(b, c), d)) : U32}
  GF.xor_assoc(a, U32.xor(b, c), d)

def braid.mix(+a: U32, +b: U32, +hi: U32, +nl: U32, +nh: U32) ->
    {Hash.crc.mix(U32.xor(a, b), hi, nl, nh) == U32.xor(a, Hash.crc.mix(b, hi, nl, nh)) : U32}:
  +q = Poly.tables(~(+i => Hash.crc.tab11(i)), ~(+i => Hash.crc.tab10(i)), ~(+i => Hash.crc.tab9(i)), ~(+i => Hash.crc.tab8(i)), hi)
  +r = Poly.tables(~Hash.crc.tab7, ~Hash.crc.tab6, ~Hash.crc.tab5, ~Hash.crc.tab4, nl)
  +s = Poly.tables(~Hash.crc.tab3, ~Hash.crc.tab2, ~Hash.crc.tab1, ~Hash.crc.tab, nh)
  braid.push(a, b, q, U32.xor(r, s))

def braid.block(+h: U32, +m: Hash.W64, +n: Hash.W64) ->
    {Hash.crc.block(h, m, n) == U32.xor(Hash.crc.move(h), Hash.crc.block(0, m, n)) : U32}:
  match m n:
    case Hash.W64{+hi, +lo} Hash.W64{+nh, +nl}:
      +x = Hash.crc.move(h)
      +y = Hash.crc.move(lo)
      %Equal.sym(U32, Hash.crc.move(U32.xor(h, lo)), U32.xor(x, y), braid.linear(h, lo)) :
        {Hash.crc.mix(_, hi, nl, nh) == U32.xor(x, Hash.crc.mix(Hash.crc.move(U32.xor(0, lo)), hi, nl, nh)) : U32}
      %Equal.sym(U32, U32.xor(0, lo), lo, braid.zero(lo)) : {Hash.crc.mix(U32.xor(x, y), hi, nl, nh) == U32.xor(x, Hash.crc.mix(Hash.crc.move(_), hi, nl, nh)) : U32}
      braid.mix(x, y, hi, nl, nh)

def braid.step(+a: U32, +b: U32, +m: Hash.W64, +n: Hash.W64) ->
    {Hash.crc.block(Hash.crc.merge(a, b), m, n) == Hash.crc.merge(b, U32.xor(Hash.crc.shift(a), Hash.crc.block(0, m, n))) : U32}:
  +h = Hash.crc.merge(a, b)
  +v = Hash.crc.block(0, m, n)
  +x = Hash.crc.move(b)
  +y = Hash.crc.shift(a)
  %Equal.sym(U32, Hash.crc.block(h, m, n), U32.xor(Hash.crc.move(h), v), braid.block(h, m, n)) : {_ == Hash.crc.merge(b, U32.xor(y, v)) : U32}
  %Equal.sym(U32, Hash.crc.move(h), U32.xor(x, y), braid.merged(a, b)) : {U32.xor(_, v) == Hash.crc.merge(b, U32.xor(y, v)) : U32}
  GF.xor_assoc(x, y, v)

def braid.fold(n: Nat, +t: Tree.Tree<U32>, +i: U32, +a: U32, +b: U32) ->
    {Hash.crc.braid(n, i, a, (Tree.reify(U32, t), b)) == Hash.crc.fold16(n, (Tree.reify(U32, t), Hash.crc.merge(a, b)), i) : Array<U32> & U32}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      +j = U32.add(i, 4)
      +h = Hash.crc.merge(a, b)
      +v = block(t, i, 0)
      +next = U32.xor(Hash.crc.shift(a), v)
      %read16(t, i, 0) :
        {Hash.crc.braid(p, j, b, Hash.crc.inject(a, _)) == Hash.crc.fold16(1n+p, (Tree.reify(U32, t), h), i) : Array<U32> & U32}
      %read16(t, i, h) :
        {Hash.crc.braid(p, j, b, (Tree.reify(U32, t), next)) == Hash.crc.fold16(p, _, j) : Array<U32> & U32}
      %Equal.sym(U32, block(t, i, h), Hash.crc.merge(b, next), braid.step(a, b, lane(t, i), lane(t, U32.add(i, 2)))) :
        {Hash.crc.braid(p, j, b, (Tree.reify(U32, t), next)) == Hash.crc.fold16(p, (Tree.reify(U32, t), _), j) : Array<U32> & U32}
      braid.fold(p, t, j, b, next)

def braid.blocks(single: Bool, +n: Nat, +t: Tree.Tree<U32>) ->
    {Hash.crc.fold16(n, (Tree.reify(U32, t), 4294967295), 0) == Hash.crc.blocks(single, n, Tree.reify(U32, t)) : Array<U32> & U32}:
  match single:
    case True{}: {==}
    case False{}:
      Equal.sym(Array<U32> & U32, Hash.crc.braid(n, 0, 0, (Tree.reify(U32, t), 4294967295)), Hash.crc.fold16(n, (Tree.reify(U32, t), 4294967295), 0), braid.fold(n, t, 0, 0, 4294967295))

def braid.long(+len: U32, +t: Tree.Tree<U32>) ->
    {Hash.crc.fin(Hash.crc.rest16(len, Hash.crc.fold16(U32.to_nat(U32.shrn(len, 4n)), (Tree.reify(U32, t), 4294967295), 0))) == Hash.crc.choose(False{}, len, Tree.reify(U32, t)) : Bytes.Bytes & U32}:
  +n = U32.to_nat(U32.shrn(len, 4n))
  Equal.cong(Array<U32> & U32, Bytes.Bytes & U32, r => Hash.crc.fin(Hash.crc.rest16(len, r)), Hash.crc.fold16(n, (Tree.reify(U32, t), 4294967295), 0),
    Hash.crc.blocks(U32.is_lt(len, 128), n, Tree.reify(U32, t)), braid.blocks(U32.is_lt(len, 128), n, t))

def choose(short: Bool, +len: U32, +t: Tree.Tree<U32>) -> {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, initial(short, len, t, 4294967295)), 4294967295)) == Hash.crc.choose(short, len, Tree.reify(U32, t)) : Bytes.Bytes & U32}:
  match short:
    case True{}:
      %wfold(~Hash.crc.word, U32.to_nat(U32.shrn(len, 2n)), t, 0, 4294967295) : {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, initial(True{}, len, t, 4294967295)), 4294967295)) == Hash.crc.fin(Hash.bytewise.rest(~U32, ~Hash.crc.byte, len, _)) : Bytes.Bytes & U32}
      tail_model(len, t, initial(True{}, len, t, 4294967295))
    case False{}:
      %braid.long(len, t) : {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, initial(False{}, len, t, 4294967295)), 4294967295)) == _ : Bytes.Bytes & U32}
      %fold16(U32.to_nat(U32.shrn(len, 4n)), t, 0, 4294967295) : {(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.xor(tail(len, t, initial(False{}, len, t, 4294967295)), 4294967295)) == Hash.crc.fin(Hash.crc.rest16(len, _)) : Bytes.Bytes & U32}
      rest16(len, t, blocks(U32.to_nat(U32.shrn(len, 4n)), t, 0, 4294967295))

def crc(+len: U32, +t: Tree.Tree<U32>) -> U32:
  U32.xor(tail(len, t, initial(U32.is_lt(len, 32), len, t, 4294967295)), 4294967295)

def crc_tree(+len: U32, +t: Tree.Tree<U32>) -> {(Bytes.Bytes{len, Tree.reify(U32, t)}, crc(len, t)) == Hash.crc32(Bytes.Bytes{len, Tree.reify(U32, t)}) : Bytes.Bytes & U32}:
  choose(U32.is_lt(len, 32), len, t)
