import Base
import bend-kit-hash@0.3.2.4/hash.bend as H
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../lemmas/array.bend as A
import ./crc-block-proof.bend as Block
import ./crc-index-proof.bend as I

def get(+t: A.Tree<U32>, +i: U32) -> U32:
  A.read(U32, t, i)

def array(t: A.Tree<U32>) -> Array<U32>:
  A.reify(U32, t)

def walk(n: Nat, +t: A.Tree<U32>, +i: U32, +h: U32) -> U32:
  match n:
    case 0n: h
    case 1n+p: walk(p, t, U32.add(i, 1), Block.block_word(h, get(t, i)))

def group_count(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: 4n+group_count(p)

def read2(+t: A.Tree<U32>, +i: U32) -> H.W64:
  H.W64{get(t, U32.add(i, 1)), get(t, i)}

def get2(+t: A.Tree<U32>, +i: U32) -> {H.get2(array(t), i) == (array(t), read2(t, i)) : Array<U32> & H.W64}:
  %A.tree_get(U32, t, i) :
    {H.get2.lo(i, _) == (array(t), read2(t, i)) : Array<U32> & H.W64}
  %A.tree_get(U32, t, U32.add(i, 1)) :
    {H.get2.of(get(t, i), _) == (array(t), read2(t, i)) : Array<U32> & H.W64}
  {==}

def read16(+t: A.Tree<U32>, +i: U32, +h: U32) -> U32:
  H.crc.block(h, read2(t, i), read2(t, U32.add(i, 2)))

def get16(+t: A.Tree<U32>, +i: U32, +h: U32) ->
    {H.crc.read16(i, (array(t), h)) == (array(t), read16(t, i, h)) : Array<U32> & U32}:
  %Equal.sym(Array<U32> & H.W64, H.get2(array(t), i), (array(t), read2(t, i)), get2(t, i)) :
    {H.crc.read16.lo(h, i, _) == (array(t), read16(t, i, h)) : Array<U32> & U32}
  +j = U32.add(i, 2)
  %Equal.sym(Array<U32> & H.W64, H.get2(array(t), j), (array(t), read2(t, j)), get2(t, j)) :
    {H.crc.read16.hi(h, read2(t, i), _) == (array(t), read16(t, i, h)) : Array<U32> & U32}
  {==}

def i2(+i: U32, +lim: Nat, eq: {L.pow2(32n) == lim : Nat}) -> {U32.add(U32.add(i, 1), 1) == U32.add(i, 2) : U32}:
  I.add_assoc_at(i, 1, 1, lim, eq)

def i4(+i: U32, +lim: Nat, +eq: {L.pow2(32n) == lim : Nat}) -> {U32.add(U32.add(U32.add(U32.add(i, 1), 1), 1), 1) == U32.add(i, 4) : U32}:
  %Equal.sym(U32, U32.add(U32.add(i, 1), 1), U32.add(i, 2), i2(i, lim, eq)) : {U32.add(U32.add(_, 1), 1) == U32.add(i, 4) : U32}
  %Equal.sym(U32, U32.add(U32.add(U32.add(i, 2), 1), 1), U32.add(U32.add(i, 2), 2), i2(U32.add(i, 2), lim, eq)) : {_ == U32.add(i, 4) : U32}
  I.add_assoc_at(i, 2, 2, lim, eq)

def walk4(+more: Nat, +t: A.Tree<U32>, +i: U32, +h: U32, +lim: Nat, +eq: {L.pow2(32n) == lim : Nat}) ->
    {walk(4n+more, t, i, h) == walk(more, t, U32.add(i, 4), read16(t, i, h)) : U32}:
  +j = U32.add(i, 1)
  +k = U32.add(j, 1)
  +s = U32.add(i, 2)
  +q = U32.add(i, 4)
  +lo = read2(t, i)
  +hi = read2(t, s)
  +pair = Block.block_word(Block.block_word(h, get(t, i)), get(t, j))
  %Equal.sym(U32, U32.add(U32.add(k, 1), 1), q, i4(i, lim, eq)) : {walk(more, t, _, Block.block_word(Block.block_word(pair, get(t, k)), get(t, U32.add(k, 1)))) == walk(more, t, q, read16(t, i, h)) : U32}
  %Equal.sym(U32, k, s, i2(i, lim, eq)) : {walk(more, t, q, Block.block_word(Block.block_word(pair, get(t, _)), get(t, U32.add(_, 1)))) == walk(more, t, q, read16(t, i, h)) : U32}
  %Block.block(h, lo, hi) : {walk(more, t, q, Block.block_word(Block.block_word(pair, get(t, s)), get(t, U32.add(s, 1)))) == walk(more, t, q, _) : U32}
  {==}

def fold16(n: Nat, +t: A.Tree<U32>, +i: U32, +h: U32, +lim: Nat, +eq: {L.pow2(32n) == lim : Nat}) ->
    {H.crc.fold16(n, (array(t), h), i) == (array(t), walk(group_count(n), t, i, h)) : Array<U32> & U32}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      +next = U32.add(i, 4)
      +crc = read16(t, i, h)
      %Equal.sym(Array<U32> & U32, H.crc.read16(i, (array(t), h)), (array(t), crc), get16(t, i, h)) :
        {H.crc.fold16(p, _, next) == (array(t), walk(4n+group_count(p), t, i, h)) : Array<U32> & U32}
      %Equal.sym(U32, walk(4n+group_count(p), t, i, h), walk(group_count(p), t, next, crc), walk4(group_count(p), t, i, h, lim, eq)) :
        {H.crc.fold16(p, (array(t), crc), next) == (array(t), _) : Array<U32> & U32}
      fold16(p, t, next, crc, lim, eq)

def skip(n: Nat, +i: U32) -> U32:
  match n:
    case 0n: i
    case 1n+p: skip(p, U32.add(i, 4))

def split(n: Nat, +rest: Nat, +t: A.Tree<U32>, +i: U32, +h: U32, +lim: Nat, +eq: {L.pow2(32n) == lim : Nat}) ->
    {walk(Nat.add(group_count(n), rest), t, i, h) == walk(rest, t, skip(n, i), walk(group_count(n), t, i, h)) : U32}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      +next = U32.add(i, 4)
      +crc = read16(t, i, h)
      +m = group_count(p)
      %Equal.sym(U32, walk(4n+Nat.add(m, rest), t, i, h), walk(Nat.add(m, rest), t, next, crc), walk4(Nat.add(m, rest), t, i, h, lim, eq)) :
        {_ == walk(rest, t, skip(p, next), walk(4n+m, t, i, h)) : U32}
      %Equal.sym(U32, walk(4n+m, t, i, h), walk(m, t, next, crc), walk4(m, t, i, h, lim, eq)) :
        {walk(Nat.add(m, rest), t, next, crc) == walk(rest, t, skip(p, next), _) : U32}
      split(p, rest, t, next, crc, lim, eq)

def fold_words(n: Nat, +t: A.Tree<U32>, +i: U32, +h: U32) ->
    {H.wfrom(~U32, ~H.crc.word, n, array(t), i, h) == (array(t), walk(n, t, i, h)) : Array<U32> & U32}:
  match n:
    case 0n:
      %A.tree_get(U32, t, i) :
        {H.wfold(~U32, ~H.crc.word, 0n, _, i, h) == (array(t), h) : Array<U32> & U32}
      {==}
    case 1n+ +p:
      +v = get(t, i)
      +next = U32.add(i, 1)
      %A.tree_get(U32, t, i) :
        {H.wfold(~U32, ~H.crc.word, 1n+p, _, i, h) == (array(t), walk(1n+p, t, i, h)) : Array<U32> & U32}
      %Block.step(h, v) :
        {H.wfrom(~U32, ~H.crc.word, p, array(t), next, _) == (array(t), walk(p, t, next, Block.block_word(h, v))) : Array<U32> & U32}
      fold_words(p, t, next, Block.block_word(h, v))
