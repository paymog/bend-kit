import Base
import ./hash.bend as H
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import ./prefix-crc-block-proof.bend as C
import ./fold-proof.bend as W
import ../lemmas/array.bend as A
import ../journal/crc-linear-proof.bend as GF
import ../journal/crc-word-proof.bend as Poly

def move(+x: U32) -> {H.crc.move(x) == GF.advance(128n, x) : U32}:
  Poly.tables_poly(~(+i => H.crc.tab15(i)), ~(+i => H.crc.tab14(i)), ~(+i => H.crc.tab13(i)), ~(+i => H.crc.tab12(i)), ~96n, x, {==}, {==}, {==}, {==})

def shift(+x: U32) -> {H.crc.shift(x) == GF.advance(256n, x) : U32}:
  Poly.tables_poly(~H.crc.double0, ~H.crc.double1, ~H.crc.double2, ~H.crc.double3, ~224n, x, {==}, {==}, {==}, {==})

def zero(+v: U32) -> {U32.xor(0, v) == v : U32}:
  match v:
    case U32{+w}:
      Equal.cong(Word(32n), U32, t => U32{t}, Word.xor(32n, Word.zero(32n), w), w, GF.xor_zero_left(32n, w))

def shuffle(+a: U32, +b: U32) -> {U32.xor(U32.xor(0, a), U32.xor(b, 0)) == U32.xor(U32.xor(0, b), U32.xor(a, 0)) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      +z = Word.zero(32n)
      Equal.cong(Word(32n), U32, t => U32{t}, Word.xor(32n, Word.xor(32n, z, x), Word.xor(32n, y, z)),
        Word.xor(32n, Word.xor(32n, z, y), Word.xor(32n, x, z)), GF.xor_shuffle(32n, z, x, y, z))

def swap(+a: U32, +b: U32) -> {U32.xor(a, b) == U32.xor(b, a) : U32}:
  %zero(a) : {U32.xor(_, b) == U32.xor(b, a) : U32}
  %Poly.xor_zero(b) : {U32.xor(U32.xor(0, a), _) == U32.xor(b, a) : U32}
  %zero(b) : {U32.xor(U32.xor(0, a), U32.xor(b, 0)) == U32.xor(_, a) : U32}
  %Poly.xor_zero(a) : {U32.xor(U32.xor(0, a), U32.xor(b, 0)) == U32.xor(U32.xor(0, b), _) : U32}
  shuffle(a, b)


def linear(+a: U32, +b: U32) -> {H.crc.move(U32.xor(a, b)) == U32.xor(H.crc.move(a), H.crc.move(b)) : U32}:
  %Equal.sym(U32, H.crc.move(U32.xor(a, b)), GF.advance(128n, U32.xor(a, b)), move(U32.xor(a, b))) : {_ == U32.xor(H.crc.move(a), H.crc.move(b)) : U32}
  %Equal.sym(U32, H.crc.move(a), GF.advance(128n, a), move(a)) : {GF.advance(128n, U32.xor(a, b)) == U32.xor(_, H.crc.move(b)) : U32}
  %Equal.sym(U32, H.crc.move(b), GF.advance(128n, b), move(b)) : {GF.advance(128n, U32.xor(a, b)) == U32.xor(GF.advance(128n, a), _) : U32}
  GF.linear(128n, a, b)

def twice(+a: U32) -> {H.crc.move(H.crc.move(a)) == H.crc.shift(a) : U32}:
  %Equal.sym(U32, H.crc.move(a), GF.advance(128n, a), move(a)) : {H.crc.move(_) == H.crc.shift(a) : U32}
  %Equal.sym(U32, H.crc.shift(a), GF.advance(256n, a), shift(a)) : {H.crc.move(GF.advance(128n, a)) == _ : U32}
  move(GF.advance(128n, a))

def merged(+a: U32, +b: U32) -> {H.crc.move(H.crc.merge(a, b)) == U32.xor(H.crc.move(b), H.crc.shift(a)) : U32}:
  +x = H.crc.move(H.crc.move(a))
  +y = H.crc.move(b)
  %Equal.sym(U32, H.crc.move(H.crc.merge(a, b)), U32.xor(x, y), linear(H.crc.move(a), b)) : {_ == U32.xor(y, H.crc.shift(a)) : U32}
  %twice(a) : {U32.xor(x, y) == U32.xor(y, _) : U32}
  swap(x, y)

def push(+a: U32, +b: U32, +c: U32, +d: U32) ->
    {U32.xor(U32.xor(U32.xor(a, b), c), d) == U32.xor(a, U32.xor(U32.xor(b, c), d)) : U32}:
  %Equal.sym(U32, U32.xor(U32.xor(a, b), c), U32.xor(a, U32.xor(b, c)), GF.xor_assoc(a, b, c)) : {U32.xor(_, d) == U32.xor(a, U32.xor(U32.xor(b, c), d)) : U32}
  GF.xor_assoc(a, U32.xor(b, c), d)

def mix(+a: U32, +b: U32, +hi: U32, +nl: U32, +nh: U32) ->
    {H.crc.mix(U32.xor(a, b), hi, nl, nh) == U32.xor(a, H.crc.mix(b, hi, nl, nh)) : U32}:
  +q = Poly.tables(~(+i => H.crc.tab11(i)), ~(+i => H.crc.tab10(i)), ~(+i => H.crc.tab9(i)), ~(+i => H.crc.tab8(i)), hi)
  +r = Poly.tables(~H.crc.tab7, ~H.crc.tab6, ~H.crc.tab5, ~H.crc.tab4, nl)
  +s = Poly.tables(~H.crc.tab3, ~H.crc.tab2, ~H.crc.tab1, ~H.crc.tab, nh)
  push(a, b, q, U32.xor(r, s))

def block(+h: U32, +m: H.W64, +n: H.W64) ->
    {H.crc.block(h, m, n) == U32.xor(H.crc.move(h), H.crc.block(0, m, n)) : U32}:
  match m n:
    case H.W64{+hi, +lo} H.W64{+nh, +nl}:
      +x = H.crc.move(h)
      +y = H.crc.move(lo)
      %Equal.sym(U32, H.crc.move(U32.xor(h, lo)), U32.xor(x, y), linear(h, lo)) :
        {H.crc.mix(_, hi, nl, nh) == U32.xor(x, H.crc.mix(H.crc.move(U32.xor(0, lo)), hi, nl, nh)) : U32}
      %Equal.sym(U32, U32.xor(0, lo), lo, zero(lo)) : {H.crc.mix(U32.xor(x, y), hi, nl, nh) == U32.xor(x, H.crc.mix(H.crc.move(_), hi, nl, nh)) : U32}
      mix(x, y, hi, nl, nh)

def step(+a: U32, +b: U32, +m: H.W64, +n: H.W64) ->
    {H.crc.block(H.crc.merge(a, b), m, n) == H.crc.merge(b, U32.xor(H.crc.shift(a), H.crc.block(0, m, n))) : U32}:
  +h = H.crc.merge(a, b)
  +v = H.crc.block(0, m, n)
  +x = H.crc.move(b)
  +y = H.crc.shift(a)
  %Equal.sym(U32, H.crc.block(h, m, n), U32.xor(H.crc.move(h), v), block(h, m, n)) : {_ == H.crc.merge(b, U32.xor(y, v)) : U32}
  %Equal.sym(U32, H.crc.move(h), U32.xor(x, y), merged(a, b)) : {U32.xor(_, v) == H.crc.merge(b, U32.xor(y, v)) : U32}
  GF.xor_assoc(x, y, v)

def fold(n: Nat, +t: A.Tree<U32>, +i: U32, +a: U32, +b: U32) ->
    {H.crc.braid(n, i, a, (W.arr(t), b)) == H.crc.fold16(n, (W.arr(t), H.crc.merge(a, b)), i) : Array<U32> & U32}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      +j = U32.add(i, 4)
      +h = H.crc.merge(a, b)
      +v = C.step(t, i, 0)
      +next = U32.xor(H.crc.shift(a), v)
      %Equal.sym(Array<U32> & U32, H.crc.read16(i, (W.arr(t), 0)), (W.arr(t), v), C.native_step(t, i, 0)) :
        {H.crc.braid(p, j, b, H.crc.inject(a, _)) == H.crc.fold16(1n+p, (W.arr(t), h), i) : Array<U32> & U32}
      %Equal.sym(Array<U32> & U32, H.crc.read16(i, (W.arr(t), h)), (W.arr(t), C.step(t, i, h)), C.native_step(t, i, h)) :
        {H.crc.braid(p, j, b, (W.arr(t), next)) == H.crc.fold16(p, _, j) : Array<U32> & U32}
      %Equal.sym(U32, C.step(t, i, h), H.crc.merge(b, next), step(a, b, W.lane(t, i), W.lane(t, U32.add(i, 2)))) :
        {H.crc.braid(p, j, b, (W.arr(t), next)) == H.crc.fold16(p, (W.arr(t), _), j) : Array<U32> & U32}
      fold(p, t, j, b, next)

def blocks(single: Bool, +n: Nat, +t: A.Tree<U32>) ->
    {H.crc.fold16(n, (W.arr(t), 4294967295), 0) == H.crc.blocks(single, n, W.arr(t)) : Array<U32> & U32}:
  match single:
    case True{}: {==}
    case False{}:
      Equal.sym(Array<U32> & U32, H.crc.braid(n, 0, 0, (W.arr(t), 4294967295)), H.crc.fold16(n, (W.arr(t), 4294967295), 0), fold(n, t, 0, 0, 4294967295))

def long(+len: U32, +t: A.Tree<U32>) ->
    {H.crc.fin(H.crc.rest16(len, H.crc.fold16(U32.to_nat(U32.shrn(len, 4n)), (W.arr(t), 4294967295), 0))) == H.crc.choose(False{}, len, W.arr(t)) : Bytes.Bytes & U32}:
  +n = U32.to_nat(U32.shrn(len, 4n))
  Equal.cong(Array<U32> & U32, Bytes.Bytes & U32, r => H.crc.fin(H.crc.rest16(len, r)), H.crc.fold16(n, (W.arr(t), 4294967295), 0),
    H.crc.blocks(U32.is_lt(len, 128), n, W.arr(t)), blocks(U32.is_lt(len, 128), n, t))

def original(short: Bool, +len: U32, a: Array<U32>) -> Bytes.Bytes & U32:
  match short:
    case True{}: H.crc.choose(True{}, len, a)
    case False{}: H.crc.fin(H.crc.rest16(len, H.crc.fold16(U32.to_nat(U32.shrn(len, 4n)), (a, 4294967295), 0)))

def choose(short: Bool, +len: U32, +t: A.Tree<U32>) ->
    {original(short, len, W.arr(t)) == H.crc.choose(short, len, W.arr(t)) : Bytes.Bytes & U32}:
  match short:
    case True{}: {==}
    case False{}: long(len, t)

def snapshot(+len: U32, -a: Array<U32>, s: A.Snapshot(U32, a)) ->
    {original(U32.is_lt(len, 32), len, a) == H.crc32(Bytes.Bytes{len, a}) : Bytes.Bytes & U32}:
  match s:
    case Tuple{+t, Tuple{e, u}}:
      %e : {original(U32.is_lt(len, 32), len, _) == H.crc32(Bytes.Bytes{len, _}) : Bytes.Bytes & U32}
      choose(U32.is_lt(len, 32), len, t)

def crc32(+len: U32, a: Array<U32>) ->
    {original(U32.is_lt(len, 32), len, a) == H.crc32(Bytes.Bytes{len, a}) : Bytes.Bytes & U32}:
  snapshot(len, a, A.snapshot(U32, a))