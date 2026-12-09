import Base
import ./crc-linear-proof.bend as GF
import ./crc-chunk-proof.bend as Chunk
import ./crc-table-proof.bend as Tbl
import ../bits/field-proof.bend as Field
import ../bytes/hub-proof.bend as Hub
import bend-kit-hash@0.3.2.4/hash.bend as Hash
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def high_bound(k: Nat, +n: Nat, +w: Word(Nat.add(k, n))) ->
    N.lt(Field.high(Nat.add(k, n), k, w), L.pow2(n)):
  match k:
    case 0n:
      match n:
        case 0n:
          {==}
        case 1n+p:
          L.word_to_nat_lt(1n+p, w)
    case 1n+p:
      match w:
        case WCon{x, t}:
          high_bound(p, n, t)

def hi_bound(+v: U32) -> N.lt(U32.to_nat(U32.shrn(v, 24n)), 256n):
  %Equal.sym(Nat, U32.to_nat(U32.shrn(v, 24n)), Field.high(32n, 24n, Field.word(v)), Field.shrn_high(24n, v)) : N.lt(_, 256n)
  high_bound(24n, 8n, Field.word(v))

def combine(+a: U32, +b: U32, +c: U32, +d: U32) -> U32:
  U32.xor(U32.xor(U32.xor(a, b), c), d)

def combine_assoc(+a: U32, +b: U32, +c: U32, +d: U32) -> {combine(a, b, c, d) == U32.xor(a, U32.xor(b, U32.xor(c, d))) : U32}:
  %GF.xor_assoc(a, b, U32.xor(c, d)) : {combine(a, b, c, d) == _ : U32}
  GF.xor_assoc(U32.xor(a, b), c, d)

def lanes(+n: Nat, +v: U32) -> U32:
  combine(GF.advance(32n+n, Chunk.octet(v)), GF.advance(24n+n, Chunk.octet(U32.shrn(v, 8n))),
    GF.advance(16n+n, Chunk.octet(U32.shrn(v, 16n))), GF.advance(8n+n, U32.shrn(v, 24n)))

def lanes_poly(+n: Nat, +v: U32) -> {GF.advance(32n+n, v) == lanes(n, v) : U32}:
  +v1 = U32.shrn(v, 8n)
  +v2 = U32.shrn(v, 16n)
  +v3 = U32.shrn(v, 24n)
  +a = GF.advance(32n+n, Chunk.octet(v))
  +b = GF.advance(24n+n, Chunk.octet(v1))
  +c = GF.advance(16n+n, Chunk.octet(v2))
  +d = GF.advance(8n+n, v3)
  %Equal.sym(U32, GF.advance(32n+n, v), U32.xor(a, GF.advance(24n+n, v1)), Chunk.split(24n+n, v)) : {_ == combine(a, b, c, d) : U32}
  %Equal.sym(U32, GF.advance(24n+n, v1), U32.xor(b, GF.advance(16n+n, v2)), Chunk.split(16n+n, v1)) : {U32.xor(a, _) == combine(a, b, c, d) : U32}
  %Equal.sym(U32, GF.advance(16n+n, v2), U32.xor(c, d), Chunk.split(8n+n, v2)) : {U32.xor(a, U32.xor(b, _)) == combine(a, b, c, d) : U32}
  Equal.sym(U32, combine(a, b, c, d), U32.xor(a, U32.xor(b, U32.xor(c, d))), combine_assoc(a, b, c, d))

def tables(~t0: @+i:U32 -> U32, ~t1: @+i:U32 -> U32, ~t2: @+i:U32 -> U32, ~t3: @+i:U32 -> U32, +v: U32) -> U32:
  combine(t0(Chunk.octet(v)), t1(Chunk.octet(U32.shrn(v, 8n))), t2(Chunk.octet(U32.shrn(v, 16n))), t3(U32.shrn(v, 24n)))

def tables_poly(~t0: @+i:U32 -> U32, ~t1: @+i:U32 -> U32, ~t2: @+i:U32 -> U32, ~t3: @+i:U32 -> U32, ~n: Nat, +v: U32,
    a: {Hub.table(~Tbl.entry(~t0, ~32n+n), 256n, 0n) == True{} : Bool}, b: {Hub.table(~Tbl.entry(~t1, ~24n+n), 256n, 0n) == True{} : Bool},
    c: {Hub.table(~Tbl.entry(~t2, ~16n+n), 256n, 0n) == True{} : Bool}, d: {Hub.table(~Tbl.entry(~t3, ~8n+n), 256n, 0n) == True{} : Bool}) ->
    {tables(~t0, ~t1, ~t2, ~t3, v) == GF.advance(32n+n, v) : U32}:
  +v1 = U32.shrn(v, 8n)
  +v2 = U32.shrn(v, 16n)
  +v3 = U32.shrn(v, 24n)
  +x = t0(Chunk.octet(v))
  +y = t1(Chunk.octet(v1))
  +z = t2(Chunk.octet(v2))
  +w = t3(v3)
  %Equal.sym(U32, GF.advance(32n+n, v), lanes(n, v), lanes_poly(n, v)) : {combine(x, y, z, w) == _ : U32}
  %Chunk.table_byte(~t0, ~32n+n, v, a) : {combine(x, y, z, w) == combine(_, GF.advance(24n+n, Chunk.octet(v1)), GF.advance(16n+n, Chunk.octet(v2)), GF.advance(8n+n, v3)) : U32}
  %Chunk.table_byte(~t1, ~24n+n, v1, b) : {combine(x, y, z, w) == combine(x, _, GF.advance(16n+n, Chunk.octet(v2)), GF.advance(8n+n, v3)) : U32}
  %Chunk.table_byte(~t2, ~16n+n, v2, c) : {combine(x, y, z, w) == combine(x, y, _, GF.advance(8n+n, v3)) : U32}
  %Tbl.at(~t3, ~8n+n, v3, hi_bound(v), d) : {combine(x, y, z, w) == combine(x, y, z, _) : U32}
  {==}

def word(+h: U32, +w: U32) -> {Hash.crc.word(h, w) == GF.advance(32n, U32.xor(h, w)) : U32}:
  tables_poly(~Hash.crc.tab3, ~Hash.crc.tab2, ~Hash.crc.tab1, ~Hash.crc.tab, ~0n, U32.xor(h, w), Tbl.tab3(), Tbl.tab2(), Tbl.tab1(), Tbl.tab0())

def xor_zero(+v: U32) -> {U32.xor(v, 0) == v : U32}:
  match v:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.xor(32n, w, Word.zero(32n)), w, GF.xor_zero(32n, w))

def tail(+h: U32, +w: U32) -> U32:
  Hash.tail(~U32, ~Hash.crc.byte, 4n, w, h)

def tail_poly(+h: U32, +w: U32) -> {GF.advance(32n, U32.xor(h, w)) == tail(h, w) : U32}:
  %Equal.sym(U32, GF.advance(32n, U32.xor(h, w)), U32.xor(tail(h, w), U32.shrn(w, 32n)), Chunk.tail(4n, h, w)) : {_ == tail(h, w) : U32}
  %Equal.sym(U32, U32.shrn(w, 32n), 0, Field.shrn_shrn_zero(0n, 32n, w, {==})) : {U32.xor(tail(h, w), _) == tail(h, w) : U32}
  xor_zero(tail(h, w))

def word_tail(+h: U32, +w: U32) -> {Hash.crc.word(h, w) == tail(h, w) : U32}:
  %Equal.sym(U32, Hash.crc.word(h, w), GF.advance(32n, U32.xor(h, w)), word(h, w)) : {_ == tail(h, w) : U32}
  tail_poly(h, w)

def mid(+v: U32) -> U32:
  tables(~Hash.crc.tab7, ~Hash.crc.tab6, ~Hash.crc.tab5, ~Hash.crc.tab4, v)

def mid_poly(+v: U32) -> {mid(v) == GF.advance(64n, v) : U32}:
  tables_poly(~Hash.crc.tab7, ~Hash.crc.tab6, ~Hash.crc.tab5, ~Hash.crc.tab4, ~32n, v, Tbl.tab7(), Tbl.tab6(), Tbl.tab5(), Tbl.tab4())

def lane_poly(+h: U32, +lo: U32, +hi: U32) ->
    {Hash.crc.lane(h, Hash.W64{hi, lo}) == GF.advance(32n, U32.xor(GF.advance(32n, U32.xor(h, lo)), hi)) : U32}:
  +x = U32.xor(h, lo)
  +r = tables(~Hash.crc.tab3, ~Hash.crc.tab2, ~Hash.crc.tab1, ~Hash.crc.tab, hi)
  +a = GF.advance(32n, x)
  +b = GF.advance(32n, hi)
  %Equal.sym(U32, mid(x), GF.advance(64n, x), mid_poly(x)) : {U32.xor(_, r) == GF.advance(32n, U32.xor(a, hi)) : U32}
  %Equal.sym(U32, r, b, tables_poly(~Hash.crc.tab3, ~Hash.crc.tab2, ~Hash.crc.tab1, ~Hash.crc.tab, ~0n, hi, Tbl.tab3(), Tbl.tab2(), Tbl.tab1(), Tbl.tab0())) : {U32.xor(GF.advance(64n, x), _) == GF.advance(32n, U32.xor(a, hi)) : U32}
  Equal.sym(U32, GF.advance(32n, U32.xor(a, hi)), U32.xor(GF.advance(32n, a), b), GF.linear(32n, a, hi))

def lane_tail(+h: U32, +lo: U32, +hi: U32) ->
    {Hash.crc.lane(h, Hash.W64{hi, lo}) == tail(tail(h, lo), hi) : U32}:
  +a = GF.advance(32n, U32.xor(h, lo))
  +b = GF.advance(32n, U32.xor(a, hi))
  %Equal.sym(U32, Hash.crc.lane(h, Hash.W64{hi, lo}), b, lane_poly(h, lo, hi)) : {_ == tail(tail(h, lo), hi) : U32}
  %Equal.sym(U32, a, tail(h, lo), tail_poly(h, lo)) : {GF.advance(32n, U32.xor(_, hi)) == tail(tail(h, lo), hi) : U32}
  tail_poly(tail(h, lo), hi)

def upper(+v: U32) -> U32:
  tables(~(+i => Hash.crc.tab11(i)), ~(+i => Hash.crc.tab10(i)), ~(+i => Hash.crc.tab9(i)), ~(+i => Hash.crc.tab8(i)), v)

def upper_poly(+v: U32) -> {upper(v) == GF.advance(96n, v) : U32}:
  tables_poly(~(+i => Hash.crc.tab11(i)), ~(+i => Hash.crc.tab10(i)), ~(+i => Hash.crc.tab9(i)), ~(+i => Hash.crc.tab8(i)), ~64n, v, Tbl.tab11(), Tbl.tab10(), Tbl.tab9(), Tbl.tab8())

def top(+v: U32) -> U32:
  tables(~(+i => Hash.crc.tab15(i)), ~(+i => Hash.crc.tab14(i)), ~(+i => Hash.crc.tab13(i)), ~(+i => Hash.crc.tab12(i)), v)

def top_poly(+v: U32) -> {top(v) == GF.advance(128n, v) : U32}:
  tables_poly(~(+i => Hash.crc.tab15(i)), ~(+i => Hash.crc.tab14(i)), ~(+i => Hash.crc.tab13(i)), ~(+i => Hash.crc.tab12(i)), ~96n, v, Tbl.tab15(), Tbl.tab14(), Tbl.tab13(), Tbl.tab12())

def mix(+h: U32, +w: U32) -> U32:
  GF.advance(32n, U32.xor(h, w))

def mix_pair(+a: U32, +b: U32, +c: U32, +d: U32) ->
    {mix(mix(mix(GF.advance(32n, a), b), c), d) ==
      U32.xor(U32.xor(GF.advance(128n, a), GF.advance(96n, b)), U32.xor(GF.advance(64n, c), GF.advance(32n, d))) : U32}:
  +ab = mix(GF.advance(32n, a), b)
  +abc = mix(ab, c)
  +aa = GF.advance(128n, a)
  +bb = GF.advance(96n, b)
  +cc = GF.advance(64n, c)
  +dd = GF.advance(32n, d)
  +sum = U32.xor(U32.xor(aa, bb), U32.xor(cc, dd))
  %Equal.sym(U32, mix(abc, d), U32.xor(GF.advance(32n, abc), dd), GF.linear(32n, abc, d)) : {_ == sum : U32}
  %Equal.sym(U32, GF.advance(32n, abc), U32.xor(GF.advance(64n, ab), cc), GF.linear(64n, ab, c)) : {U32.xor(_, dd) == sum : U32}
  %Equal.sym(U32, GF.advance(64n, ab), U32.xor(aa, bb), GF.linear(96n, GF.advance(32n, a), b)) : {U32.xor(U32.xor(_, cc), dd) == sum : U32}
  GF.xor_assoc(U32.xor(aa, bb), cc, dd)

def block_poly(+h: U32, +a: U32, +b: U32, +c: U32, +d: U32) ->
    {Hash.crc.block(h, Hash.W64{b, a}, Hash.W64{d, c}) == mix(mix(mix(mix(h, a), b), c), d) : U32}:
  +x = U32.xor(h, a)
  +q = upper(b)
  +r = mid(c)
  +s = tables(~Hash.crc.tab3, ~Hash.crc.tab2, ~Hash.crc.tab1, ~Hash.crc.tab, d)
  +fin = mix(mix(mix(mix(h, a), b), c), d)
  %Equal.sym(U32, top(x), GF.advance(128n, x), top_poly(x)) : {U32.xor(U32.xor(_, q), U32.xor(r, s)) == fin : U32}
  %Equal.sym(U32, q, GF.advance(96n, b), upper_poly(b)) : {U32.xor(U32.xor(GF.advance(128n, x), _), U32.xor(r, s)) == fin : U32}
  %Equal.sym(U32, r, GF.advance(64n, c), mid_poly(c)) : {U32.xor(U32.xor(GF.advance(128n, x), GF.advance(96n, b)), U32.xor(_, s)) == fin : U32}
  %Equal.sym(U32, s, GF.advance(32n, d), tables_poly(~Hash.crc.tab3, ~Hash.crc.tab2, ~Hash.crc.tab1, ~Hash.crc.tab, ~0n, d, Tbl.tab3(), Tbl.tab2(), Tbl.tab1(), Tbl.tab0())) :
    {U32.xor(U32.xor(GF.advance(128n, x), GF.advance(96n, b)), U32.xor(GF.advance(64n, c), _)) == fin : U32}
  Equal.sym(U32, fin, U32.xor(U32.xor(GF.advance(128n, x), GF.advance(96n, b)), U32.xor(GF.advance(64n, c), GF.advance(32n, d))), mix_pair(x, b, c, d))

def block_tail(+h: U32, +a: U32, +b: U32, +c: U32, +d: U32) ->
    {Hash.crc.block(h, Hash.W64{b, a}, Hash.W64{d, c}) == tail(tail(tail(tail(h, a), b), c), d) : U32}:
  +ha = tail(h, a)
  +hb = tail(ha, b)
  +hc = tail(hb, c)
  +hd = tail(hc, d)
  %Equal.sym(U32, Hash.crc.block(h, Hash.W64{b, a}, Hash.W64{d, c}), mix(mix(mix(mix(h, a), b), c), d), block_poly(h, a, b, c, d)) : {_ == hd : U32}
  %Equal.sym(U32, mix(h, a), ha, tail_poly(h, a)) : {mix(mix(mix(_, b), c), d) == hd : U32}
  %Equal.sym(U32, mix(ha, b), hb, tail_poly(ha, b)) : {mix(mix(_, c), d) == hd : U32}
  %Equal.sym(U32, mix(hb, c), hc, tail_poly(hb, c)) : {mix(_, d) == hd : U32}
  tail_poly(hc, d)
