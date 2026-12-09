import Base
import ./crc-linear-proof.bend as GF
import ./crc-table-proof.bend as Tbl
import ../bits/field-proof.bend as Field
import ../bytes/hub-proof.bend as Hub
import bend-kit-hash@0.3.2.4/hash.bend as Hash
import bend-mathlib@0.8.0.0/nat.bend as N

def octet(+v: U32) -> U32:
  U32.and(v, 255)

def octet_bound(+v: U32) -> N.lt(U32.to_nat(octet(v)), 256n):
  %Equal.sym(Nat, U32.to_nat(octet(v)), Nat.mod(U32.to_nat(v), 256n), Field.mask_mod(v, 8, {==})) : N.lt(_, 256n)
  N.mod_lt(U32.to_nat(v), 255n)

def table_byte(~tab: @+i:U32 -> U32, ~bits: Nat, +v: U32, cert: {Hub.table(~Tbl.entry(~tab, ~bits), 256n, 0n) == True{} : Bool}) ->
    {tab(octet(v)) == GF.advance(bits, octet(v)) : U32}:
  Tbl.at(~tab, ~bits, octet(v), octet_bound(v), cert)

def split_word(+v: U32) -> {U32.xor(octet(v), GF.clear8(v)) == v : U32}:
  match v:
    case U32{+w}:
      %Equal.sym(U32, octet(U32{w}), U32{Field.low(32n, 8n, w)}, Field.and_mask_word(U32{w}, 8)) : {U32.xor(_, GF.clear8(U32{w})) == U32{w} : U32}
      Equal.cong(Word(32n), U32, t => U32{t}, Word.xor(32n, Field.low(32n, 8n, w), Field.clear_low(32n, 8n, w)), w, GF.low_clear(32n, 8n, w))

# Peel one lane of a word into its contribution plus the remaining lanes.
def split(+n: Nat, +v: U32) ->
    {GF.advance(8n+n, v) == U32.xor(GF.advance(8n+n, octet(v)), GF.advance(n, U32.shrn(v, 8n))) : U32}:
  +l = octet(v)
  +r = GF.clear8(v)
  %split_word(v) : {GF.advance(8n+n, _) == U32.xor(GF.advance(8n+n, l), GF.advance(n, U32.shrn(v, 8n))) : U32}
  %Equal.sym(U32, GF.advance(8n+n, U32.xor(l, r)), U32.xor(GF.advance(8n+n, l), GF.advance(8n+n, r)), GF.linear(8n+n, l, r)) :
    {_ == U32.xor(GF.advance(8n+n, l), GF.advance(n, U32.shrn(v, 8n))) : U32}
  %GF.advance_clear8(v) : {U32.xor(GF.advance(8n+n, l), GF.advance(8n+n, r)) == U32.xor(GF.advance(8n+n, l), GF.advance(n, _)) : U32}
  {==}

def byte(+h: U32, +w: U32) -> {GF.advance(8n, U32.xor(h, w)) == U32.xor(Hash.crc.byte(h, w), U32.shrn(w, 8n)) : U32}:
  +x = U32.xor(h, w)
  +l = octet(x)
  +r = U32.shrn(x, 8n)
  +u = U32.shrn(h, 8n)
  +v = U32.shrn(w, 8n)
  %Equal.sym(U32, GF.advance(8n, x), U32.xor(GF.advance(8n, l), r), split(0n, x)) : {_ == U32.xor(Hash.crc.byte(h, w), v) : U32}
  %Equal.sym(U32, r, U32.xor(u, v), GF.shrn_xor(8n, h, w)) : {U32.xor(GF.advance(8n, l), _) == U32.xor(Hash.crc.byte(h, w), v) : U32}
  %table_byte(~Hash.crc.tab, ~8n, x, Tbl.tab0()) : {U32.xor(_, U32.xor(u, v)) == U32.xor(Hash.crc.byte(h, w), v) : U32}
  Equal.sym(U32, U32.xor(U32.xor(Hash.crc.tab(l), u), v), U32.xor(Hash.crc.tab(l), U32.xor(u, v)), GF.xor_assoc(Hash.crc.tab(l), u, v))

def low_xor_low(n: Nat, +k: Nat, +a: Word(n), +b: Word(n)) ->
    {Field.low(n, k, Word.xor(n, a, Field.low(n, k, b))) == Field.low(n, k, Word.xor(n, a, b)) : Word(n)}:
  match n k:
    case 0n _:
      {==}
    case 1n+ +p 0n:
      {==}
    case 1n+ +p 1n+ +q:
      match a b:
        case WCon{x, +xs} WCon{y, +ys}:
          +l = Field.low(p, q, Word.xor(p, xs, Field.low(p, q, ys)))
          %low_xor_low(p, q, xs, ys) : {WCon{Bool.xor(x, y), l} == WCon{Bool.xor(x, y), _} : Word(1n+p)}
          {==}

def mask_xor(+a: U32, +b: U32) -> {octet(U32.xor(a, octet(b))) == octet(U32.xor(a, b)) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      +a0 : U32 = U32{x}
      +b0 : U32 = U32{y}
      +l : U32 = U32{Field.low(32n, 8n, y)}
      %Equal.sym(U32, octet(b0), l, Field.and_mask_word(b0, 8)) : {octet(U32.xor(a0, _)) == octet(U32.xor(a0, b0)) : U32}
      +left = Word.xor(32n, x, Field.low(32n, 8n, y))
      +right = Word.xor(32n, x, y)
      %Equal.sym(U32, octet(U32{left}), U32{Field.low(32n, 8n, left)}, Field.and_mask_word(U32{left}, 8)) : {_ == octet(U32{right}) : U32}
      %Equal.sym(U32, octet(U32{right}), U32{Field.low(32n, 8n, right)}, Field.and_mask_word(U32{right}, 8)) : {U32{Field.low(32n, 8n, left)} == _ : U32}
      Equal.cong(Word(32n), U32, v => U32{v}, Field.low(32n, 8n, left), Field.low(32n, 8n, right), low_xor_low(32n, 8n, x, y))

def byte_mask(+h: U32, +w: U32) -> {Hash.crc.byte(h, octet(w)) == Hash.crc.byte(h, w) : U32}:
  %mask_xor(h, w) : {Hash.crc.byte(h, octet(w)) == U32.xor(Hash.crc.tab(_), U32.shrn(h, 8n)) : U32}
  {==}

def shrn_add(n: Nat, +m: Nat, +v: U32) -> {U32.shrn(U32.shrn(v, n), m) == U32.shrn(v, Nat.add(n, m)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      %Equal.sym(U32, U32.shrn(v, 1n+p), U32.shrn(U32.shr(v), p), Field.shrn_step(p, v)) :
        {U32.shrn(_, m) == U32.shrn(v, 1n+Nat.add(p, m)) : U32}
      %Equal.sym(U32, U32.shrn(v, 1n+Nat.add(p, m)), U32.shrn(U32.shr(v), Nat.add(p, m)), Field.shrn_step(Nat.add(p, m), v)) :
        {U32.shrn(U32.shrn(U32.shr(v), p), m) == _ : U32}
      shrn_add(p, m, U32.shr(v))

def tail(n: Nat, +h: U32, +w: U32) ->
    {GF.advance(Nat.mul(n, 8n), U32.xor(h, w)) ==
      U32.xor(Hash.tail(~U32, ~Hash.crc.byte, n, w, h), U32.shrn(w, Nat.mul(n, 8n))) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      +bits = Nat.mul(p, 8n)
      +s = U32.shrn(w, 8n)
      +b = Hash.crc.byte(h, octet(w))
      %Equal.sym(U32, GF.advance(8n, U32.xor(h, w)), U32.xor(b, s), (
          %Equal.sym(U32, b, Hash.crc.byte(h, w), byte_mask(h, w)) : {GF.advance(8n, U32.xor(h, w)) == U32.xor(_, s) : U32}
          byte(h, w))) :
        {GF.advance(bits, _) == U32.xor(Hash.tail(~U32, ~Hash.crc.byte, p, s, b), U32.shrn(w, 8n+bits)) : U32}
      %shrn_add(8n, bits, w) : {GF.advance(bits, U32.xor(b, s)) == U32.xor(Hash.tail(~U32, ~Hash.crc.byte, p, s, b), _) : U32}
      tail(p, b, s)
