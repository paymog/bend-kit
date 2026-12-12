import Base
import ./archive.bend as Z
import ./header-array-proof.bend as A
import ./header-entry-proof.bend as E
import ../lemmas/array.bend as Tree
import ../bits/field-proof.bend as F
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Low(+k: Nat, +v: U32) -> Data:
  {F.low(32n, k, F.word(v)) == F.word(v) : Word(32n)}

def byte(+v: U32) -> Low(8n, B.b8(v)):
  %Equal.sym(U32, B.b8(v), U32{F.low(32n, 8n, F.word(v))}, F.and_mask_word(v, 8)) : Low(8n, _)
  F.low_idem(32n, 8n, F.word(v))

def BytesOnly(+xs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+h, +t}: +Sigma<Low(8n, h), _ => BytesOnly(t)>

def take_bytes(n: Nat, +t: Tree.Tree<U32>, +p: U32, +xs: List<&2, U32>, ok: BytesOnly(xs)) -> BytesOnly(A.take(n, t, p, xs)):
  match n:
    case 0n: ok
    case 1n+q:
      +v = A.peek(t, p)
      take_bytes(q, t, U32.sub(p, 1), Con{v, xs}, (byte(U32.shrn(Tree.read(U32, t, U32.shrn(p, 2n)), B.shift(p))), ok))

def grabbed(+t: Tree.Tree<U32>, +p: U32, +n: U32) -> BytesOnly(E.at(t, p, n)):
  take_bytes(U32.to_nat(n), t, U32.sub(U32.add(p, n), 1), Nil{}, Unit{})

def pick(b: Bool, +x: U32, +y: U32, a: Low(8n, x), c: Low(8n, y)) -> Low(8n, Bool.pick(U32, b, x, y)):
  match b:
    case True{}: a
    case False{}: c

def octet(+xs: List<&2, U32>, +i: U32, ok: BytesOnly(xs)) -> Low(8n, Z.at(xs, i)):
  match xs:
    case Nil{}: {==}
    case Con{+x, +t}:
      (b, more) = ok
      pick(U32.is_zero(i), x, Z.at(t, U32.sub(i, 1)), b, octet(t, U32.sub(i, 1), more))

def upper(+x: U32, h: Low(8n, x)) -> Low(16n, U32.shln(x, 8n)):
  %Equal.sym(U32, U32.shln(x, 8n), U32{F.wshl(8n, 32n, F.word(x))}, F.shln_word(8n, x)) : Low(16n, _)
  %Equal.sym(Word(32n), F.low(32n, 16n, F.wshl(8n, 32n, F.word(x))), F.wshl(8n, 32n, F.low(32n, 8n, F.word(x))), F.low_wshl(8n, 32n, 8n, F.word(x))) :
    {_ == F.wshl(8n, 32n, F.word(x)) : Word(32n)}
  Equal.cong(Word(32n), Word(32n), w => F.wshl(8n, 32n, w), F.low(32n, 8n, F.word(x)), F.word(x), h)

def or_small(+x: U32, +y: U32, a: Low(16n, x), b: Low(16n, y)) -> Low(16n, U32.or(x, y)):
  match x y:
    case U32{+u} U32{+v}:
      %Equal.sym(Word(32n), F.low(32n, 16n, Word.or(32n, u, v)), Word.or(32n, F.low(32n, 16n, u), F.low(32n, 16n, v)), F.low_or(32n, 16n, u, v)) :
        {_ == Word.or(32n, u, v) : Word(32n)}
      %Equal.sym(Word(32n), F.low(32n, 16n, u), u, a) : {Word.or(32n, _, F.low(32n, 16n, v)) == Word.or(32n, u, v) : Word(32n)}
      Equal.cong(Word(32n), Word(32n), w => Word.or(32n, u, w), F.low(32n, 16n, v), v, b)

def narrow16(+xs: List<&2, U32>, +o: U32, +ok: BytesOnly(xs)) -> Low(16n, Z.u16(xs, o)):
  +lo = Z.at(xs, o)
  +j = U32.add(o, 1)
  +hi = Z.at(xs, j)
  or_small(lo, U32.shln(hi, 8n), F.prefix_grow(32n, 8n, 16n, F.word(lo), {==}, octet(xs, o, ok)), upper(hi, octet(xs, j, ok)))

def low_bound(+k: Nat, +v: U32, e: Low(k, v)) -> N.lt(U32.to_nat(v), L.pow2(k)):
  match v:
    case U32{+w}:
      %e : N.lt(Word.to_nat(32n, _), L.pow2(k))
      F.low_lt(32n, k, w)

def u16_bound(+xs: List<&2, U32>, +o: U32, ok: BytesOnly(xs)) -> N.lt(U32.to_nat(Z.u16(xs, o)), L.pow2(16n)):
  low_bound(16n, Z.u16(xs, o), narrow16(xs, o, ok))

def sum_lt(+x: Nat, +y: Nat, +p: Nat, +q: Nat, a: N.lt(x, p), b: N.lt(y, q)) -> N.lt(Nat.add(x, y), Nat.add(p, q)):
  N.lt_trans(Nat.add(x, y), Nat.add(p, y), Nat.add(p, q), N.add_lt_add_right(x, p, y, a), N.add_lt_add_left(y, q, p, b))

def double_bound(+n: Nat, +x: Nat, +y: Nat, a: N.lt(x, L.pow2(n)), b: N.lt(y, L.pow2(n))) -> N.lt(Nat.add(x, y), L.pow2(1n+n)):
  %Equal.sym(Nat, Nat.double(L.pow2(n)), Nat.add(L.pow2(n), L.pow2(n)), N.double_eq_add(L.pow2(n))) : N.lt(Nat.add(x, y), _)
  sum_lt(x, y, L.pow2(n), L.pow2(n), a, b)

def rest(+h: List<&2, U32>) -> U32:
  (Z.u16(h, 28) + Z.u16(h, 30) + Z.u16(h, 32) : U32)

def rest_nat(+h: List<&2, U32>, +ok: BytesOnly(h)) ->
    {U32.to_nat(rest(h)) == Nat.add(Nat.add(U32.to_nat(Z.u16(h, 28)), U32.to_nat(Z.u16(h, 30))), U32.to_nat(Z.u16(h, 32))) : Nat}:
  +a = Z.u16(h, 28)
  +b = Z.u16(h, 30)
  +c = Z.u16(h, 32)
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +z = U32.to_nat(c)
  +f = Nat.add(x, y)
  +ha = u16_bound(h, 28, ok)
  +hb = u16_bound(h, 30, ok)
  +hc = u16_bound(h, 32, ok)
  +ab = double_bound(16n, x, y, ha, hb)
  +e = L.u32_add_nat(a, b, N.lt_trans(f, L.pow2(17n), L.pow2(32n), ab, F.pow2_lt(17n, 32n, {==})))
  +c17 = N.lt_trans(z, L.pow2(16n), L.pow2(17n), hc, F.pow2_lt(16n, 17n, {==}))
  +bound = N.lt_trans(Nat.add(f, z), L.pow2(18n), L.pow2(32n), double_bound(17n, f, z, ab, c17), F.pow2_lt(18n, 32n, {==}))
  +fit : N.lt(Nat.add(U32.to_nat(U32.add(a, b)), z), L.pow2(32n)) = (
    %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), f, e) : N.lt(Nat.add(_, z), L.pow2(32n))
    bound)
  Equal.trans(Nat, U32.to_nat(rest(h)), Nat.add(U32.to_nat(U32.add(a, b)), z), Nat.add(f, z), L.u32_add_nat(U32.add(a, b), c, fit),
    Equal.cong(Nat, Nat, n => Nat.add(n, z), U32.to_nat(U32.add(a, b)), f, e))

def name_le_rest(+h: List<&2, U32>, ok: BytesOnly(h)) -> N.le(U32.to_nat(Z.u16(h, 28)), U32.to_nat(rest(h))):
  +a = U32.to_nat(Z.u16(h, 28))
  +b = U32.to_nat(Z.u16(h, 30))
  +c = U32.to_nat(Z.u16(h, 32))
  %Equal.sym(Nat, U32.to_nat(rest(h)), Nat.add(Nat.add(a, b), c), rest_nat(h, ok)) : N.le(a, _)
  N.le_trans(a, Nat.add(a, b), Nat.add(Nat.add(a, b), c), N.le_add_right(a, b), N.le_add_right(Nat.add(a, b), c))
