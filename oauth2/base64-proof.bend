import Base
import ./pure.bend as O
import ./LAWS.bend as Laws
import ./state-proof.bend as State
import ../bits/field-proof.bend as Field
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def and.right(a: Bool, b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      State.false_elim({b == True{} : Bool}, e)

def digit.ok(pad: Bool, +c: U32) -> Bool:
  match pad:
    case True{}:
      True{}
    case False{}:
      Laws.url_digit(O.b64url.code(c))

def valid(+c: U32) -> Bool:
  digit.ok(U32.is_eq(c, 61), c)

def sextet(+i: Nat) -> Bool:
  valid(Bytes.b64.char(U32.from_nat(i)))

def table(n: Nat, +off: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(sextet(off), table(p, 1n+off))

# Only the six-bit lookup table is finite; the encoder theorem is over arbitrary bytes.
def table.at(n: Nat, i: Nat, +off: Nat, h: MNat.lt(i, n), e: {table(n, off) == True{} : Bool}) ->
    {sextet(Nat.add(off, i)) == True{} : Bool}:
  match n i:
    case 0n j:
      Empty.absurd({sextet(Nat.add(off, j)) == True{} : Bool}, MNat.lt_zero(j)(h))
    case 1n+ +p 0n:
      %Equal.sym(Nat, Nat.add(off, 0n), off, MNat.add_zero(off)) : {sextet(_) == True{} : Bool}
      State.and_left(sextet(off), table(p, 1n+off), e)
    case 1n+ +p 1n+ +j:
      %Equal.sym(Nat, Nat.add(off, 1n+j), 1n+Nat.add(off, j), MNat.add_succ(off, j)) : {sextet(_) == True{} : Bool}
      table.at(p, j, 1n+off, h, and.right(sextet(off), table(p, 1n+off), e))

def sextet.at(+v: U32) -> {valid(Bytes.b64.char(U32.and(v, 63))) == True{} : Bool}:
  +i = U32.and(v, 63)
  +n = U32.to_nat(i)
  %Lemmas.u32_from_to_nat(i) : {valid(Bytes.b64.char(_)) == True{} : Bool}
  table.at(64n, n, 0n,
    (%Equal.sym(Nat, n, Nat.mod(U32.to_nat(v), 64n), Field.mask_mod(v, 6, {==})) : MNat.lt(_, 64n)
     MNat.mod_lt(U32.to_nat(v), 63n)), {==})

def push(pad: Bool, +c: U32, +t: String, hc: {digit.ok(pad, c) == True{} : Bool}, ht: {Laws.url_alphabet(t) == True{} : Bool}) ->
    {Laws.url_alphabet(O.b64url.push(pad, c, t)) == True{} : Bool}:
  match pad:
    case True{}:
      ht
    case False{}:
      %Equal.sym(Bool, Laws.url_digit(O.b64url.code(c)), True{}, hc) : {Bool.and(_, Laws.url_alphabet(t)) == True{} : Bool}
      ht

def prepend(ch: Char, +t: String, h: {valid(Char.to_u32(ch)) == True{} : Bool}, ht: {Laws.url_alphabet(O.b64url.go(t)) == True{} : Bool}) ->
    {Laws.url_alphabet(O.b64url.go(SCon{ch, t})) == True{} : Bool}:
  Chr{+c} = ch
  push(U32.is_eq(c, 61), c, O.b64url.go(t), h, ht)

def at(+v: U32, +shift: Nat, +t: String, ht: {Laws.url_alphabet(O.b64url.go(t)) == True{} : Bool}) ->
    {Laws.url_alphabet(O.b64url.go(SCon{Bytes.b64.at(v, shift), t})) == True{} : Bool}:
  prepend(Bytes.b64.at(v, shift), t, sextet.at(U32.shrn(v, shift)), ht)

def groups(n: Nat, r: Array<U32> & U32, +i: U32, +acc: String, h: {Laws.url_alphabet(O.b64url.go(acc)) == True{} : Bool}) ->
    {Laws.url_alphabet(O.b64url.go(Bytes.b64.go(n, r, i, acc))) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+p:
      (a, +v) = r
      +j = (i - 3 : U32)
      +s1 : String = SCon{Bytes.b64.at(v, 0n), acc}
      +s2 : String = SCon{Bytes.b64.at(v, 6n), s1}
      +s3 : String = SCon{Bytes.b64.at(v, 12n), s2}
      groups(p, Bytes.uint.go(3n, Bytes.peek(a, j), j, True{}, 0), j, SCon{Bytes.b64.at(v, 18n), s3},
        at(v, 18n, s3, at(v, 12n, s2, at(v, 6n, s1, at(v, 0n, acc, h)))))

def select(take: Bool, +a: String, +b: String, ha: {Laws.url_alphabet(O.b64url.go(a)) == True{} : Bool}, hb: {Laws.url_alphabet(O.b64url.go(b)) == True{} : Bool}) ->
    {Laws.url_alphabet(O.b64url.go(Bool.pick(String, take, a, b))) == True{} : Bool}:
  match take:
    case True{}:
      ha
    case False{}:
      hb

def ending(zero: Bool, +one: Bool, +v: U32) ->
    {Laws.url_alphabet(O.b64url.go(Bool.pick(String, zero, "", Bool.pick(String, one,
      SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), "=="}},
      SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), "="}}})))) == True{} : Bool}:
  +s : String = SCon{Bytes.b64.at(v, 12n), "=="}
  +p1 : String = SCon{Bytes.b64.at(v, 6n), "="}
  +p2 : String = SCon{Bytes.b64.at(v, 12n), p1}
  +a : String = SCon{Bytes.b64.at(v, 18n), s}
  +b : String = SCon{Bytes.b64.at(v, 18n), p2}
  select(zero, "", Bool.pick(String, one, a, b), {==},
    select(one, a, b, at(v, 18n, s, at(v, 12n, "==", {==})), at(v, 18n, p2, at(v, 12n, p1, at(v, 6n, "=", {==})))))

def tail(+rem: U32, +t: U32, +q: U32, r: Array<U32> & U32) ->
    {Laws.url_alphabet(O.b64url.go(Bytes.b64.tail(rem, t, q, r))) == True{} : Bool}:
  (a, +v0) = r
  +v = U32.shln(v0, U32.to_nat(((3 - rem) * 8 : U32)))
  +j = (t - 3 : U32)
  +end = Bool.pick(String, U32.is_eq(rem, 0), "", Bool.pick(String, U32.is_eq(rem, 1),
    SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), "=="}},
    SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), "="}}}))
  groups(U32.to_nat(q), Bytes.uint.go(3n, Bytes.peek(a, j), j, True{}, 0), j, end, ending(U32.is_eq(rem, 0), U32.is_eq(rem, 1), v))

def alphabet(body: Bytes.Bytes) -> {Laws.url_alphabet(O.b64url(body)) == True{} : Bool}:
  Bytes.Bytes{+len, buf} = body
  +q = (len / 3 : U32)
  +t = (q * 3 : U32)
  +rem = (len - t : U32)
  tail(rem, t, q, Bytes.uint.go(U32.to_nat(rem), Bytes.peek(buf, t), t, True{}, 0))
