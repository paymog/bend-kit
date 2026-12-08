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

def sextet(i: Nat) -> Bool:
  valid(Bytes.b64.char(U32.from_nat(i)))

def table(~f: Nat -> Bool, n: Nat, +off: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(f(off), table(~f, p, 1n+off))

# Only the six-bit lookup table is finite; the encoder theorems are over arbitrary bytes.
def table.at(~f: Nat -> Bool, n: Nat, i: Nat, +off: Nat, h: MNat.lt(i, n), e: {table(~f, n, off) == True{} : Bool}) ->
    {f(Nat.add(off, i)) == True{} : Bool}:
  match n i:
    case 0n j:
      Empty.absurd({f(Nat.add(off, j)) == True{} : Bool}, MNat.lt_zero(j)(h))
    case 1n+ +p 0n:
      %Equal.sym(Nat, Nat.add(off, 0n), off, MNat.add_zero(off)) : {f(_) == True{} : Bool}
      State.and_left(f(off), table(~f, p, 1n+off), e)
    case 1n+ +p 1n+ +j:
      %Equal.sym(Nat, Nat.add(off, 1n+j), 1n+Nat.add(off, j), MNat.add_succ(off, j)) : {f(_) == True{} : Bool}
      table.at(~f, p, j, 1n+off, h, and.right(f(off), table(~f, p, 1n+off), e))

def sextet.lt(+v: U32) -> MNat.lt(U32.to_nat(U32.and(v, 63)), 64n):
  (%Equal.sym(Nat, U32.to_nat(U32.and(v, 63)), Nat.mod(U32.to_nat(v), 64n), Field.mask_mod(v, 6, {==})) : MNat.lt(_, 64n)
   MNat.mod_lt(U32.to_nat(v), 63n))

def sextet.at(+v: U32) -> {valid(Bytes.b64.char(U32.and(v, 63))) == True{} : Bool}:
  +i = U32.and(v, 63)
  %Lemmas.u32_from_to_nat(i) : {valid(Bytes.b64.char(_)) == True{} : Bool}
  table.at(~sextet, 64n, U32.to_nat(i), 0n, sextet.lt(v), {==})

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

# ---- restore inverts b64url on every encoder output

def Back(+s: String) -> Data:
  {s == Laws.restore(O.b64url.go(s)) : String}

def back(+c: U32) -> Bool:
  Bool.and(Bool.not(U32.is_eq(c, 61)), U32.is_eq(Laws.std_digit(O.b64url.code(c)), c))

def back.sextet(i: Nat) -> Bool:
  back(Bytes.b64.char(U32.from_nat(i)))

def back.of(+v: U32) -> {back(Bytes.b64.char(U32.and(v, 63))) == True{} : Bool}:
  +i = U32.and(v, 63)
  %Lemmas.u32_from_to_nat(i) : {back(Bytes.b64.char(_)) == True{} : Bool}
  table.at(~back.sextet, 64n, U32.to_nat(i), 0n, sextet.lt(v), {==})

def not.true(b: Bool, e: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      State.false_elim({True{} == False{} : Bool}, e)
    case False{}:
      {==}

# A data char maps back to itself, so restore undoes b64url one char at a time.
def back.char(+c: U32, +rest: String, +h: {back(c) == True{} : Bool}) ->
    {SCon{Chr{c}, Laws.unurl(O.b64url.go(rest))} == Laws.unurl(O.b64url.go(SCon{Chr{c}, rest})) : String}:
  +ne = Bool.not(U32.is_eq(c, 61))
  +eq = U32.is_eq(Laws.std_digit(O.b64url.code(c)), c)
  %Equal.sym(Bool, U32.is_eq(c, 61), False{}, not.true(U32.is_eq(c, 61), State.and_left(ne, eq, h))) :
    {SCon{Chr{c}, Laws.unurl(O.b64url.go(rest))} == Laws.unurl(O.b64url.push(_, c, O.b64url.go(rest))) : String}
  %State.u32_equal(Laws.std_digit(O.b64url.code(c)), c, and.right(ne, eq, h)) :
    {SCon{Chr{_}, Laws.unurl(O.b64url.go(rest))} == SCon{Chr{Laws.std_digit(O.b64url.code(c))}, Laws.unurl(O.b64url.go(rest))} : String}
  {==}

def back.at(+v: U32, +k: Nat, +rest: String) ->
    {SCon{Bytes.b64.at(v, k), Laws.unurl(O.b64url.go(rest))} == Laws.unurl(O.b64url.go(SCon{Bytes.b64.at(v, k), rest})) : String}:
  back.char(Bytes.b64.char(U32.and(U32.shrn(v, k), 63)), rest, back.of(U32.shrn(v, k)))

def back.quad(+v: U32, +acc: String, h: Back(acc)) ->
    Back(SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), SCon{Bytes.b64.at(v, 0n), acc}}}}):
  +s0 : String = SCon{Bytes.b64.at(v, 0n), acc}
  +s1 : String = SCon{Bytes.b64.at(v, 6n), s0}
  +s2 : String = SCon{Bytes.b64.at(v, 12n), s1}
  +s3 : String = SCon{Bytes.b64.at(v, 18n), s2}
  %back.at(v, 18n, s2) : {s3 == Laws.pad(_) : String}
  %back.at(v, 12n, s1) : {s3 == Laws.pad(SCon{Bytes.b64.at(v, 18n), _}) : String}
  %back.at(v, 6n, s0) : {s3 == Laws.pad(SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), _}}) : String}
  %back.at(v, 0n, acc) : {s3 == Laws.pad(SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), _}}}) : String}
  %h : {s3 == SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), SCon{Bytes.b64.at(v, 0n), _}}}} : String}
  {==}

def back.groups(n: Nat, r: Array<U32> & U32, +i: U32, +acc: String, h: Back(acc)) -> Back(Bytes.b64.go(n, r, i, acc)):
  match n:
    case 0n:
      h
    case 1n+p:
      (a, +v) = r
      +j = (i - 3 : U32)
      back.groups(p, Bytes.uint.go(3n, Bytes.peek(a, j), j, True{}, 0), j,
        SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), SCon{Bytes.b64.at(v, 0n), acc}}}}, back.quad(v, acc, h))

def back.select(take: Bool, +a: String, +b: String, ha: Back(a), hb: Back(b)) -> Back(Bool.pick(String, take, a, b)):
  match take:
    case True{}:
      ha
    case False{}:
      hb

def back.two(+v: U32) -> Back(SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), "=="}}):
  +s1 : String = SCon{Bytes.b64.at(v, 12n), "=="}
  +s2 : String = SCon{Bytes.b64.at(v, 18n), s1}
  %back.at(v, 18n, s1) : {s2 == Laws.pad(_) : String}
  %back.at(v, 12n, "==") : {s2 == Laws.pad(SCon{Bytes.b64.at(v, 18n), _}) : String}
  {==}

def back.three(+v: U32) -> Back(SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), "="}}}):
  +s1 : String = SCon{Bytes.b64.at(v, 6n), "="}
  +s2 : String = SCon{Bytes.b64.at(v, 12n), s1}
  +s3 : String = SCon{Bytes.b64.at(v, 18n), s2}
  %back.at(v, 18n, s2) : {s3 == Laws.pad(_) : String}
  %back.at(v, 12n, s1) : {s3 == Laws.pad(SCon{Bytes.b64.at(v, 18n), _}) : String}
  %back.at(v, 6n, "=") : {s3 == Laws.pad(SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), _}}) : String}
  {==}

def back.tail(+rem: U32, +t: U32, +q: U32, r: Array<U32> & U32) -> Back(Bytes.b64.tail(rem, t, q, r)):
  (a, +v0) = r
  +v = U32.shln(v0, U32.to_nat(((3 - rem) * 8 : U32)))
  +j = (t - 3 : U32)
  +two : String = SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), "=="}}
  +three : String = SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), "="}}}
  +rest = Bool.pick(String, U32.is_eq(rem, 1), two, three)
  back.groups(U32.to_nat(q), Bytes.uint.go(3n, Bytes.peek(a, j), j, True{}, 0), j, Bool.pick(String, U32.is_eq(rem, 0), "", rest),
    back.select(U32.is_eq(rem, 0), "", rest, {==}, back.select(U32.is_eq(rem, 1), two, three, back.two(v), back.three(v))))

# restore(b64url(b)) is b's padded base64, for every buffer.
def back.encode(body: Bytes.Bytes) -> Back(Bytes.to_base64(body)):
  Bytes.Bytes{+len, buf} = body
  +q = (len / 3 : U32)
  +t = (q * 3 : U32)
  +rem = (len - t : U32)
  back.tail(rem, t, q, Bytes.uint.go(U32.to_nat(rem), Bytes.peek(buf, t), t, True{}, 0))
