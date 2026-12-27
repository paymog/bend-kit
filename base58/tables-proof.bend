import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./base58.bend as B58
import ./model.bend as M
import ./model-proof.bend as MP

# Is p true for every number below n?
def all(~p: @+n: Nat -> Bool, n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+ +k:
      Bool.and(p(k), all(~p, k))

def and_l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and_r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Empty.absurd({b == True{} : Bool}, MP.no(h))

def or_false(a: Bool, b: Bool, h: {b == False{} : Bool}) -> {a == Bool.or(a, b) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Equal.sym(Bool, b, False{}, h)

def not_lt_zero(k: Nat, h: MNat.lt(k, 0n)) -> Empty:
  match k:
    case 0n:
      MP.no(h)
    case 1n+j:
      MP.no(h)

def all_at.eq(~p: @+n: Nat -> Bool, e: Bool, +n: Nat, +k: Nat, lt: MNat.lt(k, 1n+n), hp: {p(n) == True{} : Bool},
  rest: MNat.lt(k, n) -> {p(k) == True{} : Bool}, he: {Nat.is_eq(k, n) == e : Bool}) -> {p(k) == True{} : Bool}:
  match e:
    case True{}:
      %Equal.sym(Nat, k, n, MNat.eq_of_is_eq(k, n, he)) : {p(_) == True{} : Bool}
      hp
    case False{}:
      rest(Equal.trans(Bool, Nat.is_lt(k, n), Bool.or(Nat.is_lt(k, n), Nat.is_eq(k, n)), True{},
        or_false(Nat.is_lt(k, n), Nat.is_eq(k, n), he),
        Equal.trans(Bool, Bool.or(Nat.is_lt(k, n), Nat.is_eq(k, n)), Nat.is_le(k, n), True{},
          MNat.le_iff_lt_or_eq_sym(k, n), MNat.le_of_lt_succ(k, n, lt))))

def all_at(~p: @+n: Nat -> Bool, n: Nat, +k: Nat, lt: MNat.lt(k, n), +h: {all(~p, n) == True{} : Bool}) -> {p(k) == True{} : Bool}:
  match n:
    case 0n:
      Empty.absurd({p(k) == True{} : Bool}, not_lt_zero(k, lt))
    case 1n+ +j:
      all_at.eq(~p, Nat.is_eq(k, j), j, k, lt, and_l(p(j), all(~p, j), h),
        l => all_at(~p, j, k, l, and_r(p(j), all(~p, j), h)), {==})

def same_char(a: Char, b: Char) -> Bool:
  Char.is_eq(a, b)

def same_pos(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case Some{x} Some{y}:
      Nat.is_eq(x, y)
    case _ _:
      False{}

def pos_eq(+a: Maybe<&2, Nat>, +b: Maybe<&2, Nat>, h: {same_pos(a, b) == True{} : Bool}) -> {a == b : Maybe<&2, Nat>}:
  match a b:
    case None{} None{}:
      {==}
    case Some{+x} Some{+y}:
      Equal.cong(Nat, Maybe<&2, Nat>, n => Some{n}, x, y, MNat.eq_of_is_eq(x, y, h))
    case None{} Some{+y}:
      Empty.absurd({None{} == Some{y} : Maybe<&2, Nat>}, MP.no(h))
    case Some{+x} None{}:
      Empty.absurd({Some{x} == None{} : Maybe<&2, Nat>}, MP.no(h))

def letter_ok(+n: Nat) -> Bool:
  Char.is_eq(B58.letter(n), M.at(M.alphabet(), n))

def at_nil(+n: Nat) -> {M.at(SNil{}, n) == Chr{0} : Char}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      {==}

# Past the end, at gives NUL.
def at_past(s: String, +n: Nat, h: MNat.le(MP.len(s), n)) -> {M.at(s, n) == Chr{0} : Char}:
  match s n:
    case SNil{} +n:
      at_nil(n)
    case SCon{+c, +t} 0n:
      Empty.absurd({c == Chr{0} : Char}, MP.no(h))
    case SCon{+c, +t} 1n+k:
      at_past(t, k, h)

def letter.case(b: Bool, +n: Nat, +h: {Nat.is_lt(n, 58n) == b : Bool}) -> {B58.letter(n) == M.at(M.alphabet(), n) : Char}:
  match b:
    case True{}:
      MP.char_eq(B58.letter(n), M.at(M.alphabet(), n), all_at(~letter_ok, 58n, n, h, {==}))
    case False{}:
      %Equal.sym(Char, M.at(M.alphabet(), n), Chr{0}, at_past(M.alphabet(), n,
        Equal.trans(Bool, Nat.is_le(58n, n), Bool.not(Nat.is_lt(n, 58n)), True{}, MNat.not_is_lt_sym(n, 58n),
          Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(n, 58n), False{}, h)))) : {B58.letter(n) == _ : Char}
      %Equal.sym(Bool, Nat.is_lt(n, 58n), False{}, h) : {B58.letter.if(_, n) == Chr{0} : Char}
      {==}

def letter_same(+n: Nat) -> {B58.letter(n) == M.at(M.alphabet(), n) : Char}:
  letter.case(Nat.is_lt(n, 58n), n, {==})

def text_same(ds: List<&2, Nat>) -> {B58.text(ds) == M.text(ds) : String}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      %letter_same(d) : {SCon{B58.letter(d), B58.text(t)} == SCon{_, M.text(t)} : String}
      %text_same(t) : {SCon{B58.letter(d), B58.text(t)} == SCon{B58.letter(d), _} : String}
      {==}

def digit_ok(+n: Nat) -> Bool:
  same_pos(B58.digit(Chr{U32.from_nat(n)}), M.index(M.alphabet(), Chr{U32.from_nat(n)}))

def Ascii(s: String) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{c, t}:
      {Nat.is_lt(M.code(c), 128n) == True{} : Bool} & Ascii(t)

def other(e: Bool, +h: Char, +c: Char, he: {Char.is_eq(h, c) == e : Bool}, hh: {Nat.is_lt(M.code(h), 128n) == True{} : Bool},
  hc: {Nat.is_lt(M.code(c), 128n) == False{} : Bool}) -> {Char.is_eq(h, c) == False{} : Bool}:
  match e:
    case False{}:
      he
    case True{}:
      Empty.absurd({Char.is_eq(h, c) == False{} : Bool}, MP.no(Equal.trans(Bool, False{}, Nat.is_lt(M.code(h), 128n), True{},
        Equal.trans(Bool, False{}, Nat.is_lt(M.code(c), 128n), Nat.is_lt(M.code(h), 128n), Equal.sym(Bool, Nat.is_lt(M.code(c), 128n), False{}, hc),
          Equal.cong(Char, Bool, x => Nat.is_lt(M.code(x), 128n), c, h, Equal.sym(Char, h, c, MP.char_eq(h, c, he)))), hh)))

# A character over 127 is not in an ASCII alphabet.
def index_none(s: String, +c: Char, a: Ascii(s), +hc: {Nat.is_lt(M.code(c), 128n) == False{} : Bool}) -> {M.index(s, c) == None{} : Maybe<&2, Nat>}:
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      (hh, ht) = a
      %Equal.sym(Bool, Char.is_eq(h, c), False{}, other(Char.is_eq(h, c), h, c, {==}, hh, hc)) :
        {M.index.step(_, M.index(t, c)) == None{} : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, Nat>, M.index(t, c), None{}, index_none(t, c, ht, hc)) : {M.index.step(False{}, _) == None{} : Maybe<&2, Nat>}
      {==}

def ascii() -> Ascii(M.alphabet()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def digit.case(b: Bool, +x: U32, +h: {Nat.is_lt(U32.to_nat(x), 128n) == b : Bool}) -> {B58.digit(Chr{x}) == M.index(M.alphabet(), Chr{x}) : Maybe<&2, Nat>}:
  match b:
    case True{}:
      %Lemmas.u32_from_to_nat(x) : {B58.digit(Chr{_}) == M.index(M.alphabet(), Chr{_}) : Maybe<&2, Nat>}
      +n = U32.to_nat(x)
      pos_eq(B58.digit(Chr{U32.from_nat(n)}), M.index(M.alphabet(), Chr{U32.from_nat(n)}), all_at(~digit_ok, 128n, n, h, {==}))
    case False{}:
      %Equal.sym(Maybe<&2, Nat>, M.index(M.alphabet(), Chr{x}), None{}, index_none(M.alphabet(), Chr{x}, ascii(), h)) :
        {B58.digit(Chr{x}) == _ : Maybe<&2, Nat>}
      %Equal.sym(Bool, U32.is_lt(x, 128), False{}, Equal.trans(Bool, U32.is_lt(x, 128), Nat.is_lt(U32.to_nat(x), 128n), False{},
        Lemmas.u32_is_lt_nat(x, 128), h)) : {B58.digit.if(_, x) == None{} : Maybe<&2, Nat>}
      {==}

def digit_same(c: Char) -> {B58.digit(c) == M.index(M.alphabet(), c) : Maybe<&2, Nat>}:
  match c:
    case Chr{+x}:
      digit.case(Nat.is_lt(U32.to_nat(x), 128n), x, {==})

def digits_same(s: String) -> {B58.digits(s) == M.digits(s) : Maybe<&2, List<&2, Nat>>}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      %digit_same(c) : {B58.digits.cons(B58.digit(c), B58.digits(t)) == B58.digits.cons(_, M.digits(t)) : Maybe<&2, List<&2, Nat>>}
      %digits_same(t) : {B58.digits.cons(B58.digit(c), B58.digits(t)) == B58.digits.cons(B58.digit(c), _) : Maybe<&2, List<&2, Nat>>}
      {==}

