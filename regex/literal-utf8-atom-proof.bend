import Base
import ./regex.bend as R
import ./literal-set-model-proof.bend as Set
import ./literal-spell-proof.bend as Spell
import ./literal-utf8-word-proof.bend as Word
import ./string-anchor-check-proof.bend as Point
import ../encoding/utf8-spec.bend as S
import ../bytes/canonical-model.bend as M
import ../encoding/utf8-arithmetic-proof.bend as A
import ../bits/field-proof.bend as W
import bend-mathlib@0.8.0.0/bool.bend as B

def singleton(+c: U32, +l: Spell.Literal(), +s: String, rest: Set.Spells(l, s)) -> Set.Spells([c] <> l, SCon{Chr{c}, s}):
  (+hit, +len) = rest
  +one : {R.pts.has([c], c) == True{} : Bool} = (%Equal.sym(Bool, U32.is_eq(c, c), True{}, Point.eq.refl(c)) : {_ || False{} == True{} : Bool}; {==})
  (Spell.starts.cons([c], l, c, s, one, hit), Equal.cong(Nat, Nat, k => 1n+k, Spell.len(l), String.length(s), len))

def spell.two(+a: U32, +b: U32) -> Set.Spells([[a], [b]], SCon{Chr{a}, SCon{Chr{b}, SNil{}}}):
  singleton(a, [[b]], SCon{Chr{b}, SNil{}}, singleton(b, Nil{}, SNil{}, ({==}, {==})))

def spell.three(+a: U32, +b: U32, +c: U32) -> Set.Spells([[a], [b], [c]], SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{c}, SNil{}}}}):
  singleton(a, [[b], [c]], SCon{Chr{b}, SCon{Chr{c}, SNil{}}}, spell.two(b, c))

def spell.four(+a: U32, +b: U32, +c: U32, +d: U32) -> Set.Spells([[a], [b], [c], [d]], SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{c}, SCon{Chr{d}, SNil{}}}}}):
  singleton(a, [[b], [c], [d]], SCon{Chr{b}, SCon{Chr{c}, SCon{Chr{d}, SNil{}}}}, spell.three(b, c, d))

def u8.layout(+w: U32, +c: U32) -> Spell.Literal():
  +x0 = (c .&. 63 : U32)
  +x1 = ((c >> 6n) .&. 63 : U32)
  +x2 = ((c >> 12n) .&. 63 : U32)
  Bool.pick(Spell.Literal(), U32.is_eq(w, 1), [[c]], Bool.pick(Spell.Literal(), U32.is_eq(w, 2),
    [[(192 .|. (c >> 6n) : U32)], [(128 .|. x0 : U32)]], Bool.pick(Spell.Literal(), U32.is_eq(w, 3),
    [[(224 .|. (c >> 12n) : U32)], [(128 .|. x1 : U32)], [(128 .|. x0 : U32)]],
    [[(240 .|. (c >> 18n) : U32)], [(128 .|. x2 : U32)], [(128 .|. x1 : U32)], [(128 .|. x0 : U32)]])))

def u8.three(small: Bool, +c: U32, +flag: {U32.is_lt(c, 65536) == small : Bool},
    scalar: {U32.is_le(c, 1114111) == True{} : Bool}) ->
    Set.Spells(u8.layout(Bool.pick(U32, small, 3, 4), c), S.point.three(small, c, SNil{})):
  match small:
    case True{}:
      +a = (224 + (c >> 12n) : U32)
      +b = S.digit(c, 6n)
      +d = S.digit(c, 0n)
      %Equal.sym(U32, (224 .|. (c >> 12n) : U32), a, Word.lead.three(c, flag)) : Set.Spells([[_], [(128 .|. ((c >> 6n) .&. 63) : U32)], [(128 .|. (c .&. 63) : U32)]], S.three(c, SNil{}))
      %Equal.sym(U32, (128 .|. ((c >> 6n) .&. 63) : U32), b, Word.digit(c, 6n)) : Set.Spells([[a], [_], [(128 .|. (c .&. 63) : U32)]], S.three(c, SNil{}))
      %Equal.sym(U32, (128 .|. (c .&. 63) : U32), d, Word.digit(c, 0n)) : Set.Spells([[a], [b], [_]], S.three(c, SNil{}))
      spell.three(a, b, d)
    case False{}:
      +a = (240 + (c >> 18n) : U32)
      +b = S.digit(c, 12n)
      +d = S.digit(c, 6n)
      +e = S.digit(c, 0n)
      %Equal.sym(U32, (240 .|. (c >> 18n) : U32), a, Word.lead.four(c, scalar)) : Set.Spells([[_], [(128 .|. ((c >> 12n) .&. 63) : U32)], [(128 .|. ((c >> 6n) .&. 63) : U32)], [(128 .|. (c .&. 63) : U32)]], S.four(c, SNil{}))
      %Equal.sym(U32, (128 .|. ((c >> 12n) .&. 63) : U32), b, Word.digit(c, 12n)) : Set.Spells([[a], [_], [(128 .|. ((c >> 6n) .&. 63) : U32)], [(128 .|. (c .&. 63) : U32)]], S.four(c, SNil{}))
      %Equal.sym(U32, (128 .|. ((c >> 6n) .&. 63) : U32), d, Word.digit(c, 6n)) : Set.Spells([[a], [b], [_], [(128 .|. (c .&. 63) : U32)]], S.four(c, SNil{}))
      %Equal.sym(U32, (128 .|. (c .&. 63) : U32), e, Word.digit(c, 0n)) : Set.Spells([[a], [b], [d], [_]], S.four(c, SNil{}))
      spell.four(a, b, d, e)

def octets(+c: U32) -> String:
  S.point(U32.is_lt(c, 128), c, SNil{})

def u8.two(small: Bool, +c: U32, +flag: {U32.is_lt(c, 2048) == small : Bool},
    scalar: {U32.is_le(c, 1114111) == True{} : Bool}) ->
    Set.Spells(u8.layout(Bool.pick(U32, small, 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4)), c), S.point.two(small, c, SNil{})):
  match small:
    case True{}:
      +a = (192 + (c >> 6n) : U32)
      +b = S.digit(c, 0n)
      %Equal.sym(U32, (192 .|. (c >> 6n) : U32), a, Word.lead.two(c, flag)) :
        Set.Spells([[_], [(128 .|. (c .&. 63) : U32)]], S.two(c, SNil{}))
      %Equal.sym(U32, (128 .|. (c .&. 63) : U32), b, Word.digit(c, 0n)) : Set.Spells([[a], [_]], S.two(c, SNil{}))
      spell.two(a, b)
    case False{}:
      u8.three(U32.is_lt(c, 65536), c, {==}, scalar)

def u8.one(ascii: Bool, +c: U32, scalar: {U32.is_le(c, 1114111) == True{} : Bool}) ->
    Set.Spells(u8.layout(Bool.pick(U32, ascii, 1, Bool.pick(U32, U32.is_lt(c, 2048), 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4))), c),
      S.point(ascii, c, SNil{})):
  match ascii:
    case True{}:
      singleton(c, Nil{}, SNil{}, ({==}, {==}))
    case False{}:
      u8.two(U32.is_lt(c, 2048), c, {==}, scalar)

def same(+c: U32, scalar: {U32.is_le(c, 1114111) == True{} : Bool}) -> Set.Spells(R.u8(c), octets(c)):
  u8.one(U32.is_lt(c, 128), c, scalar)

def singleton.point(+a: U32, +c: U32, hit: {R.pts.has([a], c) == True{} : Bool}) -> {a == c : U32}:
  +flag = U32.is_eq(a, c)
  A.eq.word(a, c, (%W.or_false(flag) : {_ == True{} : Bool}; hit))

def ascii.hit(eq: Bool, +a: U32, +c: U32, +r: List<&2, U32>, same: {U32.is_eq(a, c) == eq : Bool},
    head: {U32.is_lt(a, 128) == True{} : Bool},
    hit: {(eq || R.pts.has(r, c)) == True{} : Bool},
    tail: {R.pts.has(r, c) == True{} : Bool} -> {U32.is_lt(c, 128) == True{} : Bool}) ->
    {U32.is_lt(c, 128) == True{} : Bool}:
  match eq:
    case True{}:
      %A.eq.word(a, c, same) : {U32.is_lt(_, 128) == True{} : Bool}
      head
    case False{}:
      tail(hit)

def ascii.member(p: List<&2, U32>, +c: U32, +all: {R.pts.ascii(p) == True{} : Bool}, hit: {R.pts.has(p, c) == True{} : Bool}) ->
    {U32.is_lt(c, 128) == True{} : Bool}:
  match p:
    case Nil{}:
      Empty.absurd({U32.is_lt(c, 128) == True{} : Bool}, B.false_ne_true()(hit))
    case Con{+a, +r}:
      +flag = U32.is_eq(a, c)
      +ok = U32.is_lt(a, 128)
      +t = R.pts.ascii(r)
      ascii.hit(flag, a, c, r, {==}, M.and_left(ok, t, all), hit, h => ascii.member(r, c, M.and_right(ok, t, all), h))

def ascii.set(on: Bool, +p: List<&2, U32>, +c: U32, all: {R.pts.ascii(p) == on : Bool}, +hit: Set.Has(Some{p}, c)) ->
    Set.Exact(Bool.pick(Maybe<&2, Spell.Literal()>, on, Some{[p]}, None{}), octets(c)):
  match on:
    case False{}:
      Unit{}
    case True{}:
      %Equal.sym(Bool, U32.is_lt(c, 128), True{}, ascii.member(p, c, all, hit)) : Set.Spells([p], S.point(_, c, SNil{}))
      (Spell.starts.cons(p, Nil{}, c, SNil{}, hit, {==}), {==})

def singleton.set(skip: Bool, +c: U32, scalar: {U32.is_le(c, 1114111) == True{} : Bool}) ->
    Set.Exact(Bool.pick(Maybe<&2, Spell.Literal()>, skip, None{}, Some{R.u8(c)}), octets(c)):
  match skip:
    case True{}:
      Unit{}
    case False{}:
      same(c, scalar)

def bytes.set(p: List<&2, U32>, +c: U32, scalar: {U32.is_le(c, 1114111) == True{} : Bool}, hit: Set.Has(Some{p}, c)) ->
    Set.Exact(R.set.bytes(p), octets(c)):
  match p:
    case Nil{}:
      Empty.absurd(Set.Exact(R.set.bytes(Nil{}), octets(c)), B.false_ne_true()(hit))
    case Con{+a, Nil{}}:
      %Equal.sym(U32, a, c, singleton.point(a, c, hit)) : Set.Exact(R.set.bytes([_]), octets(c))
      singleton.set(U32.is_eq(c, 65533), c, scalar)
    case Con{+a, Con{+b, +tail}}:
      +p : List<&2, U32> = a <> b <> tail
      ascii.set(R.pts.ascii(p), p, c, {==}, hit)

def bytes(m: Maybe<&2, List<&2, U32>>, +c: U32, scalar: {U32.is_le(c, 1114111) == True{} : Bool}, hit: Set.Has(m, c)) ->
    Set.Exact(R.lt.byte(m), octets(c)):
  match m:
    case None{}:
      Unit{}
    case Some{p}:
      bytes.set(p, c, scalar, hit)
