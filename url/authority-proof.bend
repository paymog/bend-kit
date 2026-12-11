import Base
import ./url.bend as U
import ./take-proof.bend as Take
import ../netip/show-decimal-proof.bend as Dec
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def Safe(+c: U32) -> Bool:
  Bool.or(U.auth_end(c), U32.is_eq(c, 64))

def Clean(s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{+c}, t}: +Sigma<{Safe(c) == False{} : Bool}, _ => Clean(t)>

def left(a: Bool, b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: e

def right(a: Bool, b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}: e
    case True{}: Empty.absurd({b == False{} : Bool}, B.true_ne_false(e))

def append(+a: String, +b: String, ha: Clean(a), hb: Clean(b)) -> Clean(a ++ b):
  match a:
    case SNil{}: hb
    case SCon{Chr{+c}, +t}:
      (e, h) = ha
      (e, append(t, b, h, hb))

def no.user(+s: String, h: Clean(s)) -> {U.has(s, 64) == False{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      (e, rest) = h
      %Equal.sym(Bool, U32.is_eq(c, 64), False{}, right(U.auth_end(c), U32.is_eq(c, 64), e)) : {Bool.or(_, U.has(t, 64)) == False{} : Bool}
      no.user(t, rest)

def advance(+a: String, +b: String, +rev: String, h: Clean(a)) ->
  {U.take_auth.go(a ++ b, rev, False{}) == U.take_auth.go(b, String.reverse.go(a, rev), False{}) : String & String}:
  match a:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      (e, rest) = h
      %Equal.sym(Bool, U.auth_end(c), False{}, left(U.auth_end(c), U32.is_eq(c, 64), e)) :
        {U.take_auth.go(t ++ b, SCon{Chr{c}, rev}, _) == U.take_auth.go(b, String.reverse.go(t, SCon{Chr{c}, rev}), False{}) : String & String}
      advance(t, b, SCon{Chr{c}, rev}, rest)

def stop(+t: String, +rev: String) ->
  {U.take_auth.go(t, SCon{'/', rev}, True{}) == (String.reverse(rev), SCon{'/', t}) : String & String}:
  match t:
    case SNil{}: {==}
    case SCon{Chr{c}, tail}: {==}

def cut(+a: String, +tail: String, h: Clean(a)) -> {U.take_auth.go(a ++ SCon{'/', tail}, "", False{}) == (a, SCon{'/', tail}) : String & String}:
  +r = String.reverse(a)
  +target : String = SCon{'/', tail}
  Equal.trans(String & String, U.take_auth.go(a ++ target, "", False{}), U.take_auth.go(tail, SCon{'/',r}, True{}), (a, target), advance(a, target, "", h),
    Equal.trans(String & String, U.take_auth.go(tail, SCon{'/',r}, True{}), (String.reverse(r), target), (a, target), stop(tail, r),
      Equal.cong(String, String & String, x => (x, target), String.reverse(r), a, Take.rev.rev(a))))

def digit.nat(n: Nat, h: N.lt(n, 10n)) -> {Safe(Dec.char.code(U32.from_nat(n))) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n+k: Empty.absurd({Safe(Dec.char.code(U32.from_nat(10n+k))) == False{} : Bool}, N.lt_zero(k)(h))

def digit(+n: U32) -> {Safe(Dec.char.code(U32.mod(n, 10))) == False{} : Bool}:
  +d = U32.mod(n, 10)
  %L.u32_from_to_nat(d) : {Safe(Dec.char.code(_)) == False{} : Bool}
  digit.nat(U32.to_nat(d), Dec.digit.lt(n))

def digits.fin(+f: Nat, +n: U32, +tail: String, z: Bool, h: Clean(tail), more: Clean(U32.show.go(f, U32.div(n, 10), Dec.text.cons(n, tail)))) -> Clean(U32.show.fin(f, tail, n, z)):
  match z:
    case True{}: h
    case False{}: more

def digits.go(f: Nat, +n: U32, +tail: String, +h: Clean(tail)) -> Clean(U32.show.go(f, n, tail)):
  match f:
    case 0n: h
    case 1n+ +k:
      digits.fin(k, n, tail, U32.is_zero(n), h, digits.go(k, U32.div(n, 10), Dec.text.cons(n, tail), (digit(n), h)))

def digits.show(+n: U32, z: Bool) -> Clean(U32.show.if(n, z)):
  match z:
    case True{}: ({==}, Unit{})
    case False{}: digits.go(10n, n, "", Unit{})

def digits(+n: U32) -> Clean(U32.show(n)):
  digits.show(n, U32.is_zero(n))
