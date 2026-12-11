import Base
import ./tty.bend as Tty
import bend-mathlib@0.8.0.0/nat.bend as N

def opener(code: U32) -> String:
  String.concat(["\u{1B}[", U32.show(code), "m"])

def reset() -> String:
  "\u{1B}[0m"

def strip_end(+s: String) -> String:
  String.take(s, Nat.sub(String.length(s), String.length(reset())))

def unwrap(code: U32, styled: String) -> String:
  strip_end(String.drop(styled, String.length(opener(code))))


def cat_assoc(+a: String, +b: String, +c: String) ->
    {String.append(String.append(a, b), c) == String.append(a, String.append(b, c)) : String}:
  match a:
    case SNil{}: {==}
    case SCon{+h, +t}:
      Equal.cong(String, String, u => SCon{h, u}, String.append(String.append(t, b), c), String.append(t, String.append(b, c)), cat_assoc(t, b, c))

def framing(+code: U32, +s: String) ->
    {Tty.style(True{}, code, s) == String.append(opener(code), String.append(s, reset())) : String}:
  +d = U32.show(code)
  +tail = String.append(s, reset())
  +lhs = String.append(d, String.append("m", tail))
  +rhs = String.append(String.append(d, "m"), tail)
  Equal.cong(String, String, u => String.append("\u{1B}[", u), lhs, rhs,
    Equal.sym(String, rhs, lhs, cat_assoc(d, "m", tail)))

def length_cat(+a: String, +b: String) -> {String.length(String.append(a, b)) == Nat.add(String.length(a), String.length(b)) : Nat}:
  match a:
    case SNil{}: {==}
    case SCon{c, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, String.length(String.append(t, b)), Nat.add(String.length(t), String.length(b)), length_cat(t, b))

def drop_cat(+a: String, +b: String) -> {String.drop(String.append(a, b), String.length(a)) == b : String}:
  match a:
    case SNil{}:
      match b:
        case SNil{}: {==}
        case SCon{c, t}: {==}
    case SCon{c, t}: drop_cat(t, b)

def take_cat(+a: String, +b: String) -> {String.take(String.append(a, b), String.length(a)) == a : String}:
  match a:
    case SNil{}:
      match b:
        case SNil{}: {==}
        case SCon{c, t}: {==}
    case SCon{+c, +t}:
      Equal.cong(String, String, u => SCon{c, u}, String.take(String.append(t, b), String.length(t)), t, take_cat(t, b))

def reset_length(+s: String) -> {Nat.sub(String.length(String.append(s, reset())), String.length(reset())) == String.length(s) : Nat}:
  %Equal.sym(Nat, String.length(String.append(s, reset())), Nat.add(String.length(s), 4n), length_cat(s, reset())) :
    {Nat.sub(_, 4n) == String.length(s) : Nat}
  N.add_sub_cancel(String.length(s), 4n)

def recover(+code: U32, +s: String) -> {unwrap(code, Tty.style(True{}, code, s)) == s : String}:
  +full = String.append(opener(code), String.append(s, reset()))
  +body = String.append(s, reset())
  %Equal.sym(String, Tty.style(True{}, code, s), full, framing(code, s)) : {unwrap(code, _) == s : String}
  %Equal.sym(String, String.drop(full, String.length(opener(code))), body, drop_cat(opener(code), body)) : {strip_end(_) == s : String}
  %Equal.sym(Nat, Nat.sub(String.length(body), String.length(reset())), String.length(s), reset_length(s)) : {String.take(body, _) == s : String}
  take_cat(s, reset())
