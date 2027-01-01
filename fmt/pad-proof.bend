import Base
import ./fmt.bend as Fmt
import bend-mathlib@0.8.0.0/nat.bend as N

def fill_length(n: Nat, +c: Char) -> {String.length(Fmt.Fmt.fill(n, c)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, n => 1n+n, String.length(Fmt.Fmt.fill(p, c)), p, fill_length(p, c))

def cat_length(+a: String, +b: String) -> {String.length(String.append(a, b)) == Nat.add(String.length(a), String.length(b)) : Nat}:
  match a:
    case SNil{}: {==}
    case SCon{c, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, String.length(String.append(t, b)), Nat.add(String.length(t), String.length(b)), cat_length(t, b))

def exact(w: Nat, +l: Nat) -> {Nat.add(l, Nat.sub(w, l)) == Nat.max(w, l) : Nat}:
  match w l:
    case 0n _:
      N.add_zero(l)
    case 1n+a 0n:
      {==}
    case 1n+ +a 1n+ +b:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(b, Nat.sub(a, b)), Nat.max(a, b), exact(a, b))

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

def left(+s: String, +w: Nat, +c: Char) ->
    {String.length(Fmt.Fmt.pad_left(s, w, c)) == Nat.max(w, String.length(s)) : Nat} &
    {String.drop(Fmt.Fmt.pad_left(s, w, c), Nat.sub(w, String.length(s))) == s : String}:
  +l = String.length(s)
  +p = Nat.sub(w, l)
  +a = Fmt.Fmt.fill(p, c)
  (Equal.trans(Nat, String.length(String.append(a, s)), Nat.add(String.length(a), l), Nat.max(w, l), cat_length(a, s),
    (%Equal.sym(Nat, String.length(a), p, fill_length(p, c)) : {Nat.add(_, l) == Nat.max(w, l) : Nat};
     Equal.trans(Nat, Nat.add(p, l), Nat.add(l, p), Nat.max(w, l), N.add_comm(p, l), exact(w, l)))),
   (%fill_length(p, c) : {String.drop(String.append(a, s), _) == s : String}; drop_cat(a, s)))

def right(+s: String, +w: Nat, +c: Char) ->
    {String.length(Fmt.Fmt.pad_right(s, w, c)) == Nat.max(w, String.length(s)) : Nat} &
    {String.take(Fmt.Fmt.pad_right(s, w, c), String.length(s)) == s : String}:
  +l = String.length(s)
  +p = Nat.sub(w, l)
  +a = Fmt.Fmt.fill(p, c)
  (Equal.trans(Nat, String.length(String.append(s, a)), Nat.add(l, String.length(a)), Nat.max(w, l), cat_length(s, a),
    (%Equal.sym(Nat, String.length(a), p, fill_length(p, c)) : {Nat.add(l, _) == Nat.max(w, l) : Nat}; exact(w, l))),
   take_cat(s, a))

def center_length(+s: String, +p: Nat, +c: Char, +a: Nat, +b: Nat, sum: {Nat.add(a, b) == p : Nat}) ->
    {String.length(String.append(Fmt.Fmt.fill(a, c), String.append(s, Fmt.Fmt.fill(b, c)))) == Nat.add(String.length(s), p) : Nat}:
  +l = String.length(s)
  +u = Fmt.Fmt.fill(a, c)
  +v = Fmt.Fmt.fill(b, c)
  %Equal.sym(Nat, String.length(String.append(u, String.append(s, v))), Nat.add(String.length(u), String.length(String.append(s, v))), cat_length(u, String.append(s, v))) :
    {_ == Nat.add(l, p) : Nat}
  %Equal.sym(Nat, String.length(String.append(s, v)), Nat.add(l, String.length(v)), cat_length(s, v)) :
    {Nat.add(String.length(u), _) == Nat.add(l, p) : Nat}
  %Equal.sym(Nat, String.length(u), a, fill_length(a, c)) : {Nat.add(_, Nat.add(l, String.length(v))) == Nat.add(l, p) : Nat}
  %Equal.sym(Nat, String.length(v), b, fill_length(b, c)) : {Nat.add(a, Nat.add(l, _)) == Nat.add(l, p) : Nat}
  %N.add_assoc(a, l, b) : {_ == Nat.add(l, p) : Nat}
  %N.add_comm(l, a) : {Nat.add(_, b) == Nat.add(l, p) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(l, a), b), Nat.add(l, Nat.add(a, b)), N.add_assoc(l, a, b)) : {_ == Nat.add(l, p) : Nat}
  %sum : {Nat.add(l, Nat.add(a, b)) == Nat.add(l, _) : Nat}
  {==}

def center(+s: String, +w: Nat, +c: Char) ->
    {String.length(Fmt.Fmt.center(s, w, c)) == Nat.max(w, String.length(s)) : Nat} &
    {String.take(String.drop(Fmt.Fmt.center(s, w, c), Nat.div(Nat.sub(w, String.length(s)), 2n)), String.length(s)) == s : String}:
  +l = String.length(s)
  +p = Nat.sub(w, l)
  +a = Nat.div(p, 2n)
  +b = Nat.sub(p, a)
  +u = Fmt.Fmt.fill(a, c)
  +v = String.append(s, Fmt.Fmt.fill(b, c))
  (Equal.trans(Nat, String.length(Fmt.Fmt.center(s, w, c)), Nat.add(l, p), Nat.max(w, l),
    center_length(s, p, c, a, b, N.add_sub_of_le(a, p, N.div_le_self(p, 2n))), exact(w, l)),
   (%fill_length(a, c) : {String.take(String.drop(String.append(u, v), _), l) == s : String};
    %Equal.sym(String, String.drop(String.append(u, v), String.length(u)), v, drop_cat(u, v)) : {String.take(_, l) == s : String};
    take_cat(s, Fmt.Fmt.fill(b, c))))
