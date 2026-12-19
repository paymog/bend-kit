import Base
import ./fmt.bend as Fmt
import ./format-model.bend as Model

def fill(+c: Char, n: Nat) -> String:
  String.repeat(SCon{c, SNil{}}, n)

def padding_text(+s: String, +w: Nat, +c: Char) -> Type:
  +p = Nat.sub(w, String.length(s))
  +l = Nat.div(p, 2n)
  {Fmt.Fmt.pad_left(s, w, c) == String.append(fill(c, p), s) : String} &
  {Fmt.Fmt.pad_right(s, w, c) == String.append(s, fill(c, p)) : String} &
  {Fmt.Fmt.center(s, w, c) == String.append(fill(c, l), String.append(s, fill(c, Nat.sub(p, l)))) : String}

law padding:
  for +s: String
  for +w: Nat
  for +c: Char
  ({String.length(Fmt.Fmt.pad_left(s, w, c)) == Nat.max(w, String.length(s)) : Nat} &
   {String.drop(Fmt.Fmt.pad_left(s, w, c), Nat.sub(w, String.length(s))) == s : String}) &
  ({String.length(Fmt.Fmt.pad_right(s, w, c)) == Nat.max(w, String.length(s)) : Nat} &
   {String.take(Fmt.Fmt.pad_right(s, w, c), String.length(s)) == s : String}) &
  ({String.length(Fmt.Fmt.center(s, w, c)) == Nat.max(w, String.length(s)) : Nat} &
   {String.take(String.drop(Fmt.Fmt.center(s, w, c), Nat.div(Nat.sub(w, String.length(s)), 2n)), String.length(s)) == s : String}) &
  padding_text(s, w, c)

law format_interleaves:
  for +tpl: String
  for +args: List<&2, String>
  {Fmt.Fmt.format(tpl, args) == Model.splice(Model.pieces(tpl), args) : String}

law format_unbraced:
  for +tpl: String
  for +args: List<&2, String>
  for h: Model.Unbraced(tpl)
  {Fmt.Fmt.format(tpl, args) == tpl : String}
