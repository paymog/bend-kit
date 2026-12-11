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

def f32(x: U32) -> F32:
  match x:
    case U32{w}:
      F32{w}

def short(x: U32) -> String:
  Fmt.F32.shortest(f32(x))

# A builder joins its chunks in the order they were added.
law build_order:
  {Fmt.Builder.build(Fmt.Builder.add(Fmt.Builder.add(Fmt.Builder.add(
    Fmt.Builder.new(), "ab"), ""), "cd")) == "abcd" : String}

# Shortest F32 text, checked against numpy's unique Dragon4 digits.
law short_tenth:
  {Fmt.F32.shortest(0.1) == "0.1" : String}

law short_one:
  {Fmt.F32.shortest(1.0) == "1.0" : String}

law short_min_subnormal:
  {short(1) == "1e-45" : String}

law short_max_subnormal:
  {short(8388607) == "1.1754942e-38" : String}

law short_min_normal:
  {short(8388608) == "1.1754944e-38" : String}

law short_max:
  {short(2139095039) == "3.4028235e+38" : String}

law short_one_ulp:
  {short(1065353217) == "1.0000001" : String}

law short_pow2_24:
  {short(1266679808) == "16777216.0" : String}

law short_third:
  {short(1051372203) == "0.33333334" : String}

# 2070951.25 sits halfway between 2070951.2 and 2070951.3; the even digit wins.
law short_tie_even:
  {short(1241304378) == "2070951.2" : String}

law short_neg:
  {short(3223322624) == "-2.5" : String}

law short_plain_top:
  {short(1510874057) == "9999999000000000.0" : String}

law short_sci_top:
  {short(1510874058) == "1e+16" : String}

law short_plain_bottom:
  {short(953267991) == "0.0001" : String}

law short_sci_bottom:
  {short(925353388) == "1e-05" : String}

law short_neg_zero:
  {short(2147483648) == "-0.0" : String}

law short_neg_inf:
  {short(4286578688) == "-inf" : String}
