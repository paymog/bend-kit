import Base
import ./pure.bend as Http
import ./chunk-size-proof.bend as Size
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def big(+max: Nat, +cap: Nat, +n: Nat) -> Bool:
  Nat.is_lt(max, n) || Bool.not(Nat.is_le(n, cap))

def right_true(left: Bool) -> {Bool.or(left, True{}) == True{} : Bool}:
  match left:
    case True{}:
      {==}
    case False{}:
      {==}

def not_true(b: Bool, e: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MBool.false_ne_true()(e))
    case False{}:
      {==}

def monotone_of(left: Bool, +max: Nat, +cap: Nat, +n: Nat, +m: Nat,
    eq: {Nat.is_lt(max, n) == left : Bool}, was: {Bool.or(left, Bool.not(Nat.is_le(n, cap))) == True{} : Bool}, grows: MNat.le(n, m)) ->
    {big(max, cap, m) == True{} : Bool}:
  match left:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(max, m), True{}, MNat.lt_of_lt_of_le(max, n, m, eq, grows)) : {Bool.or(_, Bool.not(Nat.is_le(m, cap))) == True{} : Bool}
      {==}
    case False{}:
      +h = MNat.lt_of_not_le(n, cap, not_true(Nat.is_le(n, cap), was))
      %Equal.sym(Bool, Nat.is_le(m, cap), False{}, MNat.not_le_of_lt(cap, m, MNat.lt_of_lt_of_le(cap, n, m, h, grows))) :
        {Bool.or(Nat.is_lt(max, m), Bool.not(_)) == True{} : Bool}
      right_true(Nat.is_lt(max, m))

def monotone(+max: Nat, +cap: Nat, +n: Nat, +m: Nat, was: {big(max, cap, n) == True{} : Bool}, grows: MNat.le(n, m)) ->
    {big(max, cap, m) == True{} : Bool}:
  monotone_of(Nat.is_lt(max, n), max, cap, n, m, {==}, was, grows)

def prefix_big(+max: Nat, +cap: Nat, +prefix: String, +suffix: String, +st: Http.Dc, +acc: String,
    was: {big(max, cap, Size.size(Http.dc.feed(prefix, st, acc))) == True{} : Bool}) ->
    {big(max, cap, Size.size(Http.dc.feed(prefix ++ suffix, st, acc))) == True{} : Bool}:
  monotone(max, cap, Size.size(Http.dc.feed(prefix, st, acc)), Size.size(Http.dc.feed(prefix ++ suffix, st, acc)), was,
    Size.prefix_grows(prefix, suffix, st, acc))
