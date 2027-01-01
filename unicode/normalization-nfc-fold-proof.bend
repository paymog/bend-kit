import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./unicode.bend as U
import ./tables.bend as T
import ./normalization-fixed-proof.bend as F
import ./normalization-order-proof.bend as O
import ./normalization-replay-proof.bend as R
import ./normalization-composition-replay-proof.bend as D
import ./normalization-pair-proof.bend as P
import ./normalization-nfc-tracker-proof.bend as Check
import ./normalization-nfd-proof.bend as Nfd

def initial() -> U.Nfc:
  U.Nfc{False{}, 0, 0, "", ""}

def load(s: String, z: U.Nfc) -> U.Nfc:
  match s:
    case SNil{}: z
    case SCon{Chr{+c}, t}: U.nfc.step(load(t, z), c)

def reverse(s: String, +tail: String, +z: U.Nfc) -> {U.nfc.go(String.reverse.go(s, tail), z) == U.nfc.go(tail, load(s, z)) : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}: reverse(t, SCon{Chr{c}, tail}, z)

def latest(s: String) -> U32:
  match s:
    case SNil{}: 0
    case SCon{Chr{+c}, t}: T.ccc(c)

def zero_room(cap: Maybe<&2, U32>) -> O.room(cap, 0):
  match cap:
    case None{}: Unit{}
    case Some{+k}:
      %L.u32_le_nat_sym(0, k) : {_ == True{} : Bool}
      N.zero_le(U32.to_nat(k))

def recent(s: String, +cap: Maybe<&2, U32>, ordered: O.ordered(s, cap)) -> O.room(cap, latest(s)):
  match s:
    case SNil{}: zero_room(cap)
    case SCon{Chr{+c}, t}:
      (a, b) = ordered
      a

def State(+s: String) -> Type:
  {D.encode(load(s, initial())) == s : String} & Check.State(load(s, initial()), latest(s))

def confirm(+c: U32, +tail: String, +z: U.Nfc, before: {D.encode(z) == tail : String},
    ordered: O.ordered(tail, O.ceiling(T.ccc(c))), result: Check.Checked(z, U.nfc.step(z, c), c)) ->
    {D.encode(U.nfc.step(z, c)) == SCon{Chr{c}, tail} : String} & Check.State(U.nfc.step(z, c), T.ccc(c)):
  (after, state) = result
  +next = D.encode(U.nfc.step(z, c))
  +old = D.encode(z)
  +t : String = SCon{Chr{c}, tail}
  (Equal.trans(String, next, R.put(c, old), t, after,
    Equal.trans(String, R.put(c, old), R.put(c, tail), t, Equal.cong(String, String, a => R.put(c, a), old, tail, before),
      R.put_known(U32.is_eq(T.ccc(c), 0), c, tail, ordered))), state)

def advance(~pair: @+a: U32 -> @+b: U32 -> P.Verified(a, b, U.compose(a, b)), +c: U32, +tail: String,
    fixed: {U.decomp(c) == F.one(c) : String}, +ordered: O.ordered(tail, O.ceiling(T.ccc(c))), state: State(tail)) -> State(SCon{Chr{c}, tail}):
  (eq, facts) = state
  +z = load(tail, initial())
  confirm(c, tail, z, eq, ordered, Check.step(~pair, z, c, latest(tail), fixed, facts, recent(tail, O.ceiling(T.ccc(c)), ordered)))

def run(~pair: @+a: U32 -> @+b: U32 -> P.Verified(a, b, U.compose(a, b)), s: String, +cap: Maybe<&2, U32>, fixed: F.fixed(s), ordered: O.ordered(s, cap)) -> State(s):
  match s:
    case SNil{}: ({==}, Check.Have{Unit{}, Unit{}, {==}})
    case SCon{Chr{+c}, +t}:
      (first, rest) = fixed
      (current, +smaller) = ordered
      advance(~pair, c, t, first, smaller, run(~pair, t, O.ceiling(T.ccc(c)), rest, smaller))

def text_exact(z: U.Nfc) -> {U.nfc.go("", z) == D.text(z) : String}:
  match z:
    case U.Nfc{has, st, last, pend, out}: {==}

def finish(+s: String, q: State(s)) -> {U.nfd(U.nfc.go(String.reverse(s), initial())) == String.reverse(s) : String}:
  (eq, track) = q
  +z = load(s, initial())
  +text = U.nfc.go("", z)
  %Equal.sym(String, U.nfc.go(String.reverse(s), initial()), text, reverse(s, "", initial())) : {U.nfd(_) == String.reverse(s) : String}
  %Equal.sym(String, text, D.text(z), text_exact(z)) : {U.nfd(_) == String.reverse(s) : String}
  Equal.trans(String, U.nfd(D.text(z)), String.reverse(D.encode(z)), String.reverse(s), D.decoded(z), Equal.cong(String, String, String.reverse, D.encode(z), s, eq))

def nfd_output(~pair: @+a: U32 -> @+b: U32 -> P.Verified(a, b, U.compose(a, b)), s: String, +acc: String, fixed: F.fixed(acc), ordered: O.ordered(acc, None{})) ->
    {U.nfd(U.nfc.go(U.nfd.go(s, acc), initial())) == U.nfd.go(s, acc) : String}:
  match s:
    case SNil{}: finish(acc, run(~pair, acc, None{}, fixed, ordered))
    case SCon{Chr{+c}, t}:
      +d = U.decomp(c)
      nfd_output(~pair, t, U.nfd.push(d, acc), Nfd.push(d, acc, Nfd.point(c), fixed), O.push(d, acc, ordered))

def preserve(~pair: @+a: U32 -> @+b: U32 -> P.Verified(a, b, U.compose(a, b)), s: String) -> {U.nfd(U.nfc(s)) == U.nfd(s) : String}:
  nfd_output(~pair, s, "", Unit{}, Unit{})
