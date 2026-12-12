import Base
import ./scan-reads-proof.bend as R
import ../bytes/append-proof.bend as P
import ../bytes/hub-proof.bend as H
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def Flags(+sep: String, +t: T.Tree<U32>, +i: U32, hs: List<&2, Bool>) -> Data:
  match hs:
    case Nil{}: Unit
    case Con{+h, r}:
      +Sigma<{H.find_match(sep, t, i) == h : Bool}, _ => Flags(sep, t, U32.add(i, 1), r)>

def Pick(+hit: Bool, +skip: U32) -> Bool:
  Bool.and(hit, U32.is_eq(skip, 0))

def skip.next(+hit: Bool, +m: U32, +skip: U32) -> U32:
  Bool.pick(U32, Pick(hit, skip), U32.sub(m, 1), Bool.pick(U32, U32.is_eq(skip, 0), 0, U32.sub(skip, 1)))

def cut.next(+hit: Bool, +i: U32, +skip: U32, +cuts: List<&2, U32>) -> List<&2, U32>:
  Bool.pick(List<&2, U32>, Pick(hit, skip), i <> cuts, cuts)

def cuts(hs: List<&2, Bool>, +m: U32, +i: U32, +skip: U32, +acc: List<&2, U32>) -> List<&2, U32>:
  match hs:
    case Nil{}: acc
    case Con{+h, tail}:
      cuts(tail, m, U32.add(i, 1), skip.next(h, m, skip), cut.next(h, i, skip, acc))

def Scan(+hs: List<&2, Bool>, +sep: String, +t: T.Tree<U32>, +m: U32, +i: U32, +skip: U32, +acc: List<&2, U32>) -> Data:
  {Bytes.split.scan(List.length(&2, Bool, hs), Bytes.at(T.reify(U32, t), sep, i), sep, m, i, skip, acc) ==
    (T.reify(U32, t), cuts(hs, m, i, skip, acc)) : Array<U32> & List<&2, U32>}

def stop(+sep: String, +t: T.Tree<U32>, +m: U32, +i: U32, +skip: U32, +acc: List<&2, U32>) -> Scan(Nil{}, sep, t, m, i, skip, acc):
  %Equal.sym(Array<U32> & Bool, Bytes.at(T.reify(U32, t), sep, i), (T.reify(U32, t), H.find_match(sep, t, i)), H.find_match_bridge(sep, t, i)) :
    {Bytes.split.scan(0n, _, sep, m, i, skip, acc) == (T.reify(U32, t), acc) : Array<U32> & List<&2, U32>}
  {==}

def step(+rest: List<&2, Bool>, +hit: Bool, +sep: String, +t: T.Tree<U32>, +m: U32, +i: U32, +skip: U32, +acc: List<&2, U32>,
  here: {H.find_match(sep, t, i) == hit : Bool}, h: Scan(rest, sep, t, m, U32.add(i, 1), skip.next(hit, m, skip), cut.next(hit, i, skip, acc))) ->
  Scan(hit <> rest, sep, t, m, i, skip, acc):
  +f : Nat = 1n+List.length(&2, Bool, rest)
  +out = cuts(hit <> rest, m, i, skip, acc)
  %Equal.sym(Array<U32> & Bool, Bytes.at(T.reify(U32, t), sep, i), (T.reify(U32, t), H.find_match(sep, t, i)), H.find_match_bridge(sep, t, i)) :
    {Bytes.split.scan(f, _, sep, m, i, skip, acc) == (T.reify(U32, t), out) : Array<U32> & List<&2, U32>}
  %Equal.sym(Bool, H.find_match(sep, t, i), hit, here) :
    {Bytes.split.scan(f, (T.reify(U32, t), _), sep, m, i, skip, acc) == (T.reify(U32, t), out) : Array<U32> & List<&2, U32>}
  h

def scan(+hs: List<&2, Bool>, +sep: String, +t: T.Tree<U32>, +m: U32, +i: U32, +skip: U32, +acc: List<&2, U32>, h: Flags(sep, t, i, hs)) ->
  Scan(hs, sep, t, m, i, skip, acc):
  match hs:
    case Nil{}:
      stop(sep, t, m, i, skip, acc)
    case Con{+hit, +tail}:
      (here, rest) = h
      step(tail, hit, sep, t, m, i, skip, acc, here, scan(tail, sep, t, m, U32.add(i, 1), skip.next(hit, m, skip), cut.next(hit, i, skip, acc), rest))

def flags.one(s: String) -> List<&2, Bool>:
  match s:
    case SNil{}: Nil{}
    case SCon{Chr{+c}, t}: U32.is_eq(c, 34) <> flags.one(t)

def and.true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def flags.one.step(+t: T.Tree<U32>, +i: U32, +c: U32, +s: String, here: {P.peek(t, i) == c : U32}, rest: Flags("\"", t, U32.add(i, 1), flags.one(s))) ->
  Flags("\"", t, i, flags.one(SCon{Chr{c}, s})):
  eq : {H.find_match("\"", t, i) == U32.is_eq(c, 34) : Bool} =
    (%Equal.sym(U32, P.peek(t, i), c, here) : {Bool.and(U32.is_eq(_, 34), True{}) == U32.is_eq(c, 34) : Bool}; and.true(U32.is_eq(c, 34)))
  (eq, rest)

def one(+s: String, +t: T.Tree<U32>, +i: U32, h: P.Reads(s, t, i)) -> Flags("\"", t, i, flags.one(s)):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c}, +rest}:
      (here, tail) = h
      flags.one.step(t, i, c, rest, here, one(rest, t, U32.add(i, 1), tail))

def flags.two.head(+c: U32, tail: String, rest: List<&2, Bool>) -> List<&2, Bool>:
  match tail:
    case SNil{}: Nil{}
    case SCon{Chr{d}, u}: Bool.and(U32.is_eq(c, 34), U32.is_eq(d, 34)) <> rest

def flags.two(s: String) -> List<&2, Bool>:
  match s:
    case SNil{}: Nil{}
    case SCon{Chr{c}, +t}: flags.two.head(c, t, flags.two(t))

def hit.two(+t: T.Tree<U32>, +i: U32, +c: U32, +d: U32, first: {P.peek(t, i) == c : U32}, second: {P.peek(t, U32.add(i, 1)) == d : U32}) ->
  {H.find_match("\"\"", t, i) == Bool.and(U32.is_eq(c, 34), U32.is_eq(d, 34)) : Bool}:
  %Equal.sym(U32, P.peek(t, i), c, first) : {Bool.and(U32.is_eq(_, 34), H.find_match("\"", t, U32.add(i, 1))) == Bool.and(U32.is_eq(c, 34), U32.is_eq(d, 34)) : Bool}
  %Equal.sym(U32, P.peek(t, U32.add(i, 1)), d, second) : {Bool.and(U32.is_eq(c, 34), Bool.and(U32.is_eq(_, 34), True{})) == Bool.and(U32.is_eq(c, 34), U32.is_eq(d, 34)) : Bool}
  %Equal.sym(Bool, Bool.and(U32.is_eq(d, 34), True{}), U32.is_eq(d, 34), and.true(U32.is_eq(d, 34))) :
    {Bool.and(U32.is_eq(c, 34), _) == Bool.and(U32.is_eq(c, 34), U32.is_eq(d, 34)) : Bool}
  {==}

def two.head(+s: String, +t: T.Tree<U32>, +len: U32, +i: U32, +c: U32, first: {P.peek(t, i) == c : U32}, tape: R.Tape(t, len, U32.add(i, 1), s),
  tail: Flags("\"\"", t, U32.add(i, 1), flags.two(s))) -> Flags("\"\"", t, i, flags.two(SCon{Chr{c}, s})):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+d}, +u}:
      (live, here, rest) = tape
      (hit.two(t, i, c, d, first, here), tail)

def two(+s: String, +t: T.Tree<U32>, +len: U32, +i: U32, h: R.Tape(t, len, i, s)) -> Flags("\"\"", t, i, flags.two(s)):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c}, +rest}:
      (live, here, +tail) = h
      two.head(rest, t, len, i, c, here, tail, two(rest, t, len, U32.add(i, 1), tail))
