import Base
import ./csv.bend as C
import ./scan-bounds-proof.bend as B
import ../bytes/append-proof.bend as P
import ../bytes/hub-proof.bend as H
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Read every byte before the terminal sentinel, keeping the same backing tree.
def Tape(+t: T.Tree<U32>, +len: U32, +i: U32, s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{+c}, rest}:
      +Sigma<{U32.is_lt(i, len) == True{} : Bool}, _ =>
        +Sigma<{P.peek(t, i) == c : U32}, _ => Tape(t, len, U32.add(i, 1), rest)>>

def read(+t: T.Tree<U32>, +len: U32, +i: U32, +c: U32, live: {U32.is_lt(i, len) == True{} : Bool}, e: {P.peek(t, i) == c : U32}) ->
  {C.pk(T.reify(U32, t), len, i) == (T.reify(U32, t), C.byte.kind(c)) : Array<U32> & C.ByteKind}:
  %Equal.sym(Bool, U32.is_lt(i, len), True{}, live) : {C.pk.if(_, T.reify(U32, t), i) == (T.reify(U32, t), C.byte.kind(c)) : Array<U32> & C.ByteKind}
  %Equal.sym(Array<U32> & U32, Bytes.peek(T.reify(U32, t), i), (T.reify(U32, t), P.peek(t, i)), H.peek(t, i)) :
    {C.pk.kind(_) == (T.reify(U32, t), C.byte.kind(c)) : Array<U32> & C.ByteKind}
  %Equal.sym(U32, P.peek(t, i), c, e) : {(T.reify(U32, t), C.byte.kind(_)) == (T.reify(U32, t), C.byte.kind(c)) : Array<U32> & C.ByteKind}
  {==}

def Run(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, st: C.St, +start: U32, +esc: Bool, +sp: List<&2, C.Span>) -> Array<U32> & C.Scan:
  C.rec.go(f, st, C.pk(T.reify(U32, t), len, i), len, i, start, esc, sp)

def at.kind(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +st: C.St, +start: U32, +esc: Bool, +sp: List<&2, C.Span>,
  +c: U32, +k: C.ByteKind, eq: {C.byte.kind(c) == k : C.ByteKind}, live: {U32.is_lt(i, len) == True{} : Bool}, h: {P.peek(t, i) == c : U32}) ->
  {Run(f, t, len, i, st, start, esc, sp) == C.rec.go(f, st, (T.reify(U32, t), k), len, i, start, esc, sp) : Array<U32> & C.Scan}:
  %Equal.sym(Array<U32> & C.ByteKind, C.pk(T.reify(U32, t), len, i), (T.reify(U32, t), C.byte.kind(c)), read(t, len, i, c, live, h)) :
    {C.rec.go(f, st, _, len, i, start, esc, sp) == C.rec.go(f, st, (T.reify(U32, t), k), len, i, start, esc, sp) : Array<U32> & C.Scan}
  %Equal.sym(C.ByteKind, C.byte.kind(c), k, eq) :
    {C.rec.go(f, st, (T.reify(U32, t), _), len, i, start, esc, sp) == C.rec.go(f, st, (T.reify(U32, t), k), len, i, start, esc, sp) : Array<U32> & C.Scan}
  {==}

def room(+i: U32, +n: Nat, +len: U32, h: N.le(Nat.add(U32.to_nat(i), 1n+n), U32.to_nat(len))) ->
  +Sigma<{U32.is_lt(i, len) == True{} : Bool}, _ => N.le(Nat.add(U32.to_nat(U32.add(i, 1)), n), U32.to_nat(len))>:
  +at = U32.to_nat(i)
  +m = U32.to_nat(len)
  +fit : N.le(Nat.add(1n+at, n), m) = (%N.add_succ(at, n) : N.le(_, m); h)
  +next = N.le_trans(1n+at, Nat.add(1n+at, n), m, N.le_add_right(1n+at, n), fit)
  live : {U32.is_lt(i, len) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_lt(i, len), Nat.is_lt(at, m), L.u32_is_lt_nat(i, len)) : {_ == True{} : Bool}; N.lt_of_succ_le(at, m, next))
  tail : N.le(Nat.add(U32.to_nat(U32.add(i, 1)), n), m) =
    (%Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+at, B.next.word(i, len, next)) : N.le(Nat.add(_, n), m); fit)
  (live, tail)

def pack.step(+t: T.Tree<U32>, +len: U32, +i: U32, +c: U32, +rest: String, here: {P.peek(t, i) == c : U32}, h:
  +Sigma<{U32.is_lt(i, len) == True{} : Bool}, _ => N.le(Nat.add(U32.to_nat(U32.add(i, 1)), String.length(rest)), U32.to_nat(len))>,
  tail: @z:N.le(Nat.add(U32.to_nat(U32.add(i, 1)), String.length(rest)), U32.to_nat(len)) -> Tape(t, len, U32.add(i, 1), rest)) ->
  Tape(t, len, i, SCon{Chr{c}, rest}):
  (ok, fits) = h
  (ok, here, tail(fits))

def pack(+s: String, +t: T.Tree<U32>, +len: U32, +i: U32, h: P.Reads(s, t, i), fits: N.le(Nat.add(U32.to_nat(i), String.length(s)), U32.to_nat(len))) ->
  Tape(t, len, i, s):
  match s:
    case SNil{}:
      Unit{}
    case SCon{Chr{+c}, +rest}:
      (here, there) = h
      pack.step(t, len, i, c, rest, here, room(i, String.length(rest), len, fits), z => pack(rest, t, len, U32.add(i, 1), there, z))
