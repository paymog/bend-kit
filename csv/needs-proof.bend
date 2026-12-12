import Base
import ./csv.bend as C
import ../bytes/append-proof.bend as P
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def choose(k: C.ByteKind, more: Bool) -> Bool:
  match k:
    case C.Quote{}: True{}
    case C.Comma{}: True{}
    case C.LF{}: True{}
    case C.CR{}: True{}
    case C.Eof{}: more
    case C.Ordinary{}: more

def needs(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{c}, t}: choose(C.byte.kind(c), needs(t))

def branch(+f: Nat, +t: T.Tree<U32>, +i: U32, k: C.ByteKind, +later: Bool,
  h: {C.needs.go(f, C.pk.kind(Bytes.peek(T.reify(U32, t), U32.add(i, 1))), U32.add(i, 1)) == (T.reify(U32, t), later) : Array<U32> & Bool}) ->
  {C.needs.go(1n+f, (T.reify(U32, t), k), i) == (T.reify(U32, t), choose(k, later)) : Array<U32> & Bool}:
  match k:
    case C.Quote{}: {==}
    case C.Comma{}: {==}
    case C.LF{}: {==}
    case C.CR{}: {==}
    case C.Eof{}: h
    case C.Ordinary{}: h

def bridge.nil(+t: T.Tree<U32>, +i: U32) ->
  {C.needs.go(0n, C.pk.kind(Bytes.peek(T.reify(U32, t), i)), i) == (T.reify(U32, t), False{}) : Array<U32> & Bool}:
  %Equal.sym(Array<U32> & U32, Bytes.peek(T.reify(U32, t), i), (T.reify(U32, t), P.peek(t, i)), Hub.peek(t, i)) :
    {C.needs.go(0n, C.pk.kind(_), i) == (T.reify(U32, t), False{}) : Array<U32> & Bool}
  {==}

def bridge.step(+rest: String, +c: U32, +t: T.Tree<U32>, +i: U32, here: {P.peek(t, i) == c : U32},
  h: {C.needs.go(String.length(rest), C.pk.kind(Bytes.peek(T.reify(U32, t), U32.add(i, 1))), U32.add(i, 1)) == (T.reify(U32, t), needs(rest)) : Array<U32> & Bool}) ->
  {C.needs.go(1n+String.length(rest), C.pk.kind(Bytes.peek(T.reify(U32, t), i)), i) == (T.reify(U32, t), needs(SCon{Chr{c}, rest})) : Array<U32> & Bool}:
  %Equal.sym(Array<U32> & U32, Bytes.peek(T.reify(U32, t), i), (T.reify(U32, t), P.peek(t, i)), Hub.peek(t, i)) :
    {C.needs.go(1n+String.length(rest), C.pk.kind(_), i) == (T.reify(U32, t), needs(SCon{Chr{c}, rest})) : Array<U32> & Bool}
  %Equal.sym(U32, P.peek(t, i), c, here) :
    {C.needs.go(1n+String.length(rest), (T.reify(U32, t), C.byte.kind(_)), i) == (T.reify(U32, t), needs(SCon{Chr{c}, rest})) : Array<U32> & Bool}
  branch(String.length(rest), t, i, C.byte.kind(c), needs(rest), h)

def bridge(+s: String, +t: T.Tree<U32>, +i: U32, h: P.Reads(s, t, i)) ->
  {C.needs.go(String.length(s), C.pk.kind(Bytes.peek(T.reify(U32, t), i)), i) == (T.reify(U32, t), needs(s)) : Array<U32> & Bool}:
  match s:
    case SNil{}:
      bridge.nil(t, i)
    case SCon{Chr{+c}, +rest}:
      (here, there) = h
      bridge.step(rest, c, t, i, here, bridge(rest, t, U32.add(i, 1), there))
