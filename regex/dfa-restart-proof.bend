import Base
import ./regex.bend as R
import ./dfa-cache-proof.bend as C
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-cursor-proof.bend as Cursor
import ./dfa-idle-proof.bend as Idle
import ./dfa-learn-proof.bend as Learn
import ../lemmas/array.bend as T
import ../encoding/utf8-arithmetic-proof.bend as U
import bend-mathlib@0.8.0.0/nat.bend as N

# Interpret a returned fallback as a fresh search at its actual restart index.
def answer(r: R.Dr, +whole: Cursor.Cursor, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Bool:
  match r:
    case R.DNo{}:
      False{}
    case R.DHit{_}:
      True{}
    case R.DFull{p}:
      Cursor.resume(Cursor.at(U32.to_nat(p), whole, wb), prog, fuel, wb)

def edge.kind(+a: T.Tree<R.Sk>, +dst: U32, +step: R.Dt, +wb: Bool, +x: U32,
    key: {T.read(R.Sk, a, dst) == Learn.target(step, wb, x) : R.Sk}) ->
    {R.dk.kind(T.read(R.Sk, a, dst)) == R.dk.of(wb, x) : U32}:
  Equal.cong(R.Sk, U32, R.dk.kind, T.read(R.Sk, a, dst), Learn.target(step, wb, x), key)

def at.idle(+a: T.Tree<R.Sk>, +dst: U32, +step: R.Dt, +wb: Bool, +x: U32,
    rows: Idle.Rows(a), small: N.lt(U32.to_nat(dst), 3n), key: {T.read(R.Sk, a, dst) == Learn.target(step, wb, x) : R.Sk}) ->
    {dst == R.dk.of(wb, x) : U32}:
  %Idle.read(dst, a, rows, small) :
    {R.dk.kind(_) == R.dk.of(wb, x) : U32}
  edge.kind(a, dst, step, wb, x, key)

def small(+dst: U32, h: {U32.is_le(dst, 2) == True{} : Bool}) -> N.lt(U32.to_nat(dst), 3n):
  N.lt_of_le_of_lt(U32.to_nat(dst), 2n, 3n, U.le.nat(dst, 2, h), {==})

# With a live non-idle result, keep the saved answer. When a live result is
# idle, the cursor at the new index names exactly that empty frontier.
def transfer(idle: Bool, +whole: Cursor.Cursor, +s: String, +a: T.Tree<R.Sk>, +dst: U32, +x: U32, +i2: U32, +p: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +step: R.Dt,
    test: {U32.is_le(dst, 2) == idle : Bool}, +rows: Idle.Rows(a), key: {T.read(R.Sk, a, dst) == Learn.target(step, wb, x) : R.Sk},
    cursor: {Cursor.at(U32.to_nat(i2), whole, wb) == Cursor.At{s, R.dk.of(wb, x)} : Cursor.Cursor},
    keep: {Cursor.resume(Cursor.at(U32.to_nat(p), whole, wb), prog, fuel, wb) == Trace.trace(s, T.read(R.Sk, a, dst), prog, fuel, wb) : Bool}) ->
    {Cursor.resume(Cursor.at(U32.to_nat(Bool.pick(U32, idle, i2, p)), whole, wb), prog, fuel, wb) ==
      Trace.trace(s, T.read(R.Sk, a, dst), prog, fuel, wb) : Bool}:
  match idle:
    case False{}:
      keep
    case True{}:
      +h = small(dst, test)
      +at = Cursor.at(U32.to_nat(i2), whole, wb)
      +actual : Cursor.Cursor = Cursor.At{s, R.dk.of(wb, x)}
      %Equal.sym(Cursor.Cursor, at, actual, cursor) :
        {Cursor.resume(_, prog, fuel, wb) == Trace.trace(s, T.read(R.Sk, a, dst), prog, fuel, wb) : Bool}
      %at.idle(a, dst, step, wb, x, rows, h, key) :
        {Trace.trace(s, R.dk.key(_, Nil{}), prog, fuel, wb) == Trace.trace(s, T.read(R.Sk, a, dst), prog, fuel, wb) : Bool}
      Equal.sym(Bool, Trace.trace(s, T.read(R.Sk, a, dst), prog, fuel, wb), Trace.trace(s, R.dk.key(dst, Nil{}), prog, fuel, wb),
        Trace.idle(s, a, dst, prog, fuel, wb, rows, h))
