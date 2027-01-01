import Base
import ./regex.bend as R
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-cursor-proof.bend as Cursor
import ./dfa-idle-proof.bend as Idle
import ./dfa-learn-proof.bend as Learn
import ./dfa-restart-proof.bend as Restart
import ./dfa-skip-proof.bend as Skip
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Both the warm table edge and the learned edge consume one scalar.
def Next(+s: String, +x: U32, +i: U32, +p: U32, +dst: U32, +a: T.Tree<R.Sk>, +whole: Cursor.Cursor,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +limit: Nat) -> Data:
  +i2 = (i + 1 : U32)
  +p2 = Bool.pick(U32, U32.is_le(dst, 2), i2, p)
  +key = T.read(R.Sk, a, dst)
  +Sigma<N.lt(Nat.add(String.length(s), U32.to_nat(i2)), limit), _ =>
  +Sigma<{Cursor.at(U32.to_nat(i2), whole, wb) == Cursor.At{s, R.dk.kind(key)} : Cursor.Cursor}, _ =>
  +Sigma<Skip.SafeLead(lead, asc, s, R.dk.kind(key), prog, fuel, wb), _ =>
  {Cursor.resume(Cursor.at(U32.to_nat(p2), whole, wb), prog, fuel, wb) == Trace.trace(s, key, prog, fuel, wb) : Bool}>>>

def advance.at(+s: String, +x: U32, +i: U32, +whole: Cursor.Cursor, +prior: U32, +wb: Bool, +limit: Nat,
    bound: N.le(limit, L.pow2(32n)), fit: N.lt(1n+Nat.add(String.length(s), U32.to_nat(i)), limit),
    cur: {Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{SCon{Chr{x}, s}, prior} : Cursor.Cursor}) ->
    {Cursor.at(U32.to_nat((i + 1 : U32)), whole, wb) == Cursor.At{s, R.dk.of(wb, x)} : Cursor.Cursor}:
  Cursor.advance(i, whole, s, x, prior, wb,
    N.lt_of_lt_of_le(1n+U32.to_nat(i), limit, L.pow2(32n), Cursor.advance.fit(i, s, limit, fit), bound), cur)

def advance(+s: String, +x: U32, +i: U32, +p: U32, +dst: U32, +a: T.Tree<R.Sk>, +whole: Cursor.Cursor, +prior: U32, +step: R.Dt,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +limit: Nat,
    +bound: N.le(limit, L.pow2(32n)), +fit: N.lt(1n+Nat.add(String.length(s), U32.to_nat(i)), limit), rows: Idle.Rows(a),
    cur: {Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{SCon{Chr{x}, s}, prior} : Cursor.Cursor},
    safe: Skip.SafeLead(lead, asc, SCon{Chr{x}, s}, prior, prog, fuel, wb),
    +key: {T.read(R.Sk, a, dst) == Learn.target(step, wb, x) : R.Sk},
    keep: {Cursor.resume(Cursor.at(U32.to_nat(p), whole, wb), prog, fuel, wb) == Trace.trace(s, T.read(R.Sk, a, dst), prog, fuel, wb) : Bool}) ->
    Next(s, x, i, p, dst, a, whole, prog, fuel, wb, lead, asc, limit):
  +i2 = (i + 1 : U32)
  +kind = R.dk.of(wb, x)
  +at = advance.at(s, x, i, whole, prior, wb, limit, bound, fit, cur)
  +actual = R.dk.kind(T.read(R.Sk, a, dst))
  +eq = Restart.edge.kind(a, dst, step, wb, x, key)
  aligned : {Cursor.at(U32.to_nat(i2), whole, wb) == Cursor.At{s, actual} : Cursor.Cursor} = (
    %Equal.sym(U32, actual, kind, eq) : {Cursor.at(U32.to_nat(i2), whole, wb) == Cursor.At{s, _} : Cursor.Cursor}
    at)
  guarded : Skip.SafeLead(lead, asc, s, actual, prog, fuel, wb) = (
    %Equal.sym(U32, actual, kind, eq) : Skip.SafeLead(lead, asc, s, _, prog, fuel, wb)
    Skip.safe.drop(1n, lead, asc, SCon{Chr{x}, s}, prior, prog, fuel, wb, safe))
  (Cursor.tail.fit(i, s, limit, bound, fit), (aligned, (guarded,
    Restart.transfer(U32.is_le(dst, 2), whole, s, a, dst, x, i2, p, prog, fuel, wb, step, {==}, rows, key, at, keep))))
