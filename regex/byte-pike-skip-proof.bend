import Base
import ./regex.bend as R
import ./byte-skip-cursor-proof.bend as ByteCursor
import ./dfa-skip-proof.bend as Skip
import ./pike-skip-proof.bend as Pike
import ./utf8-aligned-proof.bend as Align
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed

def lead.miss(+x: U32, +m: R.Asc, +sets: List<&2, R.Inst>, miss: {R.asc.has(x, m) == False{} : Bool}) ->
    {R.lead.has(x, m, sets) == False{} : Bool}:
  %Equal.sym(Bool, R.asc.has(x, m), False{}, miss) : {(_ && (U32.is_lt(x, 128) || R.starts(sets, x))) == False{} : Bool}
  {==}

def Answer() -> Type:
  Maybe<&2, List<&2, Maybe<&2, U32>>>

def advance(+n: Nat, +s: String, +m: R.Asc, +sets: List<&2, R.Inst>, +pos: U32, +prev: U32, +e: Pike.Engine,
    rejected: ByteCursor.Rejected(n, s, m), safe: Pike.SafeScan(s, m, sets, pos, prev, e)) ->
    {Pike.plain.at(s, pos, prev, e) == Pike.plain.at(String.drop(s, n), Packed.advance(n, pos), Skip.last(n, s, prev), e) : Answer()}:
  match n s:
    case 0n SNil{}:
      {==}
    case 0n SCon{_, _}:
      {==}
    case 1n+f SNil{}:
      Empty.absurd({Pike.plain.at(SNil{}, pos, prev, e) == Pike.plain.at(SNil{}, Packed.advance(1n+f, pos), Skip.last(1n+f, SNil{}, prev), e) : Answer()}, rejected)
    case 1n+ +f SCon{Chr{+c}, +tail}:
      (miss, later) = rejected
      (head, rest) = safe
      +p = (pos + 1 : U32)
      dead : Pike.Dead(c, pos, prev, e) = (%lead.miss(c, m, sets, miss) : Pike.Guard(_, c, pos, prev, e); head)
      Equal.trans(Answer(), Pike.plain.at(SCon{Chr{c}, tail}, pos, prev, e), Pike.plain.at(tail, p, c, e),
        Pike.plain.at(String.drop(tail, f), Packed.advance(f, p), Skip.last(f, tail, c), e),
        Pike.pass.dead(tail, c, pos, prev, e, dead), advance(f, tail, m, sets, p, c, e, later, rest))

def Passed(+whole: String, +s: String, +t: T.Tree<U32>, +len: U32, +p: U32, +i: U32, +prev: U32, +e: Pike.Engine, -r: Array<U32> & U32) -> Type:
  &n: Nat -> Align.Ready(whole, String.drop(s, n), T.reify(U32, t), len, Packed.advance(n, p), Packed.advance(n, i)) &
    {Pike.plain.at(s, p, prev, e) == Pike.plain.at(String.drop(s, n), Packed.advance(n, p), Skip.last(n, s, prev), e) : Answer()} &
    {r == (T.reify(U32, t), Packed.advance(n, i)) : Array<U32> & U32}

def passage(+whole: String, +s: String, +t: T.Tree<U32>, +len: U32, +p: U32, +i: U32, +m: R.Asc, +sets: List<&2, R.Inst>,
    +prev: U32, +e: Pike.Engine, -r: Array<U32> & U32, safe: Pike.SafeScan(s, m, sets, p, prev, e),
    next: ByteCursor.Relocated(whole, s, t, len, p, i, m, r)) ->
    Passed(whole, s, t, len, p, i, prev, e, r):
  (+n, ((rejected, ready), offset)) = next
  (n, (ready, (advance(n, s, m, sets, p, prev, e, rejected, safe), offset)))

# The actual packed skip preserves the full scalar Pike answer when the
# compiled lead sets rule out fresh matches at its crossed positions.
def skip(+whole: String, +s: String, +t: T.Tree<U32>, +len: U32, +p: U32, +i: U32, +m: R.Asc, +sets: List<&2, R.Inst>,
    +prev: U32, +e: Pike.Engine, safe: Pike.SafeScan(s, m, sets, p, prev, e),
    within: N.le(U32.to_nat(i), U32.to_nat(len)), ready: Align.Ready(whole, s, T.reify(U32, t), len, p, i)) ->
    Passed(whole, s, t, len, p, i, prev, e, R.skip.from(T.reify(U32, t), len, i, m)):
  passage(whole, s, t, len, p, i, m, sets, prev, e, R.skip.from(T.reify(U32, t), len, i, m),
    safe, ByteCursor.relocate(whole, s, t, len, p, i, m, within, ready))
