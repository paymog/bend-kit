import Base
import ./hpack.bend as Hp
import ./hpack-block-encode.bend as Encode
import ./hpack-field-plan.bend as Plan
import ./hpack-preamble-decode.bend as Preamble
import ./hpack-preamble-proof.bend as Update
import ./hpack-state-sync.bend as Sync
import ./hpack-cursor-span.bend as Span
import ./hpack-tag-window.bend as Window
import ./hpack-traverse-proof.bend as Traverse
import ./hpack-table-length.bend as Length
import ./frame-header-proof.bend as Head
import ./frame-bytes-proof.bend as Wire
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def finish(+xs: List<&2, Hp.Field>, +extra: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +st: Hp.State, +out: Hp.State,
    trace: Traverse.Reads(xs, st, Span.at(t, n, i), U32.is_eq(i, n), False{}, out)) ->
    {Preamble.decode(Nat.add(Length.count(xs), extra), n, t, i, st) == Some{(out, xs)} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  %Encode.unreverse(Hp.Field, xs) : {Preamble.decode(Nat.add(Length.count(xs), extra), n, t, i, st) == Some{(out, _)} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}
  Traverse.decode(xs, extra, st, Span.at(t, n, i), Nil{}, U32.is_eq(i, n), False{}, out, trace)

def at.zero(+n: U32) -> {U32.is_eq(n, 0) == U32.is_eq(0, n) : Bool}:
  %Equal.sym(Bool, U32.is_eq(n, 0), Nat.is_eq(U32.to_nat(n), 0n), Lemmas.u32_is_eq_nat(n, 0)) : {_ == U32.is_eq(0, n) : Bool}
  %Equal.sym(Bool, U32.is_eq(0, n), Nat.is_eq(0n, U32.to_nat(n)), Lemmas.u32_is_eq_nat(0, n)) :
    {Nat.is_eq(U32.to_nat(n), 0n) == _ : Bool}
  MNat.is_eq_comm(U32.to_nat(n), 0n)

def init(+n: U32, +t: Tree.Tree<U32>, +st: Hp.State) ->
    {Hp.decode(Head.buf(n, t), st) == Preamble.decode(1n+U32.to_nat(n), n, t, 0, st) : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  Equal.cong(Bool, Maybe<&1, Hp.State & List<&2, Hp.Field>>, b => Hp.decode.go(1n+U32.to_nat(n), b, Span.at(t, n, 0), st, Nil{}, False{}),
    U32.is_eq(n, 0), U32.is_eq(0, n), at.zero(n))

def prefix(+sizes: List<&2, U32>, +st: Hp.State, +n: U32, +t: Tree.Tree<U32>, +s: String, +limit: Nat, +fuel: Nat,
    canon: Wire.Canon(n, t), bound: Wire.Bounded(n, limit), width: MNat.le(limit, Lemmas.pow2(32n)), total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    prior: Window.prior(n, t, 0, SNil{}, Preamble.spell(sizes) ++ s),
    allowed: Update.Allows(sizes, Sync.allowed(st), Sync.minimum(st), Maybe.is_none(&2, U32, Sync.pending(st)))) ->
    Preamble.Prefix(sizes, st, n, t, 0, SNil{}, s, fuel):
  Hp.State{xs, used, cap, allowed_by_peer, pending, smallest} = st
  Preamble.run(sizes, xs, used, cap, allowed_by_peer, pending, smallest, fuel, n, t, 0, SNil{}, s, limit, canon, bound, width, total, allowed, prior)

def end(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +st: Hp.State, +out: Hp.State, +n: U32, +t: Tree.Tree<U32>, +s: String, +limit: Nat, +extra: Nat,
    +canon: Wire.Canon(n, t), +bound: Wire.Bounded(n, limit), +width: MNat.le(limit, Lemmas.pow2(32n)), +total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    enough: {Nat.add(Preamble.count(sizes), Nat.add(Length.count(xs), extra)) == 1n+U32.to_nat(n) : Nat},
    follow: Plan.Follow(xs, s, Preamble.final(sizes, st), out), pre: Preamble.Prefix(sizes, st, n, t, 0, SNil{}, s, Nat.add(Length.count(xs), extra))) ->
    {Hp.decode(Head.buf(n, t), st) == Some{(out, xs)} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  (+i, (+before, (decoded, prior))) = pre
  %Equal.sym(Maybe<&1, Hp.State & List<&2, Hp.Field>>, Hp.decode(Head.buf(n, t), st), Preamble.decode(1n+U32.to_nat(n), n, t, 0, st), init(n, t, st)) :
    {_ == Some{(out, xs)} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}
  %enough : {Preamble.decode(_, n, t, 0, st) == Some{(out, xs)} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}
  %Equal.sym(Maybe<&1, Hp.State & List<&2, Hp.Field>>, Preamble.decode(Nat.add(Preamble.count(sizes), Nat.add(Length.count(xs), extra)), n, t, 0, st),
    Preamble.decode(Nat.add(Length.count(xs), extra), n, t, i, Preamble.final(sizes, st)), decoded) : {_ == Some{(out, xs)} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}
  finish(xs, extra, n, t, i, Preamble.final(sizes, st), out,
    follow(n, t, i, before, limit, False{}, canon, bound, width, total, prior))

def fuel(+a: Nat, +b: Nat, +n: Nat, fit: MNat.le(Nat.add(a, b), n)) ->
    &extra: Nat -> {Nat.add(a, Nat.add(b, extra)) == 1n+n : Nat}:
  +sum = Nat.add(a, b)
  +rest = Nat.sub(1n+n, sum)
  (rest, Equal.trans(Nat, Nat.add(a, Nat.add(b, rest)), Nat.add(sum, rest), 1n+n,
    Equal.sym(Nat, Nat.add(sum, rest), Nat.add(a, Nat.add(b, rest)), MNat.add_assoc(a, b, rest)),
    MNat.add_sub_of_le(sum, 1n+n, MNat.le_trans(sum, n, 1n+n, fit, MNat.le_of_lt(n, 1n+n, MNat.lt_succ_self(n))))))
