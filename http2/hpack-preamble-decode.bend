import Base
import ./hpack.bend as Hp
import ./hpack-preamble-proof.bend as Preamble
import ./hpack-update-round.bend as Update
import ./hpack-update-reader.bend as ReadUpdate
import ./hpack-field-reader.bend as Read
import ./hpack-tag-window.bend as Window
import ./hpack-representation-wire.bend as Tag
import ./hpack-cursor-span.bend as Span
import ./hpack-literal-reader.bend as Literal
import ./hpack-block-position.bend as Pos
import ./hpack-state-sync.bend as Sync
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def count(xs: List<&2, U32>) -> Nat:
  List.length(&2, U32, xs)

def spell(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}: SNil{}
    case Con{n, tail}: Tag.text(Tag.Resize{}, n) ++ spell(tail)

def final(+sizes: List<&2, U32>, st: Hp.State) -> Hp.State:
  match sizes:
    case Nil{}: st
    case Con{+n, tail}:
      Hp.State{xs, used, cap, peer, pending, minimum} = st
      final(tail, Hp.table.trimmed(Hp.table.trim(xs, n), n, peer, None{}, None{}))

def decode(+fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +st: Hp.State) -> Maybe<&1, Hp.State & List<&2, Hp.Field>>:
  Hp.decode.go(fuel, U32.is_eq(i, n), Span.at(t, n, i), st, Nil{}, False{})

def Prefix(+sizes: List<&2, U32>, +st: Hp.State, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String, +fuel: Nat) -> Type:
  &j: U32 -> &done: String ->
    {decode(Nat.add(count(sizes), fuel), n, t, i, st) == decode(fuel, n, t, j, final(sizes, st)) : Maybe<&1, Hp.State & List<&2, Hp.Field>>} &
    Window.prior(n, t, j, done, after)

def initial(+n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String, p: Window.prior(n, t, i, before, after)) ->
    Window.prior(n, t, i, before, SNil{} ++ after):
  p

def consume.one(+fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +st: Hp.State, +next: Hp.State,
    open: {U32.is_eq(i, n) == False{} : Bool},
    step: {Hp.decode.one(Span.at(t, n, i), st, False{}) == Some{Hp.Step{next, Span.at(t, n, j), None{}}} : Maybe<&1, Hp.Step>}) ->
    {decode(1n+fuel, n, t, i, st) == decode(fuel, n, t, j, next) : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  %Equal.sym(Bool, U32.is_eq(i, n), False{}, open) :
    {Hp.decode.go(1n+fuel, _, Span.at(t, n, i), st, Nil{}, False{}) == decode(fuel, n, t, j, next) : Maybe<&1, Hp.State & List<&2, Hp.Field>>}
  Update.traverse(fuel, Span.at(t, n, i), st, next, Head.buf(n, t), j, n, step)

def consume.rest(+size: U32, +tail: List<&2, U32>, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +peer: U32,
    +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>, +fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String,
    +open: {U32.is_eq(i, n) == False{} : Bool},
    step: {Hp.decode.one(Span.at(t, n, i), Hp.State{xs, used, cap, peer, pending, minimum}, False{}) ==
      Some{Hp.Step{Hp.table.trimmed(Hp.table.trim(xs, size), size, peer, None{}, None{}), Span.at(t, n, Window.next(Tag.text(Tag.Resize{}, size), i)), None{}}} : Maybe<&1, Hp.Step>},
    rest: Prefix(tail, Hp.table.trimmed(Hp.table.trim(xs, size), size, peer, None{}, None{}), n, t, Window.next(Tag.text(Tag.Resize{}, size), i), before ++ Tag.text(Tag.Resize{}, size), after, fuel)) ->
    Prefix(Con{size, tail}, Hp.State{xs, used, cap, peer, pending, minimum}, n, t, i, before, after, fuel):
  (+j, (done, (then, prior))) = rest
  +st : Hp.State = Hp.State{xs, used, cap, peer, pending, minimum}
  +next = Hp.table.trimmed(Hp.table.trim(xs, size), size, peer, None{}, None{})
  +at = Window.next(Tag.text(Tag.Resize{}, size), i)
  +m = Nat.add(count(tail), fuel)
  (j, (done, (Equal.trans(Maybe<&1, Hp.State & List<&2, Hp.Field>>, decode(1n+m, n, t, i, st), decode(m, n, t, at, next),
    decode(fuel, n, t, j, final(tail, next)), consume.one(m, n, t, i, at, st, next, open, step), then), prior)))

def Tail(+sizes: List<&2, U32>, +st: Hp.State, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String, +fuel: Nat) -> Type:
  Window.prior(n, t, i, before, spell(sizes) ++ after) -> Prefix(sizes, st, n, t, i, before, after, fuel)

def one.got(+size: U32, +sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +peer: U32,
    +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>, +fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String,
    open: {U32.is_eq(i, n) == False{} : Bool},
    tail: Tail(sizes, Hp.table.trimmed(Hp.table.trim(xs, size), size, peer, None{}, None{}), n, t,
      Window.next(Tag.text(Tag.Resize{}, size), i), before ++ Tag.text(Tag.Resize{}, size), after, fuel),
    got: Read.ReadResult(Tag.text(Tag.Resize{}, size), before, spell(sizes) ++ after, n, t, i, Hp.State{xs, used, cap, peer, pending, minimum},
      Hp.table.trimmed(Hp.table.trim(xs, size), size, peer, None{}, None{}), None{}, False{})) ->
    Prefix(Con{size, sizes}, Hp.State{xs, used, cap, peer, pending, minimum}, n, t, i, before, after, fuel):
  (step, prior) = got
  consume.rest(size, sizes, xs, used, cap, peer, pending, minimum, fuel, n, t, i, before, after, open, step, tail(prior))

def one.prior(+size: U32, +sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +peer: U32,
    +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>, +fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String, +limit: Nat,
    canon: Wire.Canon(n, t), bound: Wire.Bounded(n, limit), width: MNat.le(limit, Lemmas.pow2(32n)), +total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    allowed: {Bool.and(U32.is_le(size, peer), Hp.decode.min(minimum, size)) == True{} : Bool},
    tail: Tail(sizes, Hp.table.trimmed(Hp.table.trim(xs, size), size, peer, None{}, None{}), n, t,
      Window.next(Tag.text(Tag.Resize{}, size), i), before ++ Tag.text(Tag.Resize{}, size), after, fuel),
    p: Window.prior(n, t, i, before, Tag.text(Tag.Resize{}, size) ++ (spell(sizes) ++ after))) ->
    Prefix(Con{size, sizes}, Hp.State{xs, used, cap, peer, pending, minimum}, n, t, i, before, after, fuel):
  (+at, (+span, reads)) = p
  +s = Tag.text(Tag.Resize{}, size)
  +r = spell(sizes) ++ after
  one.got(size, sizes, xs, used, cap, peer, pending, minimum, fuel, n, t, i, before, after,
    Pos.nonend(i, n, t, before, s ++ r, total, at, span, Pos.positive.append(s, r, Pos.positive(Tag.Resize{}, size))), tail,
    ReadUpdate.reader(size, xs, used, cap, peer, pending, minimum, allowed, n, t, i, before, r, limit, canon, bound, width, total, (at, (span, reads))))
    

def run.trim(+sizes: List<&2, U32>, table: List<&2, Hp.Field> & U32, +size: U32, +peer: U32,
    +fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String,
    recur: @xs: List<&2, Hp.Field> -> @used: U32 ->
      Prefix(sizes, Hp.State{xs, used, size, peer, None{}, None{}}, n, t, i, before, after, fuel)) ->
    Prefix(sizes, Hp.table.trimmed(table, size, peer, None{}, None{}), n, t, i, before, after, fuel):
  (xs, used) = table
  recur(xs, used)

def run(+sizes: List<&2, U32>, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +peer: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>,
    +fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String, +limit: Nat,
    +canon: Wire.Canon(n, t), +bound: Wire.Bounded(n, limit), +width: MNat.le(limit, Lemmas.pow2(32n)), +total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    allowed: Preamble.Allows(sizes, peer, minimum, Maybe.is_none(&2, U32, pending)),
    prior: Window.prior(n, t, i, before, spell(sizes) ++ after)) -> Prefix(sizes, Hp.State{xs, used, cap, peer, pending, minimum}, n, t, i, before, after, fuel):
  match sizes:
    case Nil{}: (i, (before, ({==}, prior)))
    case Con{+size, +tail}:
      (ok, remaining) = allowed
      one.prior(size, tail, xs, used, cap, peer, pending, minimum, fuel, n, t, i, before, after, limit, canon, bound, width, total, ok,
        p => run.trim(tail, Hp.table.trim(xs, size), size, peer, fuel, n, t, Window.next(Tag.text(Tag.Resize{}, size), i),
          before ++ Tag.text(Tag.Resize{}, size), after,
          entries => used_after => run(tail, entries, used_after, size, peer, None{}, None{}, fuel, n, t, Window.next(Tag.text(Tag.Resize{}, size), i),
            before ++ Tag.text(Tag.Resize{}, size), after, limit, canon, bound, width, total, remaining, p)),
        Literal.unfuse(n, t, i, before, Tag.text(Tag.Resize{}, size), spell(tail), after, prior))