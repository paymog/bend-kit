import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/hub-proof.bend as Hub
import ../bytes/find-proof.bend as Block
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./parser-step-proof.bend as Step
import ./step-rank-proof.bend as Rank
import ./delimiter-rank-proof.bend as Cut
import ./hit-span-proof.bend as Span

def wait(big: Bool, +s: Mp.Stage, +v: Bytes.View, out: List<&1, Mp.Item>, +bound: Nat) ->
    Rank.Outcome<Mp.wait.if(big, s, Bytes.wire(v), out), Rank.rank(s, v), bound>:
  match big:
    case True{}: Rank.Failed{"multipart: header block or boundary line too long", {==}}
    case False{}: Rank.Paused{s, Bytes.wire(v), out, {==}}

def parsed(head: Result<&1, &1, String, Mp.Item>, +v: Bytes.View, +j: U32, out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    inside: N.le(U32.to_nat(j), Bytes.count(v))) ->
    Rank.Outcome<Mp.heads.item(head, Bytes.wire(Slice.drop(v, j)), out), Rank.rank(Mp.Heads{}, v), bound>:
  match head:
    case Fail{+e}: Rank.Failed{e, {==}}
    case Done{item}:
      Cut.advance(Mp.Heads{}, Mp.Content{}, v, j, bound, Con{item, out}, Mp.heads.item(Done{item}, Bytes.wire(Slice.drop(v, j)), out),
        valid, room, wide, {==}, inside, {==})

def complete(big: Bool, +v: Bytes.View, +j: U32, out: List<&1, Mp.Item>, +bound: Nat,
    +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    inside: N.le(U32.to_nat(U32.add(j, 4)), Bytes.count(v))) ->
    Rank.Outcome<Mp.heads.checked(big, Bytes.wire(v), j, out), Rank.rank(Mp.Heads{}, v), bound>:
  match big:
    case True{}: Rank.Failed{"multipart: header block or boundary line too long", {==}}
    case False{}:
      %Equal.sym(Mp.Step, Mp.heads.checked(False{}, Bytes.wire(v), j, out), Step.heads_model(False{}, v, j, out), Step.heads(False{}, v, j, out, bound, valid, room, wide)) :
        Rank.Outcome<_, Rank.rank(Mp.Heads{}, v), bound>
      parsed(Mp.head.parse(Step.text_of(v, 2, U32.sub(U32.max(j, 2), 2))), v, U32.add(j, 4), out, bound, valid, room, wide, inside)

def complete_fit(+v: Bytes.View, +j: U32, out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)), info: Span.Fits(v, j, 4)) ->
    Rank.Outcome<Mp.heads.checked(U32.is_lt(Mp.MAX_HEAD(), j), Bytes.wire(v), j, out), Rank.rank(Mp.Heads{}, v), bound>:
  (span, (prefix, (first, inside))) = info
  complete(U32.is_lt(Mp.MAX_HEAD(), j), v, j, out, bound, valid, room, wide, inside)

def hit(w: Maybe<&2, U32>, +v: Bytes.View, +d: String, +dlen: U32, out: List<&1, Mp.Item>, +bound: Nat,
    +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)), nf: N.lt(4n, bound),
    +source: {B.find(Bytes.wire(v), "\r\n\r\n") == (Bytes.wire(v), w) : B.Bytes & Maybe<&2, U32>}) ->
    Rank.Outcome<Mp.step(Mp.Heads{}, d, dlen, Bytes.wire(v), out), Rank.rank(Mp.Heads{}, v), bound>:
  match w:
    case None{}:
      Bytes.View{+n, +t} = v
      +p : Bytes.View = Bytes.View{n, t}
      %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(p), "\r\n\r\n"), (Bytes.wire(p), None{}), source) :
        Rank.Outcome<Mp.heads.found(_, out), Rank.rank(Mp.Heads{}, p), bound>
      wait(U32.is_lt(U32.add(Mp.MAX_HEAD(), 3), n), Mp.Heads{}, p, out, bound)
    case Some{+j}:
      %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(v), "\r\n\r\n"), (Bytes.wire(v), Some{j}), source) :
        Rank.Outcome<Mp.heads.found(_, out), Rank.rank(Mp.Heads{}, v), bound>
      complete_fit(v, j, out, bound, valid, room, wide, Span.facts(v, "\r\n\r\n", j, 4, bound, valid, room, wide, nf, {==}, {==}, source))

def progress(v: Bytes.View, +d: String, +dlen: U32, out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)), nf: N.lt(4n, bound)) ->
    Rank.Outcome<Mp.step(Mp.Heads{}, d, dlen, Bytes.wire(v), out), Rank.rank(Mp.Heads{}, v), bound>:
  Bytes.View{+n, +t} = v
  +k : String = "\r\n\r\n"
  hit(Hub.find_from_tree(n, t, k, 0), Bytes.View{n, t}, d, dlen, out, bound, valid, room, wide, nf, Block.find_bridge(n, t, k))
