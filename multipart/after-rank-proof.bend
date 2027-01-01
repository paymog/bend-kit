import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/hub-proof.bend as Hub
import ../bytes/find-proof.bend as Block
import ../lemmas/array.bend as Tree
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./parser-step-proof.bend as Step
import ./decode-frame-step-proof.bend as Frame
import ./collect-frame-proof.bend as Empty
import ./drop-size-proof.bend as Size
import ./step-rank-proof.bend as Rank
import ./header-rank-proof.bend as Header
import ./delimiter-rank-proof.bend as Cut

def dash_at(fit: Bool, +n: U32, +t: Tree.Tree<U32>) ->
    {B.at.if(fit, n, Tree.reify(U32, t), "--", 0) ==
      (Bytes.wire(Bytes.View{n, t}), Bool.pick(Bool, fit, Hub.find_match("--", t, 0), False{})) : B.Bytes & Bool}:
  match fit:
    case False{}: {==}
    case True{}:
      %Equal.sym(Array<U32> & Bool, B.at(Tree.reify(U32, t), "--", 0), (Tree.reify(U32, t), Hub.find_match("--", t, 0)), Hub.find_match_bridge("--", t, 0)) :
        {B.at.fin(n, _) == (Bytes.wire(Bytes.View{n, t}), Hub.find_match("--", t, 0)) : B.Bytes & Bool}
      {==}

def line(hit: Maybe<&2, U32>, +v: Bytes.View, out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    source: {B.find(Bytes.wire(v), "\r\n") == (Bytes.wire(v), hit) : B.Bytes & Maybe<&2, U32>}) ->
    Rank.Outcome<Mp.after.line(B.find(Bytes.wire(v), "\r\n"), out), Rank.rank(Mp.After{}, v), bound>:
  match hit:
    case None{}:
      Bytes.View{+n, +t} = v
      +p : Bytes.View = Bytes.View{n, t}
      %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(p), "\r\n"), (Bytes.wire(p), None{}), source) :
        Rank.Outcome<Mp.after.line(_, out), Rank.rank(Mp.After{}, p), bound>
      Header.wait(U32.is_lt(Mp.MAX_HEAD(), n), Mp.After{}, p, out, bound)
    case Some{+j}:
      %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(v), "\r\n"), (Bytes.wire(v), Some{j}), source) :
        Rank.Outcome<Mp.after.line(_, out), Rank.rank(Mp.After{}, v), bound>
      %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(v), j), Bytes.wire(Slice.drop(v, j)), Step.dropped(v, j)) :
        Rank.Outcome<Mp.More{Mp.Heads{}, _, out}, Rank.rank(Mp.After{}, v), bound>
      Rank.Advanced{Mp.Heads{}, Slice.drop(v, j), out, {==}, Cut.canonical(v, j, Slice.drop_facts(v, j, bound, valid, room, wide)),
        Size.room(v, j, bound, room), Rank.smaller(Mp.After{}, Mp.Heads{}, v, j, {==})}

def after(has_dash: Bool, +v: Bytes.View, +d: String, +dlen: U32, out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    source: {B.starts_with(Bytes.wire(v), "--") == (Bytes.wire(v), has_dash) : B.Bytes & Bool}) ->
    Rank.Outcome<Mp.step(Mp.After{}, d, dlen, Bytes.wire(v), out), Rank.rank(Mp.After{}, v), bound>:
  match has_dash:
    case False{}:
      Bytes.View{+n, +t} = v
      +p : Bytes.View = Bytes.View{n, t}
      +k : String = "\r\n"
      %Equal.sym(B.Bytes & Bool, B.starts_with(Bytes.wire(p), "--"), (Bytes.wire(p), False{}), source) :
        Rank.Outcome<Mp.after.dash(_, out), Rank.rank(Mp.After{}, p), bound>
      line(Hub.find_from_tree(n, t, k, 0), p, out, bound, valid, room, wide, Block.find_bridge(n, t, k))
    case True{}:
      %Equal.sym(Mp.Step, Mp.step(Mp.After{}, d, dlen, Bytes.wire(v), out), Mp.More{Mp.End{}, B.new(0), out}, Frame.after_close(v, d, dlen, out, source)) :
        Rank.Outcome<_, Rank.rank(Mp.After{}, v), bound>
      %Equal.sym(B.Bytes, B.new(0), Bytes.wire(Slice.packed("")), Empty.empty_bytes()) : Rank.Outcome<Mp.More{Mp.End{}, _, out}, Rank.rank(Mp.After{}, v), bound>
      Rank.Advanced{Mp.End{}, Slice.packed(""), out, {==}, Empty.empty_clean(),
        Bytes.room_le(0n, Bytes.count(v), bound, N.zero_le(Bytes.count(v)), room), {==}}

def progress(v: Bytes.View, +d: String, +dlen: U32, out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n))) ->
    Rank.Outcome<Mp.step(Mp.After{}, d, dlen, Bytes.wire(v), out), Rank.rank(Mp.After{}, v), bound>:
  Bytes.View{+n, +t} = v
  +fit = U32.is_le(B.count("--", 0), n)
  after(Bool.pick(Bool, fit, Hub.find_match("--", t, 0), False{}), Bytes.View{n, t}, d, dlen, out, bound, valid, room, wide, dash_at(fit, n, t))
