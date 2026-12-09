import Base
import ./pure.bend as Http
import ./head-resume-proof.bend as Head
import ./head-append-proof.bend as Append
import ./packed-chunk-proof.bend as Bulk
import ./chunk-view-proof.bend as View
import ./fixed-body-proof.bend as Fixed
import ../bytes/canonical-model.bend as Model
import ../bytes/hub-proof.bend as Hub
import ../bytes/lane-proof.bend as Lane
import ../bytes/search-proof.bend as Search
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def observe_parts(rb: Http.Rb, parts: List<&1, Bytes.Bytes>, rest: Bytes.Bytes) -> Maybe<&2, Fixed.Fixed>:
  match rb:
    case Http.RbLen{left}:
      Some{Fixed.Left{U32.to_nat(left), View.body_rev(parts)}}
    case Http.RbDone{}:
      Some{Fixed.Full{View.body_rev(parts), Bytes.to_string(rest)}}
    case _:
      None{}

def observe(bf: Http.Bf) -> Maybe<&2, Fixed.Fixed>:
  Http.Bf{rb, parts, rest} = bf
  observe_parts(rb, parts, rest)

def done(+len: U32, +left: U32, +t: Tree.Tree<U32>, -parts: List<&1, Bytes.Bytes>, +limit: Nat,
    +canon: Head.Canon(len, t), +size: Head.Bounded(len, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.le(U32.to_nat(left), U32.to_nat(len))) ->
    {observe(Http.rb.len.have(False{}, left, parts, len, Head.Buf(len, t))) ==
      Some{Fixed.feed(Search.visible(len, t), U32.to_nat(left), View.body_rev(parts))} : Maybe<&2, Fixed.Fixed>}:
  +s = Search.visible(len, t)
  +n = U32.to_nat(left)
  -rev = View.body_rev(parts)
  -fst = Bulk.slice(len, t, 0, left)
  -rest = Bulk.slice(len, t, left, U32.sub(len, left))
  +p = Model.take_s(n, s)
  +r = Lane.drop_s(n, s)
  +ln : {String.length(s) == U32.to_nat(len) : Nat} = (
    %View.visible_eq(len, t, canon, limit, size, fits) : {String.length(_) == U32.to_nat(len) : Nat}
    Append.linked_length(len, t, canon, limit, size, fits))
  +eh : MNat.le(n, String.length(s)) = (%Equal.sym(Nat, String.length(s), U32.to_nat(len), ln) : MNat.le(n, _); room)
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Head.Buf(len, t), 0, left), (Head.Buf(len, t), fst), Hub.slice_bridge(len, t, 0, left)) :
    {observe(Http.rb.len.cut(parts, len, left, _)) == Some{Fixed.feed(s, n, rev)} : Maybe<&2, Fixed.Fixed>}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Head.Buf(len, t), left, U32.sub(len, left)), (Head.Buf(len, t), rest), Hub.slice_bridge(len, t, left, U32.sub(len, left))) :
    {Some{Fixed.Full{String.reverse.go(Bytes.to_string(fst), rev), Bytes.to_string(Http.bytes.snd(_))}} == Some{Fixed.feed(s, n, rev)} : Maybe<&2, Fixed.Fixed>}
  %Equal.sym(String, Bytes.to_string(fst), p, View.window(len, t, 0, left, canon, limit, size, fits)) :
    {Some{Fixed.Full{String.reverse.go(_, rev), Bytes.to_string(rest)}} == Some{Fixed.feed(s, n, rev)} : Maybe<&2, Fixed.Fixed>}
  %Equal.sym(String, Bytes.to_string(rest), r, View.tail_slice(len, t, left, canon, limit, size, fits, room)) :
    {Some{Fixed.Full{String.reverse.go(p, rev), _}} == Some{Fixed.feed(s, n, rev)} : Maybe<&2, Fixed.Fixed>}
  Equal.cong(Fixed.Fixed, Maybe<&2, Fixed.Fixed>, x => Some{x}, Fixed.Full{String.reverse.go(p, rev), r}, Fixed.feed(s, n, rev),
    Equal.sym(Fixed.Fixed, Fixed.feed(s, n, rev), Fixed.Full{String.reverse.go(p, rev), r}, Fixed.enough(s, n, rev, eh)))

def wait_read(+len: U32, +left: U32, +t: Tree.Tree<U32>, -parts: List<&1, Bytes.Bytes>, +limit: Nat,
    +canon: Head.Canon(len, t), +size: Head.Bounded(len, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +short: MNat.lt(U32.to_nat(len), U32.to_nat(left))) ->
    {observe(Http.rb.len.have(True{}, left, parts, len, Head.Buf(len, t))) ==
      Some{Fixed.feed(Search.visible(len, t), U32.to_nat(left), View.body_rev(parts))} : Maybe<&2, Fixed.Fixed>}:
  +s = Search.visible(len, t)
  +n = U32.to_nat(left)
  +p = U32.to_nat(len)
  -rev = View.body_rev(parts)
  +ln : {String.length(s) == p : Nat} = (
    %View.visible_eq(len, t, canon, limit, size, fits) : {String.length(_) == p : Nat}
    Append.linked_length(len, t, canon, limit, size, fits))
  +hs : MNat.lt(String.length(s), n) = (%Equal.sym(Nat, String.length(s), p, ln) : MNat.lt(_, n); short)
  %Equal.sym(String, Bytes.to_string(Head.Buf(len, t)), s, View.visible_eq(len, t, canon, limit, size, fits)) :
    {Some{Fixed.Left{U32.to_nat(U32.sub(left, len)), String.reverse.go(_, rev)}} == Some{Fixed.feed(s, n, rev)} : Maybe<&2, Fixed.Fixed>}
  %Equal.sym(Nat, U32.to_nat(U32.sub(left, len)), Nat.sub(n, p), Lemmas.u32_sub_nat(left, len, MNat.le_of_lt(p, n, short))) :
    {Some{Fixed.Left{_, String.reverse.go(s, rev)}} == Some{Fixed.feed(s, n, rev)} : Maybe<&2, Fixed.Fixed>}
  %ln : {Some{Fixed.Left{Nat.sub(n, _), String.reverse.go(s, rev)}} == Some{Fixed.feed(s, n, rev)} : Maybe<&2, Fixed.Fixed>}
  Equal.cong(Fixed.Fixed, Maybe<&2, Fixed.Fixed>, x => Some{x}, Fixed.Left{Nat.sub(n, String.length(s)), String.reverse.go(s, rev)}, Fixed.feed(s, n, rev),
    Equal.sym(Fixed.Fixed, Fixed.feed(s, n, rev), Fixed.Left{Nat.sub(n, String.length(s)), String.reverse.go(s, rev)}, Fixed.short(s, n, rev, hs)))

def refine_if(short: Bool, +len: U32, +left: U32, +t: Tree.Tree<U32>, -parts: List<&1, Bytes.Bytes>, +limit: Nat,
    canon: Head.Canon(len, t), size: Head.Bounded(len, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    test: {U32.is_lt(len, left) == short : Bool}) ->
    {observe(Http.rb.len.have(short, left, parts, len, Head.Buf(len, t))) ==
      Some{Fixed.feed(Search.visible(len, t), U32.to_nat(left), View.body_rev(parts))} : Maybe<&2, Fixed.Fixed>}:
  match short:
    case False{}:
      +hle : MNat.le(U32.to_nat(left), U32.to_nat(len)) = MNat.le_of_not_lt(U32.to_nat(len), U32.to_nat(left),
        (%Lemmas.u32_is_lt_nat(len, left) : {_ == False{} : Bool}; test))
      done(len, left, t, parts, limit, canon, size, fits, hle)
    case True{}:
      wait_read(len, left, t, parts, limit, canon, size, fits, (%Lemmas.u32_is_lt_nat(len, left) : {_ == True{} : Bool}; test))

def refine(+len: U32, +left: U32, +t: Tree.Tree<U32>, -parts: List<&1, Bytes.Bytes>, +limit: Nat,
    canon: Head.Canon(len, t), size: Head.Bounded(len, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {observe(Http.rb.feed(Http.RbLen{left}, parts, Head.Buf(len, t))) ==
      Some{Fixed.feed(Search.visible(len, t), U32.to_nat(left), View.body_rev(parts))} : Maybe<&2, Fixed.Fixed>}:
  refine_if(U32.is_lt(len, left), len, left, t, parts, limit, canon, size, fits, {==})
