import Base
import ./model.bend as R
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../journal/cursor-proof.bend as C
import ../lemmas/array.bend as Tree

def tag14.small(~A: Data, ok: Bool, a: Nat, c: Nat) -> {R.decode.small(A, ok, 14, a, c) == None{} : Maybe<&2, R.Op<A>>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

def tag14.c(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +len: U32, +a: Nat, r: Bytes.Bytes & Nat) ->
    {R.decode.c(~A, ~pdec, 14, len, a, r) == None{} : Maybe<&2, R.Op<A>>}:
  match r:
    case (_, c):
      tag14.small(~A, U32.is_eq(len, 20), a, c)

def tag14.a(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +len: U32, r: Bytes.Bytes & Nat) ->
    {R.decode.a(~A, ~pdec, 14, len, r) == None{} : Maybe<&2, R.Op<A>>}:
  match r:
    case (b, a):
      tag14.c(~A, ~pdec, len, a, R.get.u64(b, 12))

def rejected(-A: Data, x: Maybe<&2, R.Op<A>>) -> Type:
  match x:
    case None{}:
      Unit
    case Some{_}:
      Empty

def absurd(-P: Type, e: Empty) -> P:
  match e:

def impossible(-A: Data, -P: Type, -op: R.Op<A>, e: {None{} == Some{op} : Maybe<&2, R.Op<A>>}) -> P:
  absurd(P, (%e : rejected(A, _); Unit{}))

def is14(+tag: U32, e: {U32.is_eq(tag, 14) == True{} : Bool}) -> {tag == 14 : U32}:
  L.u32_to_nat_inj(tag, 14, N.eq_of_is_eq(U32.to_nat(tag), U32.to_nat(14),
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(tag), U32.to_nat(14)), U32.is_eq(tag, 14), True{},
      Equal.sym(Bool, U32.is_eq(tag, 14), Nat.is_eq(U32.to_nat(tag), U32.to_nat(14)), L.u32_is_eq_nat(tag, 14)), e)))

def tag.rejected(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +tag: U32, +len: U32, b: Bytes.Bytes,
    h: {14 == tag : U32}) -> {R.decode.tag(~A, ~pdec, len, (b, tag)) == None{} : Maybe<&2, R.Op<A>>}:
  %h : {R.decode.tag(~A, ~pdec, len, (b, _)) == None{} : Maybe<&2, R.Op<A>>}
  tag14.a(~A, ~pdec, len, R.get.u64(b, 4))

def rec.dispatch(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, snap: Bool, +len: U32, b: Bytes.Bytes, +tag: U32, +op: R.Op<A>,
    e: {U32.is_eq(tag, 14) == snap : Bool}, rd: {R.decode.tag(~A, ~pdec, len, (b, tag)) == Some{op} : Maybe<&2, R.Op<A>>},
    same: {R.decode(~A, ~pdec, b) == Some{op} : Maybe<&2, R.Op<A>>}) ->
    {R.decode.rec.if(~A, ~pdec, snap, b) == Some{R.Do{op}} : Maybe<&2, R.Rec<A>>}:
  match snap:
    case False{}:
      %Equal.sym(Maybe<&2, R.Op<A>>, R.decode(~A, ~pdec, b), Some{op}, same) :
        {R.decode.did(A, _) == Some{R.Do{op}} : Maybe<&2, R.Rec<A>>}
      {==}
    case True{}:
      no = tag.rejected(~A, ~pdec, tag, len, b, Equal.sym(U32, tag, 14, is14(tag, e)))
      impossible(A, {R.decode.rec.if(~A, ~pdec, True{}, b) == Some{R.Do{op}} : Maybe<&2, R.Rec<A>>}, op,
        Equal.trans(Maybe<&2, R.Op<A>>, None{}, R.decode.tag(~A, ~pdec, len, (b, tag)), Some{op},
          Equal.sym(Maybe<&2, R.Op<A>>, R.decode.tag(~A, ~pdec, len, (b, tag)), None{}, no), rd))

def rec.tag(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +len: U32, b: Bytes.Bytes, +tag: U32, +op: R.Op<A>,
    rd: {R.decode.tag(~A, ~pdec, len, (b, tag)) == Some{op} : Maybe<&2, R.Op<A>>},
    same: {R.decode(~A, ~pdec, b) == Some{op} : Maybe<&2, R.Op<A>>},
    head: {R.get.u32(Bytes.get.u32le(b, 0)) == (b, tag) : Bytes.Bytes & U32}) ->
    {R.decode.rec(~A, ~pdec, b) == Some{R.Do{op}} : Maybe<&2, R.Rec<A>>}:
  %Equal.sym(Bytes.Bytes & U32, R.get.u32(Bytes.get.u32le(b, 0)), (b, tag), head) :
    {R.decode.rec.tag(~A, ~pdec, _) == Some{R.Do{op}} : Maybe<&2, R.Rec<A>>}
  rec.dispatch(~A, ~pdec, U32.is_eq(tag, 14), len, b, tag, op, {==}, rd, same)

def rec.tree(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, ok: Bool, +len: U32, +t: Tree.Tree<U32>, +op: R.Op<A>,
    +guard: {U32.is_ge(len, 12) == ok : Bool}, +rd: {R.decode.len(~A, ~pdec, ok, len, Bytes.Bytes{len, Tree.reify(U32, t)}) == Some{op} : Maybe<&2, R.Op<A>>}) ->
    {R.decode.rec(~A, ~pdec, Bytes.Bytes{len, Tree.reify(U32, t)}) == Some{R.Do{op}} : Maybe<&2, R.Rec<A>>}:
  match ok:
    case False{}:
      impossible(A, {R.decode.rec(~A, ~pdec, Bytes.Bytes{len, Tree.reify(U32, t)}) == Some{R.Do{op}} : Maybe<&2, R.Rec<A>>}, op, rd)
    case True{}:
      b : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
      +tag = C.word(t, 0)
      +ge : N.le(12n, U32.to_nat(len)) =
        Equal.trans(Bool, Nat.is_le(12n, U32.to_nat(len)), U32.is_ge(len, 12), True{},
          Equal.sym(Bool, U32.is_ge(len, 12), Nat.is_le(12n, U32.to_nat(len)), L.u32_ge_le(len, 12)), guard)
      +fits : {Bytes.fits(len, 0, 4) == True{} : Bool} =
        Equal.trans(Bool, Bytes.fits(len, 0, 4), Nat.is_le(4n, U32.to_nat(len)), True{}, L.u32_fits_nat(len, 0, 4),
          N.le_trans(4n, 12n, U32.to_nat(len), {==}, ge))
      +head : {R.get.u32(Bytes.get.u32le(b, 0)) == (b, tag) : Bytes.Bytes & U32} =
        (%Equal.sym(Bool, Bytes.fits(len, 0, 4), True{}, fits) : {R.get.u32(Bytes.uint.if(_, len, Tree.reify(U32, t), 0, 4, False{})) == (b, tag) : Bytes.Bytes & U32};
         %C.get4.yes(len, t, 0) : {R.get.u32(_) == (b, tag) : Bytes.Bytes & U32};
         {==})
      rec.tag(~A, ~pdec, len, b, tag, op,
        (%head : {R.decode.tag(~A, ~pdec, len, _) == Some{op} : Maybe<&2, R.Op<A>>}; rd),
        (%Equal.sym(Bool, U32.is_ge(len, 12), True{}, guard) : {R.decode.len(~A, ~pdec, _, len, b) == Some{op} : Maybe<&2, R.Op<A>>}; rd), head)

def rec.snapshot(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +len: U32, -buf: Array<U32>, +op: R.Op<A>,
    rd: {R.decode(~A, ~pdec, Bytes.Bytes{len, buf}) == Some{op} : Maybe<&2, R.Op<A>>}, snap: Tree.Snapshot(U32, buf)) ->
    {R.decode.rec(~A, ~pdec, Bytes.Bytes{len, buf}) == Some{R.Do{op}} : Maybe<&2, R.Rec<A>>}:
  match snap:
    case Tuple{+t, Tuple{+same, _}}:
      %same : {R.decode.rec(~A, ~pdec, Bytes.Bytes{len, _}) == Some{R.Do{op}} : Maybe<&2, R.Rec<A>>}
      rec.tree(~A, ~pdec, U32.is_ge(len, 12), len, t, op, {==},
        (%Equal.sym(Array<U32>, Tree.reify(U32, t), buf, same) : {R.decode(~A, ~pdec, Bytes.Bytes{len, _}) == Some{op} : Maybe<&2, R.Op<A>>}; rd))

def rec.round(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, b: Bytes.Bytes, +op: R.Op<A>,
    rd: {R.decode(~A, ~pdec, b) == Some{op} : Maybe<&2, R.Op<A>>}) ->
    {R.decode.rec(~A, ~pdec, b) == Some{R.Do{op}} : Maybe<&2, R.Rec<A>>}:
  match b:
    case Bytes.Bytes{+len, buf}:
      rec.snapshot(~A, ~pdec, len, buf, op, rd, Tree.snapshot(U32, buf))
