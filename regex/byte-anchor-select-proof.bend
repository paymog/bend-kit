import Base
import ./regex.bend as R
import ./byte-literal-proof.bend as Lit
import ./byte-anchor-membership-proof.bend as M
import ./byte-anchor-boundary-proof.bend as Boundary
import ./literal-rank-proof.bend as Rank
import ./utf8-cursor-proof.bend as Read
import ../encoding/utf8-arithmetic-proof.bend as A
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def Points() -> Data:
  List<&2, U32>

def Selection() -> Type:
  U32 & Points()

def eq.selected(+j: U32, +set: Points()) -> Selection():
  (j, set)

def position(+base: U32, +j: U32, +i: U32) -> Data:
  {U32.to_nat(i) == Nat.add(U32.to_nat(j), U32.to_nat(base)) : Nat}

def next.pos(+base: U32, +j: U32, +i: U32, +len: U32,
    +p: position(base, j, i), in: N.lt(U32.to_nat(i), U32.to_nat(len))) ->
    position(base, (j + 1 : U32), (i + 1 : U32)):
  +base_n = U32.to_nat(base)
  +jn = U32.to_nat(j)
  +n = U32.to_nat(i)
  +cap = L.pow2(32n)
  +step = N.lt_of_le_of_lt(1n+n, U32.to_nat(len), cap, N.succ_le_of_lt(n, U32.to_nat(len), in), L.u32_to_nat_lt(len))
  +left = N.succ_le_succ(jn, n, Boundary.before(base, j, i, p))
  +step_j = N.lt_of_le_of_lt(1n+jn, 1n+n, cap, left, step)
  %Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+n, Packed.add_one_nat(i, step)) : {_ == Nat.add(U32.to_nat((j + 1 : U32)), base_n) : Nat}
  %Equal.sym(Nat, U32.to_nat((j + 1 : U32)), 1n+jn, Packed.add_one_nat(j, step_j)) : {1n+n == Nat.add(_, base_n) : Nat}
  Equal.cong(Nat, Nat, x => 1n+x, n, Nat.add(jn, base_n), p)

type Chosen<-t: T.Tree<U32>, -len: U32, -base: U32, -pick: Selection()> is Data:
  Chosen{off: U32, set: Points(), at: U32, picked: {pick == (off, set) : Selection()},
    pos: position(base, off, at), in: N.lt(U32.to_nat(at), U32.to_nat(len)), member: M.Member(set, Packed.peek(t, at))}

def here(+t: T.Tree<U32>, +len: U32, +base: U32, +j: U32, +i: U32, +set: Points(),
    pos: position(base, j, i), +in: {U32.is_lt(i, len) == True{} : Bool},
    h: {R.pts.has(set, Read.read(t, len, i)) == True{} : Bool}) -> Chosen<t, len, base, eq.selected(j, set)>:
  Chosen{j, set, i, {==}, pos, A.lt.nat(i, len, in),
    (%Read.read.in(t, len, i, in) : M.Member(set, _); M.member(set, Read.read(t, len, i), h))}

def Front(+t: T.Tree<U32>, +len: U32, +i: U32, +set: Points(), +tail: Lit.Literal()) -> Type:
  {U32.is_lt(i, len) == True{} : Bool} & {R.pts.has(set, Read.read(t, len, i)) == True{} : Bool} &
  {Lit.spells(tail, t, len, (i + 1 : U32)) == True{} : Bool}

def front(+t: T.Tree<U32>, +len: U32, +i: U32, +set: Points(), +tail: Lit.Literal(),
    +h: {Lit.spells(set <> tail, t, len, i) == True{} : Bool}) -> Front(t, len, i, set, tail):
  +u = U32.is_lt(i, len)
  +v = R.pts.has(set, Read.read(t, len, i))
  +w = Lit.spells(tail, t, len, (i + 1 : U32))
  +uv = B.eq_true_of_and_left(u && v, w, h)
  (B.eq_true_of_and_left(u, v, uv), (B.eq_true_of_and_right(u, v, uv), B.eq_true_of_and_right(u && v, w, h)))

def Keep(+take: Bool, +j: U32, +set: Points(), +old: U32, +best: Points()) -> Selection():
  (Bool.pick(U32, take, j, old), Bool.pick(Points(), take, set, best))

def choose(take: Bool, +t: T.Tree<U32>, +len: U32, +base: U32, +j: U32, +set: Points(), +old: U32, +best: Points(),
    now: Chosen<t, len, base, eq.selected(j, set)>, before: Chosen<t, len, base, eq.selected(old, best)>) ->
    Chosen<t, len, base, Keep(take, j, set, old, best)>:
  match take:
    case True{}:
      now
    case False{}:
      before

def collect.step(+t: T.Tree<U32>, +len: U32, +base: U32, +i: U32, +j: U32, +set: Points(), +tail: Lit.Literal(),
    +old: U32, +rk: U32, +best: Points(), +pos: position(base, j, i), before: Chosen<t, len, base, eq.selected(old, best)>,
    h: Front(t, len, i, set, tail),
    below: @+i2:U32 -> @+j2:U32 -> @+o2:U32 -> @+r2:U32 -> @+b2:Points() -> position(base, j2, i2) ->
      Chosen<t, len, base, eq.selected(o2, b2)> -> {Lit.spells(tail, t, len, i2) == True{} : Bool} ->
      Chosen<t, len, base, R.lit.anchor(tail, True{}, j2, o2, r2, b2)>) ->
    Chosen<t, len, base, R.lit.anchor(set <> tail, True{}, j, old, rk, best)>:
  (+in, (hd, rest)) = h
  +rank = R.set.rank(set, True{}, 0)
  +pick = U32.is_lt(rank, rk)
  below((i + 1 : U32), (j + 1 : U32), Bool.pick(U32, pick, j, old), Bool.pick(U32, pick, rank, rk), Bool.pick(Points(), pick, set, best),
    next.pos(base, j, i, len, pos, A.lt.nat(i, len, in)),
    choose(pick, t, len, base, j, set, old, best, here(t, len, base, j, i, set, pos, in, hd), before), rest)

def collect(+l: Lit.Literal(), +t: T.Tree<U32>, +len: U32, +base: U32, +i: U32, +j: U32,
    +old: U32, +rk: U32, +best: Points(), pos: position(base, j, i), before: Chosen<t, len, base, eq.selected(old, best)>,
    h: {Lit.spells(l, t, len, i) == True{} : Bool}) -> Chosen<t, len, base, R.lit.anchor(l, True{}, j, old, rk, best)>:
  match l:
    case Nil{}:
      before
    case Con{+set, +tail}:
      collect.step(t, len, base, i, j, set, tail, old, rk, best, pos, before, front(t, len, i, set, tail, h),
        i2 => j2 => o2 => r2 => b2 => ep => sel => hs => collect(tail, t, len, base, i2, j2, o2, r2, b2, ep, sel, hs))

def initial(+set: Points(), +tail: Lit.Literal(), +t: T.Tree<U32>, +len: U32, +base: U32,
    h: Front(t, len, base, set, tail)) ->
    Chosen<t, len, base, R.lit.anchor(set <> tail, True{}, 0, 0, 10, Nil{})>:
  (+in, (hd, rest)) = h
  +r = R.set.rank(set, True{}, 0)
  %Equal.sym(Bool, U32.is_lt(r, 10), True{}, Rank.set(set, 0, {==})) :
    Chosen<t, len, base, R.lit.anchor(tail, True{}, 1, Bool.pick(U32, _, 0, 0), Bool.pick(U32, _, r, 10), Bool.pick(Points(), _, set, Nil{}))>
  collect(tail, t, len, base, (base + 1 : U32), 1, 0, r, set,
    next.pos(base, 0, base, len, {==}, A.lt.nat(base, len, in)), here(t, len, base, 0, base, set, {==}, in, hd), rest)

def select(+set: Points(), +tail: Lit.Literal(), +t: T.Tree<U32>, +len: U32, +base: U32,
    h: {Lit.spells(set <> tail, t, len, base) == True{} : Bool}) ->
    Chosen<t, len, base, R.lit.anchor(set <> tail, True{}, 0, 0, 10, Nil{})>:
  initial(set, tail, t, len, base, front(t, len, base, set, tail, h))

def anchor.offset(a: R.Anc) -> U32:
  R.Anc{off, _, _, _} = a
  off

type Confirmed<-t: T.Tree<U32>, -len: U32, -base: U32, -anc: R.Anc> is Data:
  Confirmed{at: U32, pos: position(base, anchor.offset(anc), at), in: N.lt(U32.to_nat(at), U32.to_nat(len)),
    member: M.Member(M.anchor.set(anc), Packed.peek(t, at)), spell: {Lit.at(anc, t, len, at) == True{} : Bool}}

def sees(+t: T.Tree<U32>, +len: U32, +base: U32, +off: U32, +at: U32, +set: Points(), +l: Lit.Literal(),
    +pos: position(base, off, at), h: {Lit.spells(l, t, len, base) == True{} : Bool}) ->
    {Lit.at(R.anc.of(eq.selected(off, set), l), t, len, at) == True{} : Bool}:
  +fits = A.u32.le(off, at, Boundary.before(base, off, at, pos))
  +same = Boundary.delta(at, off, base, pos)
  %Equal.sym(Bool, U32.is_le(off, at), True{}, fits) : {_ && Lit.spells(l, t, len, (at - off : U32)) == True{} : Bool}
  %Equal.sym(U32, (at - off : U32), base, same) : {Lit.spells(l, t, len, _) == True{} : Bool}
  h

def confirm(+t: T.Tree<U32>, +len: U32, +base: U32, +l: Lit.Literal(), -p: Selection(),
    h: {Lit.spells(l, t, len, base) == True{} : Bool}, chosen: Chosen<t, len, base, p>) ->
    Confirmed<t, len, base, R.anc.of(p, l)>:
  Chosen{+off, +set, +at, pick, +pos, in, member} = chosen
  %Equal.sym(Selection(), p, eq.selected(off, set), pick) : Confirmed<t, len, base, R.anc.of(_, l)>
  Confirmed{at, pos, in, member, sees(t, len, base, off, at, set, l, pos, h)}

def generated(+set: Points(), +tail: Lit.Literal(), +t: T.Tree<U32>, +len: U32, +base: U32,
    +h: {Lit.spells(set <> tail, t, len, base) == True{} : Bool}) ->
    Confirmed<t, len, base, R.lit.anc(set <> tail, True{})>:
  +l : Lit.Literal() = set <> tail
  confirm(t, len, base, l, R.lit.anchor(l, True{}, 0, 0, 10, Nil{}), h, select(set, tail, t, len, base, h))
