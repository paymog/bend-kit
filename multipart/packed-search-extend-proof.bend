import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as Model
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/search-proof.bend as Search
import ../bytes/find-proof.bend as Block
import ./packed-append-proof.bend as Bytes
import ./packed-find-proof.bend as Find
import ./search-extend-proof.bend as Extend

def CanonTree(+n: U32, +t: Tree.Tree<U32>) -> Data:
  {Local.canonical.go(Local.depth(Local.words(n)), Tree.reify(U32, t), n) == True{} : Bool}

def shape(+n: U32, +t: Tree.Tree<U32>, h: Bytes.Canonical(Bytes.View{n, t})) -> CanonTree(n, t):
  Model.and_right(U32.is_le(n, 4294967292), Local.canonical.go(Local.depth(Local.words(n)), Tree.reify(U32, t), n), h)

def seek(v: Bytes.View, +needle: String, +bound: Nat, valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound),
    wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(needle), bound)) ->
    {Search.result(B.find(Bytes.wire(v), needle)) == Search.seek(Bytes.observe(v), needle, 0n) : Maybe<&2, Nat>}:
  Bytes.View{+n, +t} = v
  %Equal.sym(String, Bytes.observe(Bytes.View{n, t}), B.to_string(Bytes.wire(Bytes.View{n, t})), Equal.sym(String, B.to_string(Bytes.wire(Bytes.View{n, t})), Bytes.observe(Bytes.View{n, t}), Hub.to_string.same(n, t))) :
    {Search.result(B.find(Bytes.wire(Bytes.View{n, t}), needle)) == Search.seek(_, needle, 0n) : Maybe<&2, Nat>}
  %Block.from_zero(n, t, needle) : {Search.result(_) == Search.seek(B.to_string(Bytes.wire(Bytes.View{n, t})), needle, 0n) : Maybe<&2, Nat>}
  Search.seek_linked_tree(n, t, needle, 0, shape(n, t, valid), bound, room, wide, nf)

def seek_hit(+v: Bytes.View, +needle: String, +i: U32,
    e: {B.find(Bytes.wire(v), needle) == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>},
    h: {Search.result(B.find(Bytes.wire(v), needle)) == Search.seek(Bytes.observe(v), needle, 0n) : Maybe<&2, Nat>}) ->
    {Search.seek(Bytes.observe(v), needle, 0n) == Some{U32.to_nat(i)} : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, Search.seek(Bytes.observe(v), needle, 0n), Search.result(B.find(Bytes.wire(v), needle)), Some{U32.to_nat(i)},
    Equal.sym(Maybe<&2, Nat>, Search.result(B.find(Bytes.wire(v), needle)), Search.seek(Bytes.observe(v), needle, 0n), h),
    Equal.cong(B.Bytes & Maybe<&2, U32>, Maybe<&2, Nat>, Search.result, B.find(Bytes.wire(v), needle), (Bytes.wire(v), Some{i}), e))

def hit(v: Bytes.View, +needle: String, +i: U32, +bound: Nat, valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound),
    wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(needle), bound), found: {Search.seek(Bytes.observe(v), needle, 0n) == Some{U32.to_nat(i)} : Maybe<&2, Nat>}) ->
    {B.find(Bytes.wire(v), needle) == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>}:
  Bytes.View{+n, +t} = v
  +p : Bytes.View = Bytes.View{n, t}
  +h = Find.find(n, t, needle, bound, shape(n, t, valid), room, wide, nf)
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(p), needle), (Bytes.wire(p), Find.from_found(Search.seek(B.to_string(Bytes.wire(p)), needle, 0n))), h) :
    {_ == (Bytes.wire(p), Some{i}) : B.Bytes & Maybe<&2, U32>}
  %Equal.sym(String, B.to_string(Bytes.wire(p)), Bytes.observe(p), Hub.to_string.same(n, t)) :
    {(Bytes.wire(p), Find.from_found(Search.seek(_, needle, 0n))) == (Bytes.wire(p), Some{i}) : B.Bytes & Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, Nat>, Search.seek(Bytes.observe(p), needle, 0n), Some{U32.to_nat(i)}, found) :
    {(Bytes.wire(p), Find.from_found(_)) == (Bytes.wire(p), Some{i}) : B.Bytes & Maybe<&2, U32>}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, L.u32_from_to_nat(i)) :
    {(Bytes.wire(p), Some{_}) == (Bytes.wire(p), Some{i}) : B.Bytes & Maybe<&2, U32>}
  {==}

def after_append(+a: Bytes.View, +b: Bytes.View, +i: U32, +needle: String, +bound: Nat, wide: N.le(bound, L.pow2(32n)),
    room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound), fit: N.le(String.length(needle), String.length(Bytes.observe(a))),
    nf: N.lt(String.length(needle), bound), found: {Search.seek(Bytes.observe(a), needle, 0n) == Some{U32.to_nat(i)} : Maybe<&2, Nat>},
    facts: Bytes.Facts(a, b)) -> {B.find(Bytes.wire(Bytes.append(a, b)), needle) == (Bytes.wire(Bytes.append(a, b)), Some{i}) : B.Bytes & Maybe<&2, U32>}:
  (len, (text, valid)) = facts
  +v = Bytes.append(a, b)
  hit(v, needle, i, bound, valid, (%Equal.sym(Nat, Bytes.count(v), Nat.add(Bytes.count(a), Bytes.count(b)), len) : Bytes.room(_, bound); room), wide, nf,
    (%Equal.sym(String, Bytes.observe(v), Bytes.observe(a) ++ Bytes.observe(b), text) : {Search.seek(_, needle, 0n) == Some{U32.to_nat(i)} : Maybe<&2, Nat>};
      Extend.extend(needle, Bytes.observe(a), Bytes.observe(b), U32.to_nat(i), fit, found)))

def stable(+a: Bytes.View, +b: Bytes.View, +i: U32, +needle: String, +bound: Nat, +wide: N.le(bound, L.pow2(32n)),
    +room: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(b)), bound), +ha: Bytes.Canonical(a), +hb: Bytes.Canonical(b),
    fit: N.le(String.length(needle), String.length(Bytes.observe(a))), +nf: N.lt(String.length(needle), bound),
    e: {B.find(Bytes.wire(a), needle) == (Bytes.wire(a), Some{i}) : B.Bytes & Maybe<&2, U32>}) ->
    {B.find(Bytes.wire(Bytes.append(a, b)), needle) == (Bytes.wire(Bytes.append(a, b)), Some{i}) : B.Bytes & Maybe<&2, U32>}:
  +a_room = Bytes.room_le(Bytes.count(a), Nat.add(Bytes.count(a), Bytes.count(b)), bound, N.le_add_right(Bytes.count(a), Bytes.count(b)), room)
  after_append(a, b, i, needle, bound, wide, room, fit, nf, seek_hit(a, needle, i, e, seek(a, needle, bound, ha, a_room, wide, nf)),
    Bytes.facts(a, b, bound, ha, hb, room, wide))

def miss(v: Bytes.View, +needle: String, +bound: Nat, valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound),
    wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(needle), bound), missed: {Search.seek(Bytes.observe(v), needle, 0n) == None{} : Maybe<&2, Nat>}) ->
    {B.find(Bytes.wire(v), needle) == (Bytes.wire(v), None{}) : B.Bytes & Maybe<&2, U32>}:
  Bytes.View{+n, +t} = v
  +p : Bytes.View = Bytes.View{n, t}
  h = Find.find(n, t, needle, bound, shape(n, t, valid), room, wide, nf)
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(p), needle), (Bytes.wire(p), Find.from_found(Search.seek(B.to_string(Bytes.wire(p)), needle, 0n))), h) :
    {_ == (Bytes.wire(p), None{}) : B.Bytes & Maybe<&2, U32>}
  %Equal.sym(String, B.to_string(Bytes.wire(p)), Bytes.observe(p), Hub.to_string.same(n, t)) :
    {(Bytes.wire(p), Find.from_found(Search.seek(_, needle, 0n))) == (Bytes.wire(p), None{}) : B.Bytes & Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, Nat>, Search.seek(Bytes.observe(p), needle, 0n), None{}, missed) :
    {(Bytes.wire(p), Find.from_found(_)) == (Bytes.wire(p), None{}) : B.Bytes & Maybe<&2, U32>}
  {==}

def starts(v: Bytes.View, +needle: String, +bound: Nat, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), +nf: N.lt(String.length(needle), bound), +fit: N.le(String.length(needle), Bytes.count(v))) ->
    {B.starts_with(Bytes.wire(v), needle) == (Bytes.wire(v), Search.window(needle, Bytes.observe(v), 0n)) : B.Bytes & Bool}:
  Bytes.View{+n, +t} = v
  +p : Bytes.View = Bytes.View{n, t}
  +k = String.length(needle)
  +m = B.count(needle, 0)
  +cnt : {U32.to_nat(m) == k : Nat} = (
    %Hub.count(needle, 0) : {U32.to_nat(_) == k : Nat}
    %N.add_zero(k) : {U32.to_nat(Local.count(needle, 0)) == _ : Nat}
    Packed.count_nat(needle, 0, bound, wide, (%Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : N.lt(_, bound); nf)))
  fits : {U32.is_le(m, n) == True{} : Bool} = (
    %Equal.sym(Bool, U32.is_le(m, n), Nat.is_le(U32.to_nat(m), U32.to_nat(n)), L.u32_is_le_nat(m, n)) : {_ == True{} : Bool}
    %Equal.sym(Nat, U32.to_nat(m), k, cnt) : N.le(_, U32.to_nat(n))
    fit)
  +span : N.le(Nat.add(k, 0n), U32.to_nat(n)) =
    (%Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : N.le(_, U32.to_nat(n)); fit)
  %Equal.sym(Bool, U32.is_le(m, n), True{}, fits) :
    {B.at.if(_, n, Tree.reify(U32, t), needle, 0) == (Bytes.wire(p), Search.window(needle, Bytes.observe(p), 0n)) : B.Bytes & Bool}
  %Equal.sym(Array<U32> & Bool, B.at(Tree.reify(U32, t), needle, 0), (Tree.reify(U32, t), Hub.find_match(needle, t, 0)), Hub.find_match_bridge(needle, t, 0)) :
    {B.at.fin(n, _) == (Bytes.wire(p), Search.window(needle, Bytes.observe(p), 0n)) : B.Bytes & Bool}
  %Equal.sym(String, Bytes.observe(p), Search.visible(n, t), Bytes.visible(n, t, bound, valid, room, wide)) :
    {(Bytes.wire(p), Hub.find_match(needle, t, 0)) == (Bytes.wire(p), Search.window(needle, _, 0n)) : B.Bytes & Bool}
  %Search.window_tree(needle, n, t, 0, shape(n, t, valid), bound, room, wide, span) :
    {(Bytes.wire(p), Hub.find_match(needle, t, 0)) == (Bytes.wire(p), _) : B.Bytes & Bool}
  {==}
