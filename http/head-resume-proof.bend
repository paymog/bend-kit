import Base
import ./pure.bend as Http
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/search-proof.bend as Search
import ../bytes/search-resume-proof.bend as Resume
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

# Kept separate from the search result: the buffer is unchanged by a search.
def Buf(+n: U32, t: Tree.Tree<U32>) -> Bytes.Bytes:
  Bytes.Bytes{n, Tree.reify(U32, t)}

def Canon(+n: U32, t: Tree.Tree<U32>) -> Data:
  {Local.canonical(Local.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool}

def canonical_shape(+n: U32, +t: Tree.Tree<U32>, canon: Canon(n, t)) ->
    {Local.canonical.go(Local.depth(Local.words(n)), Tree.reify(U32, t), n) == True{} : Bool}:
  MBool.eq_true_of_and_right(U32.is_le(n, 4294967292), Local.canonical.go(Local.depth(Local.words(n)), Tree.reify(U32, t), n), canon)

def Bounded(+n: U32, +limit: Nat) -> Data:
  MNat.lt(Nat.add(U32.to_nat(n), 3n), limit)

def start_nat_if(short: Bool, +n: U32, h: {U32.is_lt(n, 3) == short : Bool}) ->
    {U32.to_nat(Bool.pick(U32, short, 0, (n - 3 : U32))) == Nat.sub(U32.to_nat(n), 3n) : Nat}:
  match short:
    case True{}:
      +h0 : MNat.lt(U32.to_nat(n), 3n) = (%Lemmas.u32_is_lt_nat(n, 3) : {_ == True{} : Bool}; h)
      Equal.sym(Nat, Nat.sub(U32.to_nat(n), 3n), 0n, MNat.sub_eq_zero_of_le(U32.to_nat(n), 3n, MNat.le_of_lt(U32.to_nat(n), 3n, h0)))
    case False{}:
      +h0 : {Nat.is_lt(U32.to_nat(n), 3n) == False{} : Bool} = (%Lemmas.u32_is_lt_nat(n, 3) : {_ == False{} : Bool}; h)
      Lemmas.u32_sub_nat(n, 3, MNat.le_of_not_lt(U32.to_nat(n), 3n, h0))

def start_nat(+n: U32) -> {U32.to_nat(Http.head.resume(n)) == Nat.sub(U32.to_nat(n), 3n) : Nat}:
  start_nat_if(U32.is_lt(n, 3), n, {==})

def restore(m: Maybe<&2, Nat>) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{i}:
      Some{U32.from_nat(i)}

def restore_position(+m: Maybe<&2, U32>) -> {restore(Search.position(m)) == m : Maybe<&2, U32>}:
  match m:
    case None{}:
      {==}
    case Some{+i}:
      Equal.cong(U32, Maybe<&2, U32>, j => Some{j}, U32.from_nat(U32.to_nat(i)), i, Lemmas.u32_from_to_nat(i))

def position_inj(+l: Maybe<&2, U32>, +r: Maybe<&2, U32>, e: {Search.position(l) == Search.position(r) : Maybe<&2, Nat>}) ->
    {l == r : Maybe<&2, U32>}:
  %restore_position(l) : {_ == r : Maybe<&2, U32>}
  %restore_position(r) : {restore(Search.position(l)) == _ : Maybe<&2, U32>}
  Equal.cong(Maybe<&2, Nat>, Maybe<&2, U32>, restore, Search.position(l), Search.position(r), e)

def same_find(+n: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32,
    e: {Search.result(Bytes.find.from(Buf(n, t), Http.head.blank(), i)) ==
      Search.result(Bytes.find.from(Buf(n, t), Http.head.blank(), j)) : Maybe<&2, Nat>}) ->
    {Bytes.find.from(Buf(n, t), Http.head.blank(), i) == Bytes.find.from(Buf(n, t), Http.head.blank(), j) : Bytes.Bytes & Maybe<&2, U32>}:
  +needle = Http.head.blank()
  +a = Hub.find_from_tree(n, t, needle, i)
  +b = Hub.find_from_tree(n, t, needle, j)
  +fi = Hub.find_from_bridge(n, t, needle, i)
  +fj = Hub.find_from_bridge(n, t, needle, j)
  +m : {Search.position(a) == Search.position(b) : Maybe<&2, Nat>} = (
    %fi : {Search.result(_) == Search.position(b) : Maybe<&2, Nat>}
    %fj : {Search.result(Bytes.find.from(Buf(n, t), needle, i)) == Search.result(_) : Maybe<&2, Nat>}
    e)
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Buf(n, t), needle, i), (Buf(n, t), a), fi) :
    {_ == Bytes.find.from(Buf(n, t), needle, j) : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(Buf(n, t), needle, j), (Buf(n, t), b), fj) :
    {(Buf(n, t), a) == _ : Bytes.Bytes & Maybe<&2, U32>}
  Equal.cong(Maybe<&2, U32>, Bytes.Bytes & Maybe<&2, U32>, x => (Buf(n, t), x), a, b, position_inj(a, b, m))

def resume_find(+n: U32, +t: Tree.Tree<U32>, +old: U32, +prefix: String, +tail: String,
    +limit: Nat, +canon: Canon(n, t), +size: Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.lt(String.length(Http.head.blank()), limit),
    length: {String.length(prefix) == U32.to_nat(old) : Nat},
    visible: {Bytes.to_string(Buf(n, t)) == prefix ++ tail : String},
    none: {Search.seek(prefix, Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Bytes.find.from(Buf(n, t), Http.head.blank(), 0) ==
      Bytes.find.from(Buf(n, t), Http.head.blank(), Http.head.resume(old)) : Bytes.Bytes & Maybe<&2, U32>}:
  +needle = Http.head.blank()
  +i = Http.head.resume(old)
  +s = Bytes.to_string(Buf(n, t))
  +shape = canonical_shape(n, t, canon)
  +a = Search.seek_linked_tree(n, t, needle, 0, shape, limit, size, fits, room)
  +b = Search.seek_linked_tree(n, t, needle, i, shape, limit, size, fits, room)
  +e : {Search.result(Bytes.find.from(Buf(n, t), needle, 0)) == Search.result(Bytes.find.from(Buf(n, t), needle, i)) : Maybe<&2, Nat>} = (
    %Equal.sym(Maybe<&2, Nat>, Search.result(Bytes.find.from(Buf(n, t), needle, 0)), Search.seek(s, needle, 0n), a) :
      {_ == Search.result(Bytes.find.from(Buf(n, t), needle, i)) : Maybe<&2, Nat>}
    %Equal.sym(Maybe<&2, Nat>, Search.result(Bytes.find.from(Buf(n, t), needle, i)), Search.seek(s, needle, U32.to_nat(i)), b) :
      {Search.seek(s, needle, 0n) == _ : Maybe<&2, Nat>}
    %Equal.sym(String, s, prefix ++ tail, visible) :
      {Search.seek(_, needle, 0n) == Search.seek(_, needle, U32.to_nat(i)) : Maybe<&2, Nat>}
    %Equal.sym(Nat, U32.to_nat(i), Nat.sub(U32.to_nat(old), 3n), start_nat(old)) :
      {Search.seek(prefix ++ tail, needle, 0n) == Search.seek(prefix ++ tail, needle, _) : Maybe<&2, Nat>}
    %length : {Search.seek(prefix ++ tail, needle, 0n) == Search.seek(prefix ++ tail, needle, Nat.sub(_, 3n)) : Maybe<&2, Nat>}
    Resume.resume(3n, needle, prefix, tail, {==}, none))
  same_find(n, t, 0, i, e)

def response(+head: Bool, +k: U32, +n: U32, +t: Tree.Tree<U32>, +old: U32, +prefix: String, +tail: String,
    +limit: Nat, canon: Canon(n, t), size: Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit),
    length: {String.length(prefix) == U32.to_nat(old) : Nat},
    visible: {Bytes.to_string(Buf(n, t)) == prefix ++ tail : String},
    none: {Search.seek(prefix, Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.hs.step(head, Http.HsSeek{Buf(n, t), 0, k}) == Http.hs.step(head, Http.HsSeek{Buf(n, t), Http.head.resume(old), k}) : Http.Hs}:
  +needle = Http.head.blank()
  +i = Http.head.resume(old)
  Equal.cong(Bytes.Bytes & Maybe<&2, U32>, Http.Hs, r => Http.hs.seek(head, k, n, r),
    Bytes.find.from(Buf(n, t), needle, 0), Bytes.find.from(Buf(n, t), needle, i),
    resume_find(n, t, old, prefix, tail, limit, canon, size, fits, room, length, visible, none))

def request(+max: Nat, +headers: U32, +n: U32, +t: Tree.Tree<U32>, +old: U32, +prefix: String, +tail: String,
    +limit: Nat, canon: Canon(n, t), size: Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.lt(String.length(Http.head.blank()), limit),
    length: {String.length(prefix) == U32.to_nat(old) : Nat},
    visible: {Bytes.to_string(Buf(n, t)) == prefix ++ tail : String},
    none: {Search.seek(prefix, Http.head.blank(), 0n) == None{} : Maybe<&2, Nat>}) ->
    {Http.sv.head.at(max, headers, 0, Buf(n, t)) == Http.sv.head.at(max, headers, Http.head.resume(old), Buf(n, t)) : Http.Turn}:
  +needle = Http.head.blank()
  +i = Http.head.resume(old)
  Equal.cong(Bytes.Bytes & Maybe<&2, U32>, Http.Turn, r => Http.sv.seek(max, headers, n, r),
    Bytes.find.from(Buf(n, t), needle, 0), Bytes.find.from(Buf(n, t), needle, i),
    resume_find(n, t, old, prefix, tail, limit, canon, size, fits, room, length, visible, none))
