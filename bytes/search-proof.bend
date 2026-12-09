# First-match semantics for the published byte search used by HTTP framing.
import Base
import ./hub-proof.bend as Hub
import ./canonical-model.bend as Model
import ./append-proof.bend as Packed
import ./reverse-proof.bend as Reverse
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ./bytes.bend as Bytes
import bend-kit-bytes@0.3.3.3/bytes.bend as Linked
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool
# Read an index inside the visible prefix, never from the padding.
def take_byte(+s: String, k: Nat, i: Nat, h: MNat.lt(i, k)) ->
    {Model.byte_at(Model.take_s(k, s), i) == Model.byte_at(s, i) : U32}:
  match s k i:
    case SNil{} 0n 0n:
      {==}
    case SNil{} 0n 1n+p:
      {==}
    case SNil{} 1n+q 0n:
      {==}
    case SNil{} 1n+q 1n+p:
      {==}
    case SCon{h0, t} 0n _:
      Empty.absurd({Model.byte_at(Model.take_s(0n, s), i) == Model.byte_at(s, i) : U32}, MNat.lt_zero(i)(h))
    case SCon{Chr{c}, t} 1n+q 0n:
      {==}
    case SCon{Chr{c}, t} 1n+q 1n+p:
      take_byte(t, q, p, h)

def visible(+len: U32, +t: Tree.Tree<U32>) -> String:
  Model.take_s(U32.to_nat(len), Model.bytes_of(t))

def index(+len: U32, +t: Tree.Tree<U32>, +i: U32, sh: Bound.shape(Bytes.depth(Bytes.words(len)), Packed.as_bits(t)),
    +limit: Nat, +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +inside: MNat.lt(U32.to_nat(i), U32.to_nat(len))) ->
    {Packed.peek(t, i) == Model.byte_at(visible(len, t), U32.to_nat(i)) : U32}:
  +d = Bytes.depth(Bytes.words(len))
  +pos = U32.to_nat(i)
  +cap = Nat.mul(Lemmas.pow2(d), 4n)
  +in_cap = MNat.lt_of_lt_of_le(pos, U32.to_nat(len), cap, inside, Reverse.cap_of(len, limit, size, fits))
  Equal.trans(U32, Packed.peek(t, i), Model.byte_at(Model.bytes_of(t), pos), Model.byte_at(visible(len, t), pos),
    Model.peek_bytes(d, t, i, Nat.is_lt(pos, Model.half_bytes(d)), {==}, Model.triple(d, t, sh), Reverse.depth_of(len, limit, size, fits), in_cap),
    Equal.sym(U32, Model.byte_at(visible(len, t), pos), Model.byte_at(Model.bytes_of(t), pos), take_byte(Model.bytes_of(t), U32.to_nat(len), pos, inside)))

# Callers check that the complete needle fits before comparing the window.
def window(+needle: String, +s: String, +i: Nat) -> Bool:
  match needle:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      Bool.and(U32.is_eq(Model.byte_at(s, i), c), window(t, s, 1n+i))


def window_tree(+needle: String, +len: U32, +t: Tree.Tree<U32>, +i: U32,
    +canonical: {Bytes.canonical.go(Bytes.depth(Bytes.words(len)), Tree.reify(U32, t), len) == True{} : Bool}, +limit: Nat,
    +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.le(Nat.add(String.length(needle), U32.to_nat(i)), U32.to_nat(len))) ->
    {Hub.find_match(needle, t, i) == window(needle, visible(len, t), U32.to_nat(i)) : Bool}:
  match needle:
    case SNil{}:
      {==}
    case SCon{Chr{c}, +tail}:
      +d = Bytes.depth(Bytes.words(len))
      +p = U32.to_nat(i)
      +n = U32.to_nat(len)
      +k = String.length(tail)
      +j = U32.add(i, 1)
      +r : MNat.le(1n+Nat.add(k, p), n) = room
      +ij : MNat.le(1n+p, 1n+Nat.add(k, p)) = Packed.le_add_left(p, k)
      +jlen = MNat.le_trans(1n+p, 1n+Nat.add(k, p), n, ij, r)
      +jlimit = MNat.lt_of_le_of_lt(1n+p, Nat.add(n, 3n), limit,
        MNat.le_trans(1n+p, n, Nat.add(n, 3n), jlen, MNat.le_add_right(n, 3n)), size)
      +ej = Packed.add_one_nat(i, MNat.lt_of_lt_of_le(1n+p, limit, Lemmas.pow2(32n), jlimit, fits))
      +ei = index(len, t, i, Reverse.shape_of_canon(d, t, len, canonical), limit, size, fits, MNat.lt_of_lt_of_le(p, 1n+p, n, MNat.lt_succ_self(p), jlen))
      +step : MNat.le(Nat.add(k, U32.to_nat(j)), n) = (
        %Equal.sym(Nat, U32.to_nat(j), 1n+p, ej) : MNat.le(Nat.add(k, _), n)
        %MNat.add_succ_sym(k, p) : MNat.le(_, n)
        r)
      %Equal.sym(U32, Packed.peek(t, i), Model.byte_at(visible(len, t), p), ei) :
        {Bool.and(U32.is_eq(_, c), Hub.find_match(tail, t, j)) ==
          Bool.and(U32.is_eq(Model.byte_at(visible(len, t), p), c), window(tail, visible(len, t), 1n+p)) : Bool}
      %ej :
        {Bool.and(U32.is_eq(Model.byte_at(visible(len, t), p), c), Hub.find_match(tail, t, j)) ==
          Bool.and(U32.is_eq(Model.byte_at(visible(len, t), p), c), window(tail, visible(len, t), _)) : Bool}
      %Equal.sym(Bool, Hub.find_match(tail, t, j), window(tail, visible(len, t), U32.to_nat(j)),
          window_tree(tail, len, t, j, canonical, limit, size, fits, step)) :
        {Bool.and(U32.is_eq(Model.byte_at(visible(len, t), p), c), _) ==
          Bool.and(U32.is_eq(Model.byte_at(visible(len, t), p), c), window(tail, visible(len, t), U32.to_nat(j))) : Bool}
      {==}

def position(m: Maybe<&2, U32>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{i}:
      Some{U32.to_nat(i)}

# Check each candidate in order, including the end of the range.
def first(f: Nat, hit: Bool, +needle: String, +s: String, +i: Nat) -> Maybe<&2, Nat>:
  match f hit:
    case _ True{}:
      Some{i}
    case 0n False{}:
      None{}
    case 1n+p False{}:
      first(p, window(needle, s, 1n+i), needle, s, 1n+i)

def advance_room(+f: Nat, +k: Nat, +i: Nat) ->
    {Nat.add(f, Nat.add(k, 1n+i)) == 1n+Nat.add(f, Nat.add(k, i)) : Nat}:
  %MNat.add_succ_sym(k, i) : {Nat.add(f, _) == 1n+Nat.add(f, Nat.add(k, i)) : Nat}
  MNat.add_succ(f, Nat.add(k, i))

def first_tree(f: Nat, hit: Bool, +needle: String, +len: U32, +t: Tree.Tree<U32>, +i: U32,
    +canonical: {Bytes.canonical.go(Bytes.depth(Bytes.words(len)), Tree.reify(U32, t), len) == True{} : Bool}, +limit: Nat,
    +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.le(Nat.add(f, Nat.add(String.length(needle), U32.to_nat(i))), U32.to_nat(len))) ->
    {position(Hub.find_index(f, hit, t, needle, i, True{})) ==
      first(f, hit, needle, visible(len, t), U32.to_nat(i)) : Maybe<&2, Nat>}:
  match f hit:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+ +p False{}:
      +n = U32.to_nat(len)
      +j = U32.to_nat(i)
      +k = String.length(needle)
      +z = U32.add(i, 1)
      +h0 = MNat.le_trans(j, Nat.add(k, j), Nat.add(p, Nat.add(k, j)),
        Packed.le_add_left(j, k), Packed.le_add_left(Nat.add(k, j), p))
      +h1 : MNat.le(1n+j, 1n+Nat.add(p, Nat.add(k, j))) = h0
      +hn = MNat.le_trans(1n+j, 1n+Nat.add(p, Nat.add(k, j)), n, h1, room)
      +hi = MNat.lt_of_le_of_lt(1n+j, Nat.add(n, 3n), limit,
        MNat.le_trans(1n+j, n, Nat.add(n, 3n), hn, MNat.le_add_right(n, 3n)), size)
      +e = Packed.add_one_nat(i, MNat.lt_of_lt_of_le(1n+j, limit, Lemmas.pow2(32n), hi, fits))
      +next : MNat.le(Nat.add(p, Nat.add(k, U32.to_nat(z))), n) = (
        %Equal.sym(Nat, U32.to_nat(z), 1n+j, e) : MNat.le(Nat.add(p, Nat.add(k, _)), n)
        %Equal.sym(Nat, Nat.add(p, Nat.add(k, 1n+j)), 1n+Nat.add(p, Nat.add(k, j)), advance_room(p, k, j)) : MNat.le(_, n)
        room)
      +near = MNat.le_trans(Nat.add(k, U32.to_nat(z)), Nat.add(p, Nat.add(k, U32.to_nat(z))), n,
        Packed.le_add_left(Nat.add(k, U32.to_nat(z)), p), next)
      +h = window_tree(needle, len, t, z, canonical, limit, size, fits, near)
      %e : {position(Hub.find_index(p, Hub.find_match(needle, t, z), t, needle, z, True{})) ==
        first(p, window(needle, visible(len, t), _), needle, visible(len, t), _) : Maybe<&2, Nat>}
      %h : {position(Hub.find_index(p, Hub.find_match(needle, t, z), t, needle, z, True{})) ==
        first(p, _, needle, visible(len, t), U32.to_nat(z)) : Maybe<&2, Nat>}
      first_tree(p, Hub.find_match(needle, t, z), needle, len, t, z, canonical, limit, size, fits, next)

def first_range(short: Bool, past: Bool, +f: Nat, +needle: String, +s: String, +i: Nat) -> Maybe<&2, Nat>:
  match short past:
    case False{} False{}:
      first(f, window(needle, s, i), needle, s, i)
    case _ _:
      None{}

def seek(+s: String, +needle: String, +i: Nat) -> Maybe<&2, Nat>:
  +n = String.length(s)
  +m = String.length(needle)
  +last = Nat.sub(n, m)
  first_range(Nat.is_lt(n, m), Nat.is_lt(last, i), Nat.sub(last, i), needle, s, i)

def range_len(+n: Nat, +m: Nat, +i: Nat, m_ok: MNat.le(m, n), i_ok: MNat.le(i, Nat.sub(n, m))) ->
    {Nat.add(Nat.sub(Nat.sub(n, m), i), Nat.add(m, i)) == n : Nat}:
  +f = Nat.sub(Nat.sub(n, m), i)
  %MNat.add_comm(i, m) : {Nat.add(f, _) == n : Nat}
  %MNat.add_assoc(f, i, m) : {_ == n : Nat}
  %Equal.sym(Nat, Nat.add(f, i), Nat.sub(n, m), MNat.sub_add_cancel(Nat.sub(n, m), i, i_ok)) : {Nat.add(_, m) == n : Nat}
  MNat.sub_add_cancel(n, m, m_ok)

def visible_len(+len: U32, +t: Tree.Tree<U32>, sh: Bound.shape(Bytes.depth(Bytes.words(len)), Packed.as_bits(t)),
    +limit: Nat, size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {String.length(visible(len, t)) == U32.to_nat(len) : Nat}:
  +n = U32.to_nat(len)
  +d = Bytes.depth(Bytes.words(len))
  Model.length_take(n, Model.bytes_of(t),
    (%Equal.sym(Nat, String.length(Model.bytes_of(t)), Nat.mul(Lemmas.pow2(d), 4n), Model.len_bytes(d, t, sh)) :
      MNat.le(n, _); Reverse.cap_of(len, limit, size, fits)))

def first_room(+f: U32, +i: U32, +len: U32, +needle: String, +t: Tree.Tree<U32>,
    +canonical: {Bytes.canonical.go(Bytes.depth(Bytes.words(len)), Tree.reify(U32, t), len) == True{} : Bool}, +limit: Nat,
    +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.le(Nat.add(U32.to_nat(f), Nat.add(String.length(needle), U32.to_nat(i))), U32.to_nat(len))) ->
    {position(Hub.find_index(U32.to_nat(f), Hub.find_match(needle, t, i), t, needle, i, True{})) ==
      first(U32.to_nat(f), window(needle, visible(len, t), U32.to_nat(i)), needle, visible(len, t), U32.to_nat(i)) : Maybe<&2, Nat>}:
  +j = U32.to_nat(i)
  +k = Nat.add(String.length(needle), j)
  +s = visible(len, t)
  +near = MNat.le_trans(k, Nat.add(U32.to_nat(f), k), U32.to_nat(len), Packed.le_add_left(k, U32.to_nat(f)), room)
  %window_tree(needle, len, t, i, canonical, limit, size, fits, near) :
    {position(Hub.find_index(U32.to_nat(f), Hub.find_match(needle, t, i), t, needle, i, True{})) ==
      first(U32.to_nat(f), _, needle, s, j) : Maybe<&2, Nat>}
  first_tree(U32.to_nat(f), Hub.find_match(needle, t, i), needle, len, t, i, canonical, limit, size, fits, room)

def range_from(past: Bool, +len: U32, +m: U32, +i: U32, +t: Tree.Tree<U32>, +needle: String,
    +short_ok: MNat.le(U32.to_nat(m), U32.to_nat(len)),
    +ep: {U32.is_lt(U32.sub(len, m), i) == past : Bool},
    +em: {U32.to_nat(m) == String.length(needle) : Nat},
    +canonical: {Bytes.canonical.go(Bytes.depth(Bytes.words(len)), Tree.reify(U32, t), len) == True{} : Bool}, +limit: Nat,
    +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {position(Hub.find_tree_at(past, len, t, needle, i, U32.sub(U32.sub(len, m), i), True{})) ==
      first_range(False{}, past, Nat.sub(Nat.sub(U32.to_nat(len), U32.to_nat(m)), U32.to_nat(i)), needle, visible(len, t), U32.to_nat(i)) : Maybe<&2, Nat>}:
  match past:
    case True{}:
      {==}
    case False{}:
      +n = U32.to_nat(len)
      +k = U32.to_nat(m)
      +j = U32.to_nat(i)
      +s = visible(len, t)
      +last = U32.sub(len, m)
      +last_nat = Nat.sub(n, k)
      +f = U32.sub(last, i)
      +fn = Nat.sub(last_nat, j)
      +last_ok = Bound.u32_ge_bound(last, i, ep)
      +elast = Lemmas.u32_sub_nat(len, m, short_ok)
      +hj : MNat.le(j, last_nat) = (%elast : MNat.le(j, _); last_ok)
      +ef : {U32.to_nat(f) == fn : Nat} = (
        %elast : {U32.to_nat(f) == Nat.sub(_, j) : Nat}
        Lemmas.u32_sub_nat(last, i, last_ok))
      +r : MNat.le(Nat.add(U32.to_nat(f), Nat.add(String.length(needle), j)), n) = (
        %Equal.sym(Nat, U32.to_nat(f), fn, ef) : MNat.le(Nat.add(_, Nat.add(String.length(needle), j)), n)
        %em : MNat.le(Nat.add(fn, Nat.add(_, j)), n)
        %Equal.sym(Nat, Nat.add(fn, Nat.add(k, j)), n, range_len(n, k, j, short_ok, hj)) : MNat.le(_, n)
        MNat.le_refl(n))
      %ef : {position(Hub.find_index(U32.to_nat(f), Hub.find_match(needle, t, i), t, needle, i, True{})) ==
        first(_, window(needle, s, j), needle, s, j) : Maybe<&2, Nat>}
      first_room(f, i, len, needle, t, canonical, limit, size, fits, r)

def seek_tree(short: Bool, +len: U32, +m: U32, +i: U32, +t: Tree.Tree<U32>, +needle: String,
    +es: {U32.is_lt(len, m) == short : Bool}, +em: {U32.to_nat(m) == String.length(needle) : Nat},
    +canonical: {Bytes.canonical.go(Bytes.depth(Bytes.words(len)), Tree.reify(U32, t), len) == True{} : Bool}, +limit: Nat,
    +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {position(Hub.find_tree_at(Bool.or(short, U32.is_lt(U32.sub(len, m), i)), len, t, needle, i,
      U32.sub(U32.sub(len, m), i), True{})) == seek(visible(len, t), needle, U32.to_nat(i)) : Maybe<&2, Nat>}:
  match short:
    case True{}:
      +n = U32.to_nat(len)
      +k = U32.to_nat(m)
      +j = U32.to_nat(i)
      +s = visible(len, t)
      %Equal.sym(Nat, String.length(s), n,
          visible_len(len, t, Reverse.shape_of_canon(Bytes.depth(Bytes.words(len)), t, len, canonical), limit, size, fits)) :
        {None{} == first_range(Nat.is_lt(_, String.length(needle)), Nat.is_lt(Nat.sub(_, String.length(needle)), j),
          Nat.sub(Nat.sub(_, String.length(needle)), j), needle, s, j) : Maybe<&2, Nat>}
      %em : {None{} == first_range(Nat.is_lt(n, _), Nat.is_lt(Nat.sub(n, _), j),
        Nat.sub(Nat.sub(n, _), j), needle, s, j) : Maybe<&2, Nat>}
      %Lemmas.u32_is_lt_nat(len, m) : {None{} == first_range(_, Nat.is_lt(Nat.sub(n, k), j),
        Nat.sub(Nat.sub(n, k), j), needle, s, j) : Maybe<&2, Nat>}
      %Equal.sym(Bool, U32.is_lt(len, m), True{}, es) : {None{} == first_range(_, Nat.is_lt(Nat.sub(n, k), j),
        Nat.sub(Nat.sub(n, k), j), needle, s, j) : Maybe<&2, Nat>}
      {==}
    case False{}:
      +n = U32.to_nat(len)
      +k = U32.to_nat(m)
      +j = U32.to_nat(i)
      +s = visible(len, t)
      +last = U32.sub(len, m)
      +f = U32.sub(last, i)
      +fn = Nat.sub(Nat.sub(n, k), j)
      +short_ok = Bound.u32_ge_bound(len, m, es)
      %Equal.sym(Nat, String.length(s), n,
          visible_len(len, t, Reverse.shape_of_canon(Bytes.depth(Bytes.words(len)), t, len, canonical), limit, size, fits)) :
        {position(Hub.find_tree_at(U32.is_lt(last, i), len, t, needle, i, f, True{})) ==
          first_range(Nat.is_lt(_, String.length(needle)), Nat.is_lt(Nat.sub(_, String.length(needle)), j),
            Nat.sub(Nat.sub(_, String.length(needle)), j), needle, s, j) : Maybe<&2, Nat>}
      %em : {position(Hub.find_tree_at(U32.is_lt(last, i), len, t, needle, i, f, True{})) ==
        first_range(Nat.is_lt(n, _), Nat.is_lt(Nat.sub(n, _), j), Nat.sub(Nat.sub(n, _), j), needle, s, j) : Maybe<&2, Nat>}
      %Lemmas.u32_is_lt_nat(len, m) : {position(Hub.find_tree_at(U32.is_lt(last, i), len, t, needle, i, f, True{})) ==
        first_range(_, Nat.is_lt(Nat.sub(n, k), j), fn, needle, s, j) : Maybe<&2, Nat>}
      %Equal.sym(Bool, U32.is_lt(len, m), False{}, es) :
        {position(Hub.find_tree_at(U32.is_lt(last, i), len, t, needle, i, f, True{})) ==
          first_range(_, Nat.is_lt(Nat.sub(n, k), j), fn, needle, s, j) : Maybe<&2, Nat>}
      %Lemmas.u32_sub_nat(len, m, short_ok) : {position(Hub.find_tree_at(U32.is_lt(last, i), len, t, needle, i, f, True{})) ==
        first_range(False{}, Nat.is_lt(_, j), fn, needle, s, j) : Maybe<&2, Nat>}
      %Lemmas.u32_is_lt_nat(last, i) : {position(Hub.find_tree_at(U32.is_lt(last, i), len, t, needle, i, f, True{})) ==
        first_range(False{}, _, fn, needle, s, j) : Maybe<&2, Nat>}
      range_from(U32.is_lt(last, i), len, m, i, t, needle, short_ok, {==}, em, canonical, limit, size, fits)

def result(r: Linked.Bytes & Maybe<&2, U32>) -> Maybe<&2, Nat>:
  (b, m) = r
  position(m)

def seek_linked_tree(+len: U32, +t: Tree.Tree<U32>, +needle: String, +i: U32,
    +canonical: {Bytes.canonical.go(Bytes.depth(Bytes.words(len)), Tree.reify(U32, t), len) == True{} : Bool}, +limit: Nat,
    +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +needle_fits: MNat.lt(String.length(needle), limit)) ->
    {result(Linked.find.from(Linked.Bytes{len, Tree.reify(U32, t)}, needle, i)) ==
      seek(Linked.to_string(Linked.Bytes{len, Tree.reify(U32, t)}), needle, U32.to_nat(i)) : Maybe<&2, Nat>}:
  +d = Bytes.depth(Bytes.words(len))
  +n = U32.to_nat(len)
  +m = Linked.count(needle, 0)
  +j = U32.to_nat(i)
  +s = visible(len, t)
  +eln : MNat.lt(n, Lemmas.pow2(32n)) = Lemmas.u32_to_nat_lt(len)
  +em : {U32.to_nat(m) == String.length(needle) : Nat} = (
    %Hub.count(needle, 0) : {U32.to_nat(_) == String.length(needle) : Nat}
    %MNat.add_zero(String.length(needle)) : {U32.to_nat(Bytes.count(needle, 0)) == _ : Nat}
    Packed.count_nat(needle, 0, limit, fits,
      (%Equal.sym(Nat, Nat.add(String.length(needle), 0n), String.length(needle), MNat.add_zero(String.length(needle))) : MNat.lt(_, limit); needle_fits)))
  +es = Equal.trans(String, Linked.to_string(Linked.Bytes{len, Tree.reify(U32, t)}), Packed.to_string(len, t), s,
    Hub.to_string.tree(len, t), Reverse.to_string_take(d, t, len, Reverse.shape_of_canon(d, t, len, canonical),
      Reverse.depth_of(len, limit, size, fits), Reverse.cap_of(len, limit, size, fits), eln))
  %Equal.sym(Linked.Bytes & Maybe<&2, U32>, Linked.find.from(Linked.Bytes{len, Tree.reify(U32, t)}, needle, i),
      (Linked.Bytes{len, Tree.reify(U32, t)}, Hub.find_from_tree(len, t, needle, i)), Hub.find_from_bridge(len, t, needle, i)) :
    {result(_) == seek(Linked.to_string(Linked.Bytes{len, Tree.reify(U32, t)}), needle, j) : Maybe<&2, Nat>}
  %Equal.sym(String, Linked.to_string(Linked.Bytes{len, Tree.reify(U32, t)}), s, es) :
    {position(Hub.find_from_tree(len, t, needle, i)) == seek(_, needle, j) : Maybe<&2, Nat>}
  seek_tree(U32.is_lt(len, m), len, m, i, t, needle, {==}, em, canonical, limit, size, fits)
