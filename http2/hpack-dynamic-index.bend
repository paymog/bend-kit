import Base
import ./hpack.bend as Hp
import ./hpack-index-proof.bend as Index
import ./hpack-match-proof.bend as Match
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def entries(st: Hp.State) -> List<&2, Hp.Field>:
  Hp.State{xs, used, capacity, allowed, pending, minimum} = st
  xs

def Modes(xs: List<&2, Hp.Field>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{field, tail}: {Match.mode(field) == 0 : U32} & Modes(tail)

def Lift(+xs: List<&2, Hp.Field>, +st: Hp.State, +offset: Nat) -> Type:
  @n: Nat -> @f: Hp.Field -> {Hp.table.at(xs, n) == Some{f} : Maybe<&2, Hp.Field>} ->
    {Hp.table.at(entries(st), Nat.add(offset, n)) == Some{f} : Maybe<&2, Hp.Field>}

def lift.tail(+field: Hp.Field, +tail: List<&2, Hp.Field>, +st: Hp.State, +offset: Nat,
    lift: Lift(Con{field, tail}, st, offset), +n: Nat, +f: Hp.Field, e: {Hp.table.at(tail, n) == Some{f} : Maybe<&2, Hp.Field>}) ->
    {Hp.table.at(entries(st), Nat.add(1n+offset, n)) == Some{f} : Maybe<&2, Hp.Field>}:
  %MNat.add_succ(offset, n) : {Hp.table.at(entries(st), _) == Some{f} : Maybe<&2, Hp.Field>}
  lift(1n+n, f, e)

def lookup.at(+i: U32, +st: Hp.State, +offset: Nat, +f: Hp.Field,
    large: {U32.is_le(i, 61) == False{} : Bool}, ix: {U32.to_nat(U32.sub(i, 62)) == offset : Nat},
    read: {Hp.table.at(entries(st), offset) == Some{f} : Maybe<&2, Hp.Field>}) ->
    {Hp.indexed(i, st) == Some{f} : Maybe<&2, Hp.Field>}:
  Hp.State{xs, used, capacity, allowed, pending, minimum} = st
  %Equal.sym(Bool, U32.is_le(i, 61), False{}, large) : {Hp.indexed.choose(_, i, xs) == Some{f} : Maybe<&2, Hp.Field>}
  %Equal.sym(Nat, U32.to_nat(U32.sub(i, 62)), offset, ix) : {Hp.table.at(xs, _) == Some{f} : Maybe<&2, Hp.Field>}
  read

def lookup(+i: U32, +st: Hp.State, +offset: Nat, +f: Hp.Field, +index: {U32.to_nat(i) == 62n+offset : Nat},
    read: {Hp.table.at(entries(st), offset) == Some{f} : Maybe<&2, Hp.Field>}) ->
    {Hp.indexed(i, st) == Some{f} : Maybe<&2, Hp.Field>}:
  +ge : MNat.le(62n, U32.to_nat(i)) = (%Equal.sym(Nat, U32.to_nat(i), 62n+offset, index) : MNat.le(62n, _); MNat.le_add_right(62n, offset))
  +large : {U32.is_le(i, 61) == False{} : Bool} = (
    %Lemmas.u32_cmp_nat_sym(i, 61) : {Cmp.is_le(_) == False{} : Bool}
    %Equal.sym(Nat, U32.to_nat(i), 62n+offset, index) : {Cmp.is_le(Nat.cmp(_, 61n)) == False{} : Bool}
    {==})
  +ix : {U32.to_nat(U32.sub(i, 62)) == offset : Nat} = (
    %Equal.sym(Nat, U32.to_nat(U32.sub(i, 62)), Nat.sub(U32.to_nat(i), 62n), Lemmas.u32_sub_nat(i, 62, ge)) : {_ == offset : Nat}
    %Equal.sym(Nat, U32.to_nat(i), 62n+offset, index) : {Nat.sub(_, 62n) == offset : Nat}
    MNat.sub_zero(offset))
  lookup.at(i, st, offset, f, large, ix, read)

def probe(hit: Bool, +i: U32, +exact: Bool, +st: Hp.State, +name: String, +value: String, +offset: Nat, +f: Hp.Field,
    +index: {U32.to_nat(i) == 62n+offset : Nat}, mode: {Match.mode(f) == 0 : U32},
    decided: {Bool.and(U32.is_ne(i, 0), Hp.field.matches(exact, f, name, value)) == hit : Bool},
    read: {Hp.table.at(entries(st), offset) == Some{f} : Maybe<&2, Hp.Field>}) -> Index.Probe(hit, i, exact, st, name, value):
  match hit:
    case False{}: Unit{}
    case True{}:
      +pos : MNat.lt(0n, U32.to_nat(i)) = (%Equal.sym(Nat, U32.to_nat(i), 62n+offset, index) : MNat.lt(0n, _); {==})
      (Index.nonzero(i, pos), (f, (lookup(i, st, offset, f, index, read),
        (MBool.eq_true_of_and_right(U32.is_ne(i, 0), Hp.field.matches(exact, f, name, value), decided), mode))))

def advance.eq(+i: U32, +offset: Nat, index: {U32.to_nat(i) == 62n+offset : Nat},
    added: {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}) ->
    {U32.to_nat(U32.add(i, 1)) == 63n+offset : Nat}:
  %index : {U32.to_nat(U32.add(i, 1)) == 1n+_ : Nat}
  added

def advance.room(+i: U32, +offset: Nat, +limit: Nat, index: {U32.to_nat(i) == 62n+offset : Nat},
    small: MNat.lt(63n+offset, limit)) -> MNat.lt(1n+U32.to_nat(i), limit):
  %Equal.sym(Nat, U32.to_nat(i), 62n+offset, index) : MNat.lt(1n+_, limit)
  small

def advance.inc(+i: U32, +limit: Nat, step: MNat.lt(1n+U32.to_nat(i), limit),
    width: MNat.le(limit, Lemmas.pow2(32n))) -> {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  Packed.add_one_nat(i, MNat.lt_of_lt_of_le(1n+U32.to_nat(i), limit, Lemmas.pow2(32n), step, width))

def advance(+i: U32, +offset: Nat, +k: Nat, +limit: Nat, width: MNat.le(limit, Lemmas.pow2(32n)),
    +index: {U32.to_nat(i) == 62n+offset : Nat}, end: MNat.lt(Nat.add(63n+offset, k), limit)) ->
    {U32.to_nat(U32.add(i, 1)) == 63n+offset : Nat}:
  +n : Nat = 63n+offset
  +small = MNat.lt_of_le_of_lt(n, Nat.add(n, k), limit, MNat.le_add_right(n, k), end)
  advance.eq(i, offset, index, advance.inc(i, limit, advance.room(i, offset, limit, index, small), width))

def accepted(xs: List<&2, Hp.Field>, +i: U32, +j: U32, +exact: Bool, +name: String, +value: String) ->
    {Hp.find.dynamic(xs, True{}, exact, j, name, value, i) == i : U32}:
  match xs:
    case Nil{}: {==}
    case Con{field, tail}: {==}

def select(hit: Bool, +field: Hp.Field, +tail: List<&2, Hp.Field>, +i: U32, +exact: Bool, +st: Hp.State, +name: String, +value: String,
    +offset: Nat, index: {U32.to_nat(i) == 62n+offset : Nat}, decided: {Bool.and(U32.is_ne(i, 0), Hp.field.matches(exact, field, name, value)) == hit : Bool},
    mode: {Match.mode(field) == 0 : U32}, lift: Lift(Con{field, tail}, st, offset),
    recurse: Lift(tail, st, 1n+offset) -> Index.Search(Hp.find.dynamic(tail, False{}, exact, U32.add(i, 1), name, value, i), exact, st, name, value)) ->
    Index.Search(Hp.find.dynamic(tail, hit, exact, U32.add(i, 1), name, value, i), exact, st, name, value):
  match hit:
    case True{}:
      %Equal.sym(U32, Hp.find.dynamic(tail, True{}, exact, U32.add(i, 1), name, value, i), i,
        accepted(tail, i, U32.add(i, 1), exact, name, value)) : Index.Search(_, exact, st, name, value)
      (True{}, probe(True{}, i, exact, st, name, value, offset, field, index, mode, decided,
        (%MNat.add_zero(offset) : {Hp.table.at(entries(st), _) == Some{field} : Maybe<&2, Hp.Field>}; lift(0n, field, {==}))))
    case False{}:
      recurse(n => f => e => lift.tail(field, tail, st, offset, lift, n, f, e))

def walk(+xs: List<&2, Hp.Field>, +i: U32, +exact: Bool, +st: Hp.State, +name: String, +value: String, +found: U32,
    +offset: Nat, +limit: Nat, +width: MNat.le(limit, Lemmas.pow2(32n)), +index: {U32.to_nat(i) == 62n+offset : Nat},
    bound: MNat.lt(Nat.add(62n+offset, List.length(&2, Hp.Field, xs)), limit), modes: Modes(xs), lift: Lift(xs, st, offset)) ->
    Index.Search(Hp.find.dynamic(xs, False{}, exact, i, name, value, found), exact, st, name, value):
  match xs:
    case Nil{}: (False{}, {==})
    case Con{+field, +tail}:
      (mode, rest) = modes
      +next = Bool.and(U32.is_ne(i, 0), Hp.field.matches(exact, field, name, value))
      +k = List.length(&2, Hp.Field, tail)
      +room : MNat.lt(Nat.add(63n+offset, k), limit) = (%MNat.add_succ(62n+offset, k) : MNat.lt(_, limit); bound)
      select(next, field, tail, i, exact, st, name, value, offset, index, {==}, mode, lift,
        later => walk(tail, U32.add(i, 1), exact, st, name, value, i, 1n+offset, limit, width,
          advance(i, offset, k, limit, width, index, room), room, rest, later))

def search(+exact: Bool, +st: Hp.State, +name: String, +value: String, +limit: Nat,
    bound: MNat.lt(62n+List.length(&2, Hp.Field, entries(st)), limit), width: MNat.le(limit, Lemmas.pow2(32n)), modes: Modes(entries(st))) ->
    Index.Search(Hp.find.dynamic(entries(st), False{}, exact, 62, name, value, 0), exact, st, name, value):
  walk(entries(st), 62, exact, st, name, value, 0, 0n, limit, width, {==}, bound, modes, n => f => e => e)

def fallback(+exact: Bool, +st: Hp.State, +name: String, +value: String, +found: U32,
    dynamic: Index.Search(Hp.find.dynamic(entries(st), False{}, exact, 62, name, value, 0), exact, st, name, value)) ->
    Index.Search(Hp.find.in_dynamic(False{}, exact, st, name, value, found), exact, st, name, value):
  Hp.State{xs, used, capacity, allowed, pending, minimum} = st
  dynamic

def resolve(+exact: Bool, +st: Hp.State, +name: String, +value: String, +i: U32,
    static: Index.Search(i, exact, st, name, value),
    dynamic: Index.Search(Hp.find.dynamic(entries(st), False{}, exact, 62, name, value, 0), exact, st, name, value)) ->
    Index.Search(Hp.find.in_dynamic(U32.is_ne(i, 0), exact, st, name, value, i), exact, st, name, value):
  match static:
    case Tuple{True{}, Tuple{+nonzero, hit}}:
      %Equal.sym(Bool, U32.is_ne(i, 0), True{}, nonzero) :
        Index.Search(Hp.find.in_dynamic(_, exact, st, name, value, i), exact, st, name, value)
      (True{}, (nonzero, hit))
    case Tuple{False{}, miss}:
      %Equal.sym(U32, i, 0, miss) :
        Index.Search(Hp.find.in_dynamic(U32.is_ne(_, 0), exact, st, name, value, i), exact, st, name, value)
      fallback(exact, st, name, value, i, dynamic)

def find(+exact: Bool, +st: Hp.State, +name: String, +value: String, +limit: Nat,
    bound: MNat.lt(62n+List.length(&2, Hp.Field, entries(st)), limit), width: MNat.le(limit, Lemmas.pow2(32n)), modes: Modes(entries(st))) ->
    Index.Search(Hp.find.index(exact, st, name, value), exact, st, name, value):
  resolve(exact, st, name, value, Hp.find.static(61n, False{}, exact, 1, name, value, 0),
    Index.static.search(exact, st, name, value), search(exact, st, name, value, limit, bound, width, modes))
