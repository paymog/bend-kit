import Base
import ./hpack.bend as Hp
import ./hpack-match-proof.bend as Match
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

# A nonzero encoder index identifies a mode-zero entry matching the query.
def Hit(+i: U32, +exact: Bool, +st: Hp.State, +name: String, +value: String) -> Type:
  {U32.is_ne(i, 0) == True{} : Bool} &
    (&f: Hp.Field -> {Hp.indexed(i, st) == Some{f} : Maybe<&2, Hp.Field>} &
      ({Hp.field.matches(exact, f, name, value) == True{} : Bool} & {Match.mode(f) == 0 : U32}))

def Probe(hit: Bool, +i: U32, +exact: Bool, +st: Hp.State, +name: String, +value: String) -> Type:
  match hit:
    case True{}: Hit(i, exact, st, name, value)
    case False{}: Unit

def Found(hit: Bool, +i: U32, +exact: Bool, +st: Hp.State, +name: String, +value: String) -> Type:
  match hit:
    case True{}: Hit(i, exact, st, name, value)
    case False{}: {i == 0 : U32}

def Search(+i: U32, +exact: Bool, +st: Hp.State, +name: String, +value: String) -> Type:
  &hit: Bool -> Found(hit, i, exact, st, name, value)

def positive(n: Nat, pos: MNat.lt(0n, n)) -> {Bool.not(Cmp.is_eq(Nat.cmp(n, 0n))) == True{} : Bool}:
  match n:
    case 0n: Empty.absurd({False{} == True{} : Bool}, MBool.false_ne_true()(pos))
    case 1n+k: {==}

def nonzero(+i: U32, pos: MNat.lt(0n, U32.to_nat(i))) -> {U32.is_ne(i, 0) == True{} : Bool}:
  %Lemmas.u32_cmp_nat_sym(i, 0) : {Bool.not(Cmp.is_eq(_)) == True{} : Bool}
  positive(U32.to_nat(i), pos)

def static.zero(entry: String & String) -> {Match.mode(Hp.static.field(entry)) == 0 : U32}:
  (name, value) = entry
  {==}

def static.matches(+exact: Bool, entry: String & String, +name: String, +value: String) ->
    {Hp.static.matches(exact, entry, name, value) == Hp.field.matches(exact, Hp.static.field(entry), name, value) : Bool}:
  (+n, +v) = entry
  {==}

def static.look(+i: U32, st: Hp.State, small: {U32.is_le(i, 61) == True{} : Bool}, pos: {U32.is_ne(i, 0) == True{} : Bool}) ->
    {Hp.indexed(i, st) == Some{Hp.static(i)} : Maybe<&2, Hp.Field>}:
  Hp.State{entries, size, capacity, allowed, pending, minimum} = st
  %Equal.sym(Bool, U32.is_le(i, 61), True{}, small) : {Hp.indexed.choose(_, i, entries) == Some{Hp.static(i)} : Maybe<&2, Hp.Field>}
  %Equal.sym(Bool, U32.is_ne(i, 0), True{}, pos) : {Hp.indexed.static(_, i) == Some{Hp.static(i)} : Maybe<&2, Hp.Field>}
  {==}

def static.probe(hit: Bool, +i: U32, +exact: Bool, +st: Hp.State, +name: String, +value: String,
    result: {Hp.static.matches(exact, Hp.static.entry(i), name, value) == hit : Bool},
    pos: MNat.lt(0n, U32.to_nat(i)), hi: MNat.le(U32.to_nat(i), 61n)) -> Probe(hit, i, exact, st, name, value):
  match hit:
    case True{}:
      +present = nonzero(i, pos)
      +small : {U32.is_le(i, 61) == True{} : Bool} = (%Lemmas.u32_cmp_nat_sym(i, 61) : {Cmp.is_le(_) == True{} : Bool}; hi)
      +agrees : {Hp.field.matches(exact, Hp.static(i), name, value) == True{} : Bool} = (
        %static.matches(exact, Hp.static.entry(i), name, value) : {_ == True{} : Bool}
        result)
      (present, (Hp.static(i), (static.look(i, st, small, present), (agrees, static.zero(Hp.static.entry(i))))))
    case False{}: Unit{}

def static.advance(+i: U32, +n: Nat, bound: MNat.le(Nat.add(U32.to_nat(i), 1n+n), 62n)) ->
    MNat.le(Nat.add(1n+U32.to_nat(i), n), 62n):
  %MNat.add_succ(U32.to_nat(i), n) : MNat.le(_, 62n)
  bound

def static.inc(+i: U32, +n: Nat, bound: MNat.le(Nat.add(1n+U32.to_nat(i), n), 62n)) ->
    {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  +a : Nat = 1n+U32.to_nat(i)
  +le = MNat.le_trans(a, Nat.add(a, n), 62n, MNat.le_add_right(a, n), bound)
  Packed.add_one_nat(i, MNat.lt_of_le_of_lt(a, 62n, Lemmas.pow2(32n), le, Lemmas.u32_to_nat_lt(62)))

def static.walk(n: Nat, hit: Bool, +i: U32, +exact: Bool, +st: Hp.State, +name: String, +value: String, +found: U32,
    probe: Probe(hit, found, exact, st, name, value), +pos: MNat.lt(0n, U32.to_nat(i)),
    bound: MNat.le(Nat.add(U32.to_nat(i), n), 62n)) ->
    Search(Hp.find.static(n, hit, exact, i, name, value, found), exact, st, name, value):
  match n hit:
    case 0n True{}: (True{}, probe)
    case 1n+ +p True{}: (True{}, probe)
    case 0n False{}: (False{}, {==})
    case 1n+ +p False{}:
      +a = U32.to_nat(i)
      +next = U32.add(i, 1)
      +adv = static.advance(i, p, bound)
      +inc = static.inc(i, p, adv)
      +hi = MNat.le_trans(a, Nat.add(a, p), 61n, MNat.le_add_right(a, p), adv)
      +room : MNat.le(Nat.add(U32.to_nat(next), p), 62n) = (%Equal.sym(Nat, U32.to_nat(next), 1n+a, inc) : MNat.le(Nat.add(_, p), 62n); adv)
      +positive : MNat.lt(0n, U32.to_nat(next)) = (%Equal.sym(Nat, U32.to_nat(next), 1n+a, inc) : MNat.lt(0n, _); {==})
      +ok = Hp.static.matches(exact, Hp.static.entry(i), name, value)
      static.walk(p, ok, next, exact, st, name, value, i, static.probe(ok, i, exact, st, name, value, {==}, pos, hi), positive, room)

def static.search(+exact: Bool, +st: Hp.State, +name: String, +value: String) ->
    Search(Hp.find.static(61n, False{}, exact, 1, name, value, 0), exact, st, name, value):
  static.walk(61n, False{}, 1, exact, st, name, value, 0, Unit{}, {==}, {==})

def nonzero.eq(b: Bool, ok: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool}, MBool.false_ne_true()(ok))

def exact(+i: U32, +st: Hp.State, +name: String, +value: String, hit: Hit(i, True{}, st, name, value)) ->
    {Hp.indexed(i, st) == Some{Hp.Field{name, value, 0}} : Maybe<&2, Hp.Field>}:
  (nonzero, (+f, (lookup, (agrees, zero)))) = hit
  %Match.same.field(f, name, value, zero, agrees) : {Hp.indexed(i, st) == Some{_} : Maybe<&2, Hp.Field>}
  lookup

def name.of(f: Hp.Field, -c: Hp.Cursor) ->
    {Hp.name.indexed(Some{f}, c) == Some{(c, Match.name(f))} : Maybe<&1, Hp.Cursor & String>}:
  match f:
    case Hp.Field{n, v, m}: {==}

def named(+i: U32, +st: Hp.State, +name: String, +value: String, -c: Hp.Cursor, hit: Hit(i, False{}, st, name, value)) ->
    {Hp.name.read(i, st, c) == Some{(c, name)} : Maybe<&1, Hp.Cursor & String>}:
  (nonzero, (+f, (lookup, (agrees, zero)))) = hit
  %Equal.sym(Bool, U32.is_eq(i, 0), False{}, nonzero.eq(U32.is_eq(i, 0), nonzero)) :
    {Hp.name.read.if(_, i, st, c) == Some{(c, name)} : Maybe<&1, Hp.Cursor & String>}
  %Equal.sym(Maybe<&2, Hp.Field>, Hp.indexed(i, st), Some{f}, lookup) :
    {Hp.name.indexed(_, c) == Some{(c, name)} : Maybe<&1, Hp.Cursor & String>}
  %Match.same.name(False{}, f, name, value, agrees) :
    {Hp.name.indexed(Some{f}, c) == Some{(c, _)} : Maybe<&1, Hp.Cursor & String>}
  name.of(f, c)
