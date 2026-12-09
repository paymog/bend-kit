import Base
import ./hpack.bend as Hp
import ./hpack-field-pair.bend as Pair
import ./hpack-field-encode.bend as Encode
import ./hpack-literal-field.bend as Literal
import ./hpack-literal-reader.bend as Read
import ./hpack-literal-pieces.bend as Pieces
import ./hpack-literal-domain.bend as Domain
import ./hpack-representation-wire.bend as Tag
import ./hpack-dynamic-index.bend as Dynamic
import ./hpack-index-proof.bend as Index
import ./hpack-match-proof.bend as Match
import ./hpack-table-length.bend as Length
import ./hpack-budgets.bend as Budget
import ./hpack-wire-size.bend as Size
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

type ModeValid<-m: U32> is Type:
  Mode{kind: Read.LiteralMode, agrees: {m == Tag.mode(Read.tag(kind)) : U32}}

def Valid(+huff: Bool, +f: Hp.Field, +limit: Nat, +cap: U32) -> Type:
  Hp.Field{n, v, m} = f
  ModeValid<m> &
    (Domain.Admissible(huff, n, limit, cap) & Domain.Admissible(huff, v, limit, cap))

def clone.head(+f: Hp.Field, +xs: List<&2, Hp.Field>, +zero: {Match.mode(f) == 0 : U32}, rest: Dynamic.Modes(xs) & Dynamic.Modes(xs)) ->
    Dynamic.Modes(Con{f, xs}) & Dynamic.Modes(Con{f, xs}):
  (a, b) = rest
  ((zero, a), (zero, b))

def clone(+xs: List<&2, Hp.Field>, modes: Dynamic.Modes(xs)) -> Dynamic.Modes(xs) & Dynamic.Modes(xs):
  match xs:
    case Nil{}: (Unit{}, Unit{})
    case Con{+f, +tail}:
      (zero, rest) = modes
      clone.head(f, tail, zero, clone(tail, rest))

def name.hit(+i: U32, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State,
    same: Pair.Same(enc, dec), hit: Index.Hit(i, False{}, enc, n, v)) -> Pieces.Name(i, huff, n, dec):
  (+present, (+f, (look, (matches, mode)))) = hit
  Pieces.name.hit(i, huff, n, dec, Index.nonzero.eq(U32.is_eq(i, 0), present), Read.name.hit(i, dec, n, c =>
    Index.named(i, dec, n, v, c, (present, (f, (Pair.key(i, enc, dec, f, same, look), (matches, mode)))))))

def literal.name(+mode: Read.LiteralMode, +i: U32, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State,
    +lim: Nat, +cap: U32, +same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool},
    route: Literal.Routed(mode, n, v, huff, enc), +eq: {Hp.find.index(False{}, enc, n, v) == i : U32},
    +width: MNat.le(lim, Lemmas.pow2(32n)), fit: MNat.lt(Nat.add(Size.line(huff, Read.field(mode, n, v)), 3n), lim),
    small: MNat.lt(9n, lim), name_fit: MNat.lt(Nat.add(Size.name(huff, n), 3n), lim),
    cap_eq: {cap == 4294967295 : U32}, name: Domain.Admissible(huff, n, lim, cap), value: Domain.Encoded(huff, v),
    found: Index.Search(i, False{}, enc, n, v)) -> Pair.FieldPair(Read.field(mode, n, v), huff, enc, dec):
  match found:
    case Tuple{True{}, hit}:
      Literal.parts(mode, i, n, v, huff, enc, dec, lim, same, ready, route, eq, width, fit, small, name.hit(i, n, v, huff, enc, dec, same, hit), value)
    case Tuple{False{}, miss}:
      +idx : {Hp.find.index(False{}, enc, n, v) == 0 : U32} = (%miss : {Hp.find.index(False{}, enc, n, v) == _ : U32}; eq)
      Literal.parts(mode, 0, n, v, huff, enc, dec, lim, same, ready, route, idx, width, fit, small,
        Pieces.name.miss(huff, n, dec, Domain.encode(huff, n, lim, cap, width, name_fit, cap_eq, name)), value)

def literal.bounded(+mode: Read.LiteralMode, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool}, route: Literal.Routed(mode, n, v, huff, enc),
    +width: MNat.le(lim, Lemmas.pow2(32n)), fit: MNat.lt(Nat.add(Size.line(huff, Read.field(mode, n, v)), 3n), lim),
    +cap_eq: {cap == 4294967295 : U32}, name: Domain.Admissible(huff, n, lim, cap), value: Domain.Admissible(huff, v, lim, cap),
    bounds: MNat.lt(9n, lim) & (MNat.lt(Nat.add(Size.name(huff, n), 3n), lim) & MNat.lt(Nat.add(Size.name(huff, v), 3n), lim)),
    found: Index.Search(Hp.find.index(False{}, enc, n, v), False{}, enc, n, v)) -> Pair.FieldPair(Read.field(mode, n, v), huff, enc, dec):
  (small, (room_name, room_value)) = bounds
  literal.name(mode, Hp.find.index(False{}, enc, n, v), n, v, huff, enc, dec, lim, cap, same, ready, route, {==}, width, fit, small, room_name, cap_eq,
    name, Domain.encode(huff, v, lim, cap, width, room_value, cap_eq, value), found)

type LiteralPair<-f: Hp.Field, -huff: Bool, -enc: Hp.State, -dec: Hp.State> is Type:
  Checked{proof: Pair.FieldPair(f, huff, enc, dec)}

def unpack(-f: Hp.Field, -huff: Bool, -enc: Hp.State, -dec: Hp.State, result: LiteralPair<f, huff, enc, dec>) -> Pair.FieldPair(f, huff, enc, dec):
  Checked{proof} = result
  proof

type Route<-mode: Read.LiteralMode, -n: String, -v: String, -huff: Bool, -enc: Hp.State> is Type:
  Routed{proof: Literal.Routed(mode, n, v, huff, enc)}

def literal(+mode: Read.LiteralMode, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool}, route: Route<mode, n, v, huff, enc>,
    +width: MNat.le(lim, Lemmas.pow2(32n)), +fit: MNat.lt(Nat.add(Size.line(huff, Read.field(mode, n, v)), 3n), lim),
    cap_eq: {cap == 4294967295 : U32}, name: Domain.Admissible(huff, n, lim, cap), value: Domain.Admissible(huff, v, lim, cap),
    ix: MNat.lt(62n+Length.count(Dynamic.entries(enc)), lim), modes: Dynamic.Modes(Dynamic.entries(enc))) ->
    LiteralPair<Read.field(mode, n, v), huff, enc, dec>:
  Routed{proof} = route
  Checked{literal.bounded(mode, n, v, huff, enc, dec, lim, cap, same, ready, proof, width, fit, cap_eq, name, value,
    Budget.raw.name(Size.name(huff, n), Size.name(huff, v), lim, fit), Dynamic.find(False{}, enc, n, v, lim, ix, width, modes))}

def Exact(+i: U32, +enc: Hp.State, +n: String, +v: String) -> Type:
  {U32.is_ne(i, 0) == True{} : Bool} & {Hp.indexed(i, enc) == Some{Hp.Field{n, v, 0}} : Maybe<&2, Hp.Field>}

def indexed.known(+n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool}, small: MNat.lt(9n, lim), width: MNat.le(lim, Lemmas.pow2(32n)),
    exact: Exact(Hp.find.index(True{}, enc, n, v), enc, n, v)) -> Pair.FieldPair(Hp.Field{n, v, 0}, huff, enc, dec):
  (nz, found) = exact
  Pair.indexed(n, v, huff, enc, dec, lim, same, ready, small, width, nz, found)

def indexed.hit(+i: U32, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool}, small: MNat.lt(9n, lim), width: MNat.le(lim, Lemmas.pow2(32n)),
    eq: {Hp.find.index(True{}, enc, n, v) == i : U32}, exact: Exact(i, enc, n, v)) -> Pair.FieldPair(Hp.Field{n, v, 0}, huff, enc, dec):
  go : Exact(i, enc, n, v) -> Pair.FieldPair(Hp.Field{n, v, 0}, huff, enc, dec) =
    (%eq : Exact(_, enc, n, v) -> Pair.FieldPair(Hp.Field{n, v, 0}, huff, enc, dec)
     p => indexed.known(n, v, huff, enc, dec, lim, same, ready, small, width, p))
  go(exact)

def exact.hit(+i: U32, +n: String, +v: String, +enc: Hp.State, hit: Index.Hit(i, True{}, enc, n, v)) -> Exact(i, enc, n, v):
  (+nz, rest) = hit
  (nz, Index.exact(i, enc, n, v, (nz, rest)))

def exact.miss(+i: U32, +n: String, +v: String, +huff: Bool, +enc: Hp.State,
    eq: {Hp.find.index(True{}, enc, n, v) == i : U32}, miss: {i == 0 : U32}) -> Literal.Routed(Read.Insert{}, n, v, huff, enc):
  Encode.exact.miss(n, v, huff, enc, Equal.trans(U32, Hp.find.index(True{}, enc, n, v), i, 0, eq, miss))

def indexed.or.literal(+i: U32, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool}, width: MNat.le(lim, Lemmas.pow2(32n)), small: MNat.lt(9n, lim),
    +eq: {Hp.find.index(True{}, enc, n, v) == i : U32}, exact: Index.Search(i, True{}, enc, n, v),
    missing: Literal.Routed(Read.Insert{}, n, v, huff, enc) -> Pair.FieldPair(Hp.Field{n, v, 0}, huff, enc, dec)) ->
    Pair.FieldPair(Hp.Field{n, v, 0}, huff, enc, dec):
  match exact:
    case Tuple{True{}, found}: indexed.hit(i, n, v, huff, enc, dec, lim, same, ready, small, width, eq, exact.hit(i, n, v, enc, found))
    case Tuple{False{}, absent}: missing(exact.miss(i, n, v, huff, enc, eq, absent))

def insert.eq(+n: String, +v: String) -> {Read.field(Read.Insert{}, n, v) == Hp.Field{n, v, 0} : Hp.Field}:
  {==}

def insert.pair(+n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State,
    checked: LiteralPair<Read.field(Read.Insert{}, n, v), huff, enc, dec>) -> Pair.FieldPair(Hp.Field{n, v, 0}, huff, enc, dec):
  %insert.eq(n, v) : Pair.FieldPair(_, huff, enc, dec)
  unpack(Read.field(Read.Insert{}, n, v), huff, enc, dec, checked)

def literal.insert(+n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    same: Pair.Same(enc, dec), ready: {Hp.decode.ready(dec) == True{} : Bool}, +width: MNat.le(lim, Lemmas.pow2(32n)),
    +fit: MNat.lt(Nat.add(Size.line(huff, Read.field(Read.Insert{}, n, v)), 3n), lim),
    cap_eq: {cap == 4294967295 : U32}, name: Domain.Admissible(huff, n, lim, cap), value: Domain.Admissible(huff, v, lim, cap),
    ix: MNat.lt(62n+Length.count(Dynamic.entries(enc)), lim), modes: Dynamic.Modes(Dynamic.entries(enc)),
    route: Literal.Routed(Read.Insert{}, n, v, huff, enc)) -> Pair.FieldPair(Hp.Field{n, v, 0}, huff, enc, dec):
  insert.pair(n, v, huff, enc, dec,
    literal(Read.Insert{}, n, v, huff, enc, dec, lim, cap, same, ready, Routed{route}, width, fit, cap_eq, name, value, ix, modes))

def indexed.choose(+i: U32, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    +same: Pair.Same(enc, dec), +ready: {Hp.decode.ready(dec) == True{} : Bool}, +width: MNat.le(lim, Lemmas.pow2(32n)),
    +fit: MNat.lt(Nat.add(Size.line(huff, Read.field(Read.Insert{}, n, v)), 3n), lim),
    cap_eq: {cap == 4294967295 : U32}, name: Domain.Admissible(huff, n, lim, cap), value: Domain.Admissible(huff, v, lim, cap),
    ix: MNat.lt(62n+Length.count(Dynamic.entries(enc)), lim), modes: Dynamic.Modes(Dynamic.entries(enc)), small: MNat.lt(9n, lim),
    eq: {Hp.find.index(True{}, enc, n, v) == i : U32}, exact: Index.Search(i, True{}, enc, n, v)) ->
    Pair.FieldPair(Hp.Field{n, v, 0}, huff, enc, dec):
  indexed.or.literal(i, n, v, huff, enc, dec, lim, same, ready, width, small, eq, exact,
    route => literal.insert(n, v, huff, enc, dec, lim, cap, same, ready, width, fit, cap_eq, name, value, ix, modes, route))

def indexed.choice(+n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    +same: Pair.Same(enc, dec), +ready: {Hp.decode.ready(dec) == True{} : Bool}, +width: MNat.le(lim, Lemmas.pow2(32n)),
    +fit: MNat.lt(Nat.add(Size.line(huff, Read.field(Read.Insert{}, n, v)), 3n), lim),
    cap_eq: {cap == 4294967295 : U32}, name: Domain.Admissible(huff, n, lim, cap), value: Domain.Admissible(huff, v, lim, cap),
    +ix: MNat.lt(62n+Length.count(Dynamic.entries(enc)), lim), modes: Dynamic.Modes(Dynamic.entries(enc)) & Dynamic.Modes(Dynamic.entries(enc))) ->
    Pair.FieldPair(Hp.Field{n, v, 0}, huff, enc, dec):
  (mx, ml) = modes
  +two = Nat.add(Size.name(huff, n), Size.name(huff, v))
  indexed.choose(Hp.find.index(True{}, enc, n, v), n, v, huff, enc, dec, lim, cap, same, ready, width, fit, cap_eq, name, value, ix, ml,
    Size.room(6n, 6n+two, lim, MNat.le_add_right(6n, two), fit), {==}, Dynamic.find(True{}, enc, n, v, lim, ix, width, mx))

def mode(mode: Read.LiteralMode, +n: String, +v: String, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    +same: Pair.Same(enc, dec), +ready: {Hp.decode.ready(dec) == True{} : Bool}, +width: MNat.le(lim, Lemmas.pow2(32n)),
    +fit: MNat.lt(Nat.add(Size.line(huff, Read.field(mode, n, v)), 3n), lim),
    cap_eq: {cap == 4294967295 : U32}, name: Domain.Admissible(huff, n, lim, cap), value: Domain.Admissible(huff, v, lim, cap),
    ix: MNat.lt(62n+Length.count(Dynamic.entries(enc)), lim), modes: Dynamic.Modes(Dynamic.entries(enc))) ->
    Pair.FieldPair(Read.field(mode, n, v), huff, enc, dec):
  match mode:
    case Read.Insert{}:
      %Equal.sym(Hp.Field, Read.field(Read.Insert{}, n, v), Hp.Field{n, v, 0}, insert.eq(n, v)) : Pair.FieldPair(_, huff, enc, dec)
      indexed.choice(n, v, huff, enc, dec, lim, cap, same, ready, width, fit, cap_eq, name, value, ix, clone(Dynamic.entries(enc), modes))
    case Read.Plain{}:
      unpack(Read.field(Read.Plain{}, n, v), huff, enc, dec,
        literal(Read.Plain{}, n, v, huff, enc, dec, lim, cap, same, ready, Routed{{==}}, width, fit, cap_eq, name, value, ix, modes))
    case Read.Never{}:
      unpack(Read.field(Read.Never{}, n, v), huff, enc, dec,
        literal(Read.Never{}, n, v, huff, enc, dec, lim, cap, same, ready, Routed{{==}}, width, fit, cap_eq, name, value, ix, modes))

def field.eq(+n: String, +v: String, +m: U32, +kind: Read.LiteralMode,
    eq: {m == Tag.mode(Read.tag(kind)) : U32}) -> {Hp.Field{n, v, m} == Read.field(kind, n, v) : Hp.Field}:
  Equal.cong(U32, Hp.Field, k => Hp.Field{n, v, k}, m, Tag.mode(Read.tag(kind)), eq)

def field.kind(+n: String, +v: String, +m: U32, +kind: Read.LiteralMode, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    +same: Pair.Same(enc, dec), +ready: {Hp.decode.ready(dec) == True{} : Bool}, +width: MNat.le(lim, Lemmas.pow2(32n)),
    +fit: MNat.lt(Nat.add(Size.line(huff, Hp.Field{n, v, m}), 3n), lim), cap_eq: {cap == 4294967295 : U32}, +eq: {m == Tag.mode(Read.tag(kind)) : U32},
    name: Domain.Admissible(huff, n, lim, cap), value: Domain.Admissible(huff, v, lim, cap),
    ix: MNat.lt(62n+Length.count(Dynamic.entries(enc)), lim), modes: Dynamic.Modes(Dynamic.entries(enc))) ->
    Pair.FieldPair(Hp.Field{n, v, m}, huff, enc, dec):
  +related = field.eq(n, v, m, kind, eq)
  +room : MNat.lt(Nat.add(Size.line(huff, Read.field(kind, n, v)), 3n), lim) =
    (%related : MNat.lt(Nat.add(Size.line(huff, _), 3n), lim); fit)
  %Equal.sym(Hp.Field, Hp.Field{n, v, m}, Read.field(kind, n, v), related) : Pair.FieldPair(_, huff, enc, dec)
  mode(kind, n, v, huff, enc, dec, lim, cap, same, ready, width, room, cap_eq, name, value, ix, modes)

def field(+f: Hp.Field, +huff: Bool, +enc: Hp.State, +dec: Hp.State, +lim: Nat, +cap: U32,
    +same: Pair.Same(enc, dec), +ready: {Hp.decode.ready(dec) == True{} : Bool}, +width: MNat.le(lim, Lemmas.pow2(32n)),
    +fit: MNat.lt(Nat.add(Size.line(huff, f), 3n), lim), cap_eq: {cap == 4294967295 : U32}, valid: Valid(huff, f, lim, cap),
    ix: MNat.lt(62n+Length.count(Dynamic.entries(enc)), lim), modes: Dynamic.Modes(Dynamic.entries(enc))) ->
    Pair.FieldPair(f, huff, enc, dec):
  Hp.Field{+n, +v, +m} = f
  (Mode{kind, eq}, (name, value)) = valid
  field.kind(n, v, m, kind, huff, enc, dec, lim, cap, same, ready, width, fit, cap_eq, eq, name, value, ix, modes)
