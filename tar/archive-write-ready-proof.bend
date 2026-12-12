import Base
import ./archive-grow-proof.bend as G
import ./archive-run-replay-proof.bend as Run
import ./archive-writer-proof.bend as Writer
import ./encode-accepted-proof.bend as Accept
import ./encoder-step-proof.bend as Step
import ./header-built-proof.bend as Header
import ./header-name-layout-proof.bend as Layout
import ./name-accepted-proof.bend as Name
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as M
import ../bytes/decimal-proof.bend as D
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def selected(ok: Bool, +b: Writer.Buffer, +fin: Writer.Buffer,
    eq: {Writer.selected(ok, b) == Some{fin} : Maybe<&2, Writer.Buffer>}) -> {ok == True{} : Bool} & {b == fin : Writer.Buffer}:
  match ok:
    case False{}: Empty.absurd(({False{} == True{} : Bool} & {b == fin : Writer.Buffer}), Run.no_result(fin, eq))
    case True{}: ({==}, Run.some_value(b, fin, eq))

def guards(+o: U32, +sz: U32, +n: U32, +s: Tree.Tree<U32>, +ok: {Step.good(o, sz, n, s) == True{} : Bool}) ->
    {U32.is_ne(n, 0) == True{} : Bool} &
    {Tar.enc.room(o, sz, n, U32.is_lt(100, n)) == True{} : Bool} &
    {Step.found(n, s) == None{} : Maybe<&2, U32>}:
  +a = U32.is_ne(n, 0)
  +b = Maybe.is_none(&2, U32, Step.found(n, s))
  +c = Tar.enc.room(o, sz, n, U32.is_lt(100, n))
  +tail = M.and_right(a, Bool.and(b, c), ok)
  (M.and_left(a, Bool.and(b, c), ok), M.and_right(b, c, tail), Accept.no_hit(Step.found(n, s), M.and_left(b, c, tail)))

def negate(b: Bool, e: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool}, D.false_true(e))

def positive(n: Nat, h: {Nat.is_eq(n, 0n) == False{} : Bool}) -> N.le(1n, n):
  match n:
    case 0n: Empty.absurd(N.le(1n, 0n), D.false_true(Equal.sym(Bool, True{}, False{}, h)))
    case 1n+k: N.le_add_right(1n, k)

def no_nul(+n: U32, +t: Tree.Tree<U32>, nz: {U32.is_ne(n, 0) == True{} : Bool}, miss: {Step.found(n, t) == None{} : Maybe<&2, U32>}) ->
    Name.Nonzero(U32.to_nat(n), t, 0):
  +k = U32.to_nat(n)
  -source : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  +h = positive(k, (%L.u32_is_eq_nat(n, 0) : {_ == False{} : Bool}; negate(U32.is_eq(n, 0), nz)))
  Name.find_miss(n, t, h,
    (%Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find(source, "\u{0}"), (source, Step.found(n, t)), Hub.find_from_bridge(n, t, "\u{0}", 0)) :
      {_ == (source, None{}) : Bytes.Bytes & Maybe<&2, U32>};
     %Equal.sym(Maybe<&2, U32>, Step.found(n, t), None{}, miss) : {(source, _) == (source, None{}) : Bytes.Bytes & Maybe<&2, U32>}; {==}))

def header(+n: U32, +k: U32, +s: Tree.Tree<U32>, +mode: U32, +sz: U32, +kind: U32, +lim: Nat,
    +cs: {G.Canon(n, s) == True{} : Bool}, +rs: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim),
    +hu: N.le(lim, L.pow2(32n)), +fit: N.le(U32.to_nat(k), U32.to_nat(n)), +width: N.le(U32.to_nat(k), 100n), byte: {Bytes.b8(kind) == kind : U32}) ->
    Layout.Copied(k, s, Packed.alloc(512)) & Header.Ready(k, s, mode, sz, kind):
  +copy = Layout.name_bytes(n, k, s, Packed.alloc(512), 7n, lim, cs, rs, hu, fit, {==},
    N.le_trans(U32.to_nat(k), 100n, Nat.mul(L.pow2(7n), 4n), width, {==}), Packed.fresh_shape(7n))
  (copy, Header.from_copy(n, k, s, mode, sz, kind, cs, fit, lim, rs, hu, width, rh, byte, copy))

def data_room(+o: U32, +d: U32, +cap: U32, +lim: Nat, +hi: N.lt(U32.to_nat(cap), lim),
    sz: N.le(U32.to_nat(d), U32.to_nat(Tar.pad(d))),
    fit: N.le(Nat.add(U32.to_nat(o), Nat.add(1536n, U32.to_nat(Tar.pad(d)))), U32.to_nat(cap))) ->
    N.lt(Nat.add(U32.to_nat(d), 3n), lim):
  +pad = U32.to_nat(Tar.pad(d))
  +x = U32.to_nat(o)
  +d3 = Nat.add(U32.to_nat(d), 3n)
  +old = Nat.add(x, Nat.add(1536n, pad))
  +small : N.le(d3, Nat.add(1536n, pad)) =
    (%N.add_comm(pad, 1536n) : N.le(d3, _); N.add_le_add(U32.to_nat(d), 3n, pad, 1536n, sz, {==}))
  N.lt_of_le_of_lt(d3, U32.to_nat(cap), lim,
    N.le_trans(d3, old, U32.to_nat(cap), N.le_trans(d3, Nat.add(1536n, pad), old, small, N.le_add_left(Nat.add(1536n, pad), x)), fit), hi)

def short_budget(+o: U32, +d: U32, +cap: U32,
    fit: N.le(Nat.add(U32.to_nat(o), Nat.add(1536n, U32.to_nat(Tar.pad(d)))), U32.to_nat(cap))) ->
    N.le(Nat.add(U32.to_nat(o), Nat.add(Nat.add(U32.to_nat(512), 1024n), U32.to_nat(Tar.pad(d)))), U32.to_nat(cap)):
  %Equal.sym(Nat, Nat.add(U32.to_nat(512), 1024n), 1536n, {==}) : N.le(Nat.add(U32.to_nat(o), Nat.add(_, U32.to_nat(Tar.pad(d)))), U32.to_nat(cap))
  fit
