import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as BoolP
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-count-nat-proof.bend as Count
import ./huff-count-proof.bend as Bin
import ./huff-decode-sequence-proof.bend as Seq
import ./huff-encoding-proof.bend as Meta
import ./huff-initial-cursor-proof.bend as Initial
import ./huff-kraft.bend as K
import ./huff-length-proof.bend as Len
import ./huff-plan-membership-proof.bend as M
import ./huff-protected-root-fold-proof.bend as Valid
import ./huff-validation-proof.bend as V
import ./huff-window-order-proof.bend as Order
import ./huff-native-ready-proof.bend as Native
import ./huff-writer-slice-frame-proof.bend as Slice

def demand(+f: Nat, +xs: List<&2, B.Code>, +l: Nat) -> Nat:
  K.demand(~List<&2, B.Code>, ~Count.nat_tally, f, xs, l)

def tally_grow(hit: Bool, +k: Nat) -> N.le(k, Count.add_hit(hit, k)):
  match hit:
    case True{}: N.le_of_lt(k, 1n+k, N.lt_succ_self(k))
    case False{}: N.le_refl(k)

def monotone(f: Nat, +sym: U32, +len: U32, +xs: List<&2, B.Code>, +l: Nat) -> N.le(demand(f, xs, l), demand(f, B.Code{sym, len} <> xs, l)):
  match f:
    case 0n: {==}
    case 1n+ +p:
      +whole : List<&2, B.Code> = B.Code{sym, len} <> xs
      +k = Count.nat_tally(xs, l)
      +next = Count.nat_tally(whole, l)
      +tail = demand(p, xs, 1n+l)
      +more = demand(p, whole, 1n+l)
      N.add_le_add(K.scale(p, k), tail, K.scale(p, next), more,
        K.scale_le(p, k, next, tally_grow(Bin.hit(U32.is_eq(len, 0), U32.is_eq(len, U32.from_nat(l))), k)), monotone(p, sym, len, xs, 1n+l))

def length_hit(+len: U32, +l: Nat, nonzero: {U32.is_eq(len, 0) == False{} : Bool}, +eq: {l == U32.to_nat(len) : Nat}, small: N.lt(l, L.pow2(32n))) ->
    {Bin.hit(U32.is_eq(len, 0), U32.is_eq(len, U32.from_nat(l))) == True{} : Bool}:
  +t = U32.from_nat(l)
  +le = Equal.trans(Nat, U32.to_nat(t), l, U32.to_nat(len), L.u32_to_from_nat(l, small), eq)
  %Equal.sym(U32, t, len, L.u32_to_nat_inj(t, len, le)) : {Bin.hit(U32.is_eq(len, 0), U32.is_eq(len, _)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(len, 0), False{}, nonzero) : {Bin.hit(_, U32.is_eq(len, len)) == True{} : Bool}
  M.eq_self(len)

def sum_left(+a: Nat, +b: Nat, +x: Nat, +y: Nat, step: N.lt(a, x), tail: N.le(b, y)) -> N.lt(Nat.add(a, b), Nat.add(x, y)):
  N.lt_of_lt_of_le(Nat.add(a, b), Nat.add(x, b), Nat.add(x, y), N.add_lt_add_right(a, x, b, step), N.add_le_add_left(b, y, x, tail))

def sum_right(+a: Nat, +b: Nat, +x: Nat, +y: Nat, head: N.le(a, x), step: N.lt(b, y)) -> N.lt(Nat.add(a, b), Nat.add(x, y)):
  N.lt_of_le_of_lt(Nat.add(a, b), Nat.add(x, b), Nat.add(x, y), N.add_le_add_right(a, x, b, head), N.add_lt_add_left(b, y, x, step))

def increase_at(hit: Bool, +p: Nat, +sym: U32, +len: U32, +xs: List<&2, B.Code>, +l: Nat, +lim: Nat, bound: N.le(lim, L.pow2(32n)),
    before: N.le(l, U32.to_nat(len)), after: N.lt(U32.to_nat(len), Nat.add(l, 1n+p)), valid: N.le(Nat.add(l, 1n+p), lim),
    nz: {U32.is_eq(len, 0) == False{} : Bool}, test: {Nat.is_eq(l, U32.to_nat(len)) == hit : Bool},
    go: N.le(1n+l, U32.to_nat(len)) -> N.lt(U32.to_nat(len), Nat.add(1n+l, p)) -> N.le(Nat.add(1n+l, p), lim) ->
      N.lt(demand(p, xs, 1n+l), demand(p, B.Code{sym, len} <> xs, 1n+l))) ->
    N.lt(demand(1n+p, xs, l), demand(1n+p, B.Code{sym, len} <> xs, l)):
  match hit:
    case True{}:
      +k = Count.nat_tally(xs, l)
      +eq = N.eq_of_is_eq(l, U32.to_nat(len), test)
      +small = N.lt_of_le_of_lt(l, U32.to_nat(len), L.pow2(32n), before,
        N.lt_of_lt_of_le(U32.to_nat(len), Nat.add(l, 1n+p), L.pow2(32n), after, N.le_trans(Nat.add(l, 1n+p), lim, L.pow2(32n), valid, bound)))
      +t : List<&2, B.Code> = B.Code{sym, len} <> xs
      +e = length_hit(len, l, nz, eq, small)
      sum_left(K.scale(p, k), demand(p, xs, 1n+l), K.scale(p, Count.nat_tally(t, l)), demand(p, t, 1n+l),
        (%Equal.sym(Bool, Bin.hit(U32.is_eq(len, 0), U32.is_eq(len, U32.from_nat(l))), True{}, e) :
          N.lt(K.scale(p, k), K.scale(p, Count.add_hit(_, k))); K.scale_lt(p, k, 1n+k, N.lt_succ_self(k))),
        monotone(p, sym, len, xs, 1n+l))
    case False{}:
      +k = Count.nat_tally(xs, l)
      +t : List<&2, B.Code> = B.Code{sym, len} <> xs
      +span = N.add_succ(l, p)
      sum_right(K.scale(p, k), demand(p, xs, 1n+l), K.scale(p, Count.nat_tally(t, l)), demand(p, t, 1n+l),
        K.scale_le(p, k, Count.nat_tally(t, l), tally_grow(Bin.hit(U32.is_eq(len, 0), U32.is_eq(len, U32.from_nat(l))), k)),
        go(N.succ_le_of_lt(l, U32.to_nat(len), Order.lt_ne(l, U32.to_nat(len), before, test)),
          (%span : N.lt(U32.to_nat(len), _); after), (%span : N.le(_, lim); valid)))

def increase(f: Nat, +sym: U32, +len: U32, +xs: List<&2, B.Code>, +l: Nat, +lim: Nat, +bound: N.le(lim, L.pow2(32n)),
    +before: N.le(l, U32.to_nat(len)), +after: N.lt(U32.to_nat(len), Nat.add(l, f)), +valid: N.le(Nat.add(l, f), lim),
    +nz: {U32.is_eq(len, 0) == False{} : Bool}) -> N.lt(demand(f, xs, l), demand(f, B.Code{sym, len} <> xs, l)):
  match f:
    case 0n:
      Empty.absurd(N.lt(0n, 0n), N.lt_irrefl(U32.to_nat(len))(N.lt_of_lt_of_le(U32.to_nat(len), l, U32.to_nat(len),
        (%N.add_zero(l) : N.lt(U32.to_nat(len), _); after), before)))
    case 1n+ +p:
      increase_at(Nat.is_eq(l, U32.to_nat(len)), p, sym, len, xs, l, lim, bound, before, after, valid, nz, {==},
        a => b => c => increase(p, sym, len, xs, 1n+l, lim, bound, a, b, c, nz))

def mass(xs: List<&2, B.Code>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{B.Code{sym, +len}, tail}: Nat.add(U32.to_nat(len), mass(tail))

def mass_reverse(left: List<&2, B.Code>, +right: List<&2, B.Code>) ->
    {mass(List.reverse.go(&2, B.Code, left, right)) == Nat.add(mass(left), mass(right)) : Nat}:
  match left:
    case Nil{}: {==}
    case Con{B.Code{+sym, +len}, +tail}:
      +a = U32.to_nat(len)
      +b = mass(tail)
      +c = mass(right)
      +t : List<&2, B.Code> = B.Code{sym, len} <> right
      Equal.trans(Nat, mass(List.reverse.go(&2, B.Code, tail, t)), Nat.add(b, Nat.add(a, c)), Nat.add(Nat.add(a, b), c), mass_reverse(tail, t),
        Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(b, Nat.add(a, c)), Slice.arrange(a, b, c)))

def mass_step(zero: Bool, +sym: U32, +len: U32, +tail: List<&2, B.Code>, +acc: List<&2, B.Code>, test: {U32.is_eq(len, 0) == zero : Bool},
    next: @+current: List<&2, B.Code> -> {mass(Meta.select(tail, current)) == Nat.add(mass(tail), mass(current)) : Nat}) ->
    {mass(Meta.select(tail, Meta.keep(zero, sym, len, acc))) == Nat.add(Nat.add(U32.to_nat(len), mass(tail)), mass(acc)) : Nat}:
  match zero:
    case True{}:
      +e = N.eq_of_is_eq(U32.to_nat(len), 0n, (%L.u32_is_eq_nat(len, 0) : {_ == True{} : Bool}; test))
      %Equal.sym(Nat, U32.to_nat(len), 0n, e) : {mass(Meta.select(tail, acc)) == Nat.add(Nat.add(_, mass(tail)), mass(acc)) : Nat}
      next(acc)
    case False{}:
      +a = U32.to_nat(len)
      +b = mass(tail)
      +c = mass(acc)
      +t : List<&2, B.Code> = B.Code{sym, len} <> acc
      Equal.trans(Nat, mass(Meta.select(tail, t)), Nat.add(b, Nat.add(a, c)), Nat.add(Nat.add(a, b), c), next(t),
        Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(b, Nat.add(a, c)), Slice.arrange(a, b, c)))

def mass_selected(xs: List<&2, B.Code>, +acc: List<&2, B.Code>) -> {mass(Meta.select(xs, acc)) == Nat.add(mass(xs), mass(acc)) : Nat}:
  match xs:
    case Nil{}:
      %N.add_zero(mass(acc)) : {mass(List.reverse.go(&2, B.Code, acc, Nil{})) == _ : Nat}
      mass_reverse(acc, Nil{})
    case Con{B.Code{+sym, +len}, +tail}:
      mass_step(U32.is_eq(len, 0), sym, len, tail, acc, {==}, t => mass_selected(tail, t))

def span_metadata(es: List<&2, B.Encoding>) -> {Seq.span(es) == mass(Meta.metadata(es)) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{B.Encoding{sym, +len, code}, tail}:
      Equal.cong(Nat, Nat, q => Nat.add(U32.to_nat(len), q), Seq.span(tail), mass(Meta.metadata(tail)), span_metadata(tail))

def cons_bound(zero: Bool, +sym: U32, +len: U32, +xs: List<&2, B.Code>, +fuel: Nat, +word: Nat,
    wide: N.le(17n, fuel), room: N.le(fuel, word), bound: N.le(word, L.pow2(32n)),
    test: {U32.is_eq(len, 0) == zero : Bool}, width: {U32.is_le(len, 16) == True{} : Bool}, le: N.le(mass(xs), Nat.mul(demand(fuel, xs, 0n), 16n))) ->
    N.le(mass(B.Code{sym, len} <> xs), Nat.mul(demand(fuel, B.Code{sym, len} <> xs, 0n), 16n)):
  match zero:
    case True{}:
      +d = demand(fuel, xs, 0n)
      +l = U32.to_nat(len)
      +q = demand(fuel, B.Code{sym, len} <> xs, 0n)
      +e = N.eq_of_is_eq(l, 0n, (%L.u32_is_eq_nat(len, 0) : {_ == True{} : Bool}; test))
      %Equal.sym(Nat, l, 0n, e) : N.le(Nat.add(_, mass(xs)), Nat.mul(q, 16n))
      N.le_trans(mass(xs), Nat.mul(d, 16n), Nat.mul(q, 16n), le, N.mul_le_mul_right(d, q, 16n, monotone(fuel, sym, len, xs, 0n)))
    case False{}:
      +d = demand(fuel, xs, 0n)
      +l = U32.to_nat(len)
      +q = demand(fuel, B.Code{sym, len} <> xs, 0n)
      +len16 : N.le(l, 16n) = (%L.u32_is_le_nat(len, 16) : {_ == True{} : Bool}; width)
      +one = increase(fuel, sym, len, xs, 0n, word, bound,
        N.zero_le(l), N.lt_of_lt_of_le(l, 17n, fuel, N.lt_succ_of_le(l, 16n, len16), wide), room, test)
      N.le_trans(Nat.add(l, mass(xs)), Nat.mul(1n+d, 16n), Nat.mul(q, 16n),
        (%Equal.sym(Nat, Nat.mul(1n+d, 16n), Nat.add(Nat.mul(d, 16n), 16n), N.succ_mul(d, 16n)) : N.le(Nat.add(l, mass(xs)), _);
         %Equal.sym(Nat, Nat.add(Nat.mul(d, 16n), 16n), Nat.add(16n, Nat.mul(d, 16n)), N.add_comm(Nat.mul(d, 16n), 16n)) : N.le(Nat.add(l, mass(xs)), _);
         N.add_le_add(l, mass(xs), 16n, Nat.mul(d, 16n), len16, le)),
        N.mul_le_mul_right(1n+d, q, 16n, N.succ_le_of_lt(d, q, one)))

def all(xs: List<&2, B.Code>, +fuel: Nat, +word: Nat, +wide: N.le(17n, fuel), +room: N.le(fuel, word),
    +bound: N.le(word, L.pow2(32n)), +valid: {Len.lengths(xs) == True{} : Bool}) -> N.le(mass(xs), Nat.mul(demand(fuel, xs, 0n), 16n)):
  match xs:
    case Nil{}: N.zero_le(Nat.mul(demand(fuel, Nil{}, 0n), 16n))
    case Con{B.Code{+sym, +len}, +tail}:
      +a = U32.is_le(len, 16)
      +b = Len.lengths(tail)
      cons_bound(U32.is_eq(len, 0), sym, len, tail, fuel, word, wide, room, bound, {==},
        BoolP.eq_true_of_and_left(a, b, valid), all(tail, fuel, word, wide, room, bound, BoolP.eq_true_of_and_right(a, b, valid)))

def power_times(+n: Nat) -> {Nat.mul(L.pow2(n), 16n) == L.pow2(Nat.add(n, 4n)) : Nat}:
  Equal.trans(Nat, Nat.mul(L.pow2(n), 16n), Nat.mul(L.pow2(n), L.pow2(4n)), L.pow2(Nat.add(n, 4n)),
    Equal.cong(Nat, Nat, k => Nat.mul(L.pow2(n), k), 16n, L.pow2(4n), {==}),
    Equal.sym(Nat, L.pow2(Nat.add(n, 4n)), Nat.mul(L.pow2(n), L.pow2(4n)), F.pow2_add(n, 4n)))

def power_double(+n: Nat) -> {Nat.add(L.pow2(n), L.pow2(n)) == L.pow2(1n+n) : Nat}:
  +p = L.pow2(n)
  Equal.trans(Nat, Nat.add(p, p), Nat.double(p), L.pow2(1n+n),
    Equal.sym(Nat, Nat.double(p), Nat.add(p, p), N.double_eq_add(p)), {==})

def packed_room(+n: Nat, +slots: Nat, +power: {L.pow2(16n) == slots : Nat}, room: N.le(n, Nat.mul(slots, 16n))) ->
    N.lt(Nat.add(n, 31n), L.pow2(35n)):
  +w = Nat.mul(slots, 16n)
  +twenty : {w == L.pow2(20n) : Nat} = (%power : {Nat.mul(_, 16n) == L.pow2(20n) : Nat};
    Equal.trans(Nat, Nat.mul(L.pow2(16n), 16n), L.pow2(Nat.add(16n, 4n)), L.pow2(20n),
      power_times(16n), Equal.cong(Nat, Nat, x => L.pow2(x), Nat.add(16n, 4n), 20n, {==})))
  +tiny : N.lt(31n, w) = (%Equal.sym(Nat, w, L.pow2(20n), twenty) : N.lt(31n, _);
    N.lt_trans(31n, L.pow2(5n), L.pow2(20n), {==}, F.pow2_lt(5n, 20n, {==})))
  +double_eq : {Nat.add(w, w) == L.pow2(21n) : Nat} =
    (%Equal.sym(Nat, w, L.pow2(20n), twenty) : {Nat.add(_, _) == L.pow2(21n) : Nat}; power_double(20n))
  N.lt_trans(Nat.add(n, 31n), Nat.add(w, w), L.pow2(35n), sum_right(n, 31n, w, w, room, tiny),
    (%Equal.sym(Nat, Nat.add(w, w), L.pow2(21n), double_eq) : N.lt(_, L.pow2(35n)); F.pow2_lt(21n, 35n, {==})))

def capacity_power(+d: Nat) -> {K.capacity(1n+d, 1n) == L.pow2(d) : Nat}:
  V.scale_one(d)

def capacity_le(+d: Nat, +cap: Nat, +slots: Nat, eq: {cap == slots : Nat}, h: {Nat.is_le(d, cap) == True{} : Bool}) ->
    N.le(d, slots):
  %eq : N.le(d, _)
  h

def accepted_le(+f: Nat, +xs: List<&2, B.Code>, +slots: Nat, eq: {K.capacity(f, 1n) == slots : Nat},
    accept: {K.accept(~List<&2, B.Code>, ~Count.nat_tally, f, xs, 0n, 1n) == True{} : Bool}) -> N.le(demand(f, xs, 0n), slots):
  capacity_le(K.demand(~List<&2, B.Code>, ~Count.nat_tally, f, xs, 0n), K.capacity(f, 1n), slots, eq,
    (%K.exact(~List<&2, B.Code>, ~Count.nat_tally, f, xs, 0n, 1n) : {_ == True{} : Bool}; accept))

def scaled_mass(+xs: List<&2, B.Code>, +fuel: Nat, +word: Nat, +slots: Nat,
    wide: N.le(17n, fuel), room: N.le(fuel, word), bound: N.le(word, L.pow2(32n)),
    widths: {Len.lengths(xs) == True{} : Bool}, fit: N.le(demand(fuel, xs, 0n), slots)) ->
    N.le(mass(xs), Nat.mul(slots, 16n)):
  +d = demand(fuel, xs, 0n)
  N.le_trans(mass(xs), Nat.mul(d, 16n), Nat.mul(slots, 16n), all(xs, fuel, word, wide, room, bound, widths), N.mul_le_mul_right(d, slots, 16n, fit))

def mass_capacity(+xs: List<&2, B.Code>, +word: Nat, +slots: Nat, +power: {L.pow2(16n) == slots : Nat},
    +full: {L.pow2(32n) == word : Nat}, +widths: {Len.lengths(xs) == True{} : Bool},
    accept: {K.accept(~List<&2, B.Code>, ~Count.nat_tally, 17n, xs, 0n, 1n) == True{} : Bool}) -> N.le(mass(xs), Nat.mul(slots, 16n)):
  +cap = K.capacity(17n, 1n)
  +eq : {cap == slots : Nat} = (%power : {cap == _ : Nat}; capacity_power(16n))
  +fit = accepted_le(17n, xs, slots, eq, accept)
  +room = N.le_of_lt(17n, word, N.lt_trans(17n, 18n, word, {==}, V.high(word, full)))
  +bound : N.le(word, L.pow2(32n)) =
    (%full : N.le(_, L.pow2(32n)); N.le_refl(L.pow2(32n)))
  scaled_mass(xs, 17n, word, slots, {==}, room, bound, widths, fit)

def representable(+xs: List<&2, B.Code>, +es: List<&2, B.Encoding>, +n: A.Tree, +word: Nat, +slots: Nat, +power: {L.pow2(16n) == slots : Nat},
    valid: Valid.Valid<xs, n, word>, eq: {B.Huff.encode_codes(xs) == Some{es} : Maybe<&2, List<&2, B.Encoding>>}) ->
    N.lt(Nat.add(Seq.span(es), 31n), L.pow2(35n)):
  Valid.Accepted{+full, fit, +widths, ready} = valid
  +out = Meta.select(xs, Nil{})
  +exact = Equal.trans(Nat, Seq.span(es), mass(Meta.metadata(es)), mass(xs), span_metadata(es),
    Equal.trans(Nat, mass(Meta.metadata(es)), mass(out), mass(xs),
      Equal.cong(List<&2, B.Code>, Nat, mass, Meta.metadata(es), out, Native.selected(xs, es, eq)),
      Equal.trans(Nat, mass(out), Nat.add(mass(xs), 0n), mass(xs), mass_selected(xs, Nil{}), N.add_zero(mass(xs)))))
  %Equal.sym(Nat, Seq.span(es), mass(xs), exact) : N.lt(Nat.add(_, 31n), L.pow2(35n))
  packed_room(mass(xs), slots, power, mass_capacity(xs, word, slots, power, full, widths, Initial.accepted(xs, n, word, full, fit, widths, ready)))
