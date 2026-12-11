import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import ./protobuf.bend as P
import ./varint-encode-proof.bend as V
import ./varint-width-proof.bend as Width
import ./varint-wire-write-proof.bend as W
import ../bytes/append-proof.bend as Packed

def cap_at(cap: U32) -> Nat:
  U32.to_nat(U32.min(cap, 2147483647))

def size(+n: U32, +wire: String) -> Nat:
  Nat.add(U32.to_nat(n), String.length(wire))

def before(+n: U32, +cap: U32, fits: N.le(Nat.add(U32.to_nat(n), 1n), cap_at(cap))) ->
    {U32.is_lt(n, U32.min(cap, 2147483647)) == True{} : Bool}:
  +m = U32.min(cap, 2147483647)
  %Equal.sym(Bool, U32.is_lt(n, m), Nat.is_lt(U32.to_nat(n), U32.to_nat(m)), L.u32_is_lt_nat(n, m)) : {_ == True{} : Bool}
  N.lt_of_lt_of_le(U32.to_nat(n), Nat.add(U32.to_nat(n), 1n), U32.to_nat(m),
    (%Equal.sym(Nat, Nat.add(U32.to_nat(n), 1n), 1n+U32.to_nat(n), N.add_comm(U32.to_nat(n), 1n)) : N.lt(U32.to_nat(n), _); N.lt_succ_self(U32.to_nat(n))), fits)

def one_le(+n: U32, +tail: String) -> N.le(Nat.add(U32.to_nat(n), 1n), Nat.add(U32.to_nat(n), 1n+String.length(tail))):
  N.add_le_add_left(1n, 1n+String.length(tail), U32.to_nat(n), N.succ_le_succ(0n, String.length(tail), N.zero_le(String.length(tail))))

def room(+n: U32, +cap: U32, +bound: Nat, +b: U32, +rest: String,
    enough: N.le(size(n, SCon{Chr{b}, rest}), cap_at(cap)), margin: N.lt(Nat.add(size(n, SCon{Chr{b}, rest}), 3n), bound)) -> W.Room(n, cap, bound):
  +end = size(n, SCon{Chr{b}, rest})
  +pos = Nat.add(U32.to_nat(n), 1n)
  +h = one_le(n, rest)
  (before(n, cap, N.le_trans(pos, end, cap_at(cap), h, enough)),
    N.lt_of_le_of_lt(Nat.add(pos, 3n), Nat.add(end, 3n), bound, N.add_le_add_right(pos, end, 3n, h), margin))

def next_index(+n: U32, +b: U32, +rest: String, +bound: Nat, margin: N.lt(Nat.add(size(n, SCon{Chr{b}, rest}), 3n), bound),
    wide: N.le(bound, L.pow2(32n))) -> {U32.to_nat(U32.add(n, 1)) == Nat.add(U32.to_nat(n), 1n) : Nat}:
  +pos = Nat.add(U32.to_nat(n), 1n)
  +end = size(n, SCon{Chr{b}, rest})
  +h : N.lt(pos, bound) =
    N.lt_of_le_of_lt(pos, Nat.add(end, 3n), bound, N.le_trans(pos, end, Nat.add(end, 3n), one_le(n, rest), N.le_add_right(end, 3n)), margin)
  +h1 : N.lt(1n+U32.to_nat(n), bound) = (%N.add_comm(U32.to_nat(n), 1n) : N.lt(_, bound); h)
  Equal.trans(Nat, U32.to_nat(U32.add(n, 1)), 1n+U32.to_nat(n), pos,
    Packed.add_one_nat(n, N.lt_of_lt_of_le(1n+U32.to_nat(n), bound, L.pow2(32n), h1, wide)), N.add_comm(1n, U32.to_nat(n)))

def next_size(+n: U32, +b: U32, +rest: String, e: {U32.to_nat(U32.add(n, 1)) == Nat.add(U32.to_nat(n), 1n) : Nat}) ->
    {size(U32.add(n, 1), rest) == size(n, SCon{Chr{b}, rest}) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.add(n, 1)), Nat.add(U32.to_nat(n), 1n), e) :
    {Nat.add(_, String.length(rest)) == size(n, SCon{Chr{b}, rest}) : Nat}
  N.add_assoc(U32.to_nat(n), 1n, String.length(rest))

def final(fuel: Nat, +w: P.Word64) -> Type:
  match fuel:
    case 0n: Empty
    case 1n+p: {P.write_varint.done(Width.iterate(p, w)) == True{} : Bool}

def tail(p: Nat, +w: P.Word64, +n: U32, +cap: U32, +bound: Nat,
    eq: {P.write_varint.done(w) == False{} : Bool}, last: final(1n+p, w),
    +fit: N.le(size(n, W.octets(1n+p, False{}, w)), cap_at(cap)),
    +margin: N.lt(Nat.add(size(n, W.octets(1n+p, False{}, w)), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    rec: @m: U32 -> @+d: P.Word64 -> final(p, d) -> N.le(size(m, W.octets(p, P.write_varint.done(d), d)), cap_at(cap)) ->
      N.lt(Nat.add(size(m, W.octets(p, P.write_varint.done(d), d)), 3n), bound) -> W.Space(p, P.write_varint.done(d), d, m, cap, bound)) ->
    W.Space(1n+p, False{}, w, n, cap, bound):
  match p:
    case 0n:
      Empty.absurd(W.Space(1n, False{}, w, n, cap, bound), BoolProof.false_ne_true()(Equal.trans(Bool, False{}, P.write_varint.done(w), True{}, Equal.sym(Bool, P.write_varint.done(w), False{}, eq), last)))
    case 1n+ +q:
      +v = V.continuation(Width.lo(w))
      +w2 = P.Word64.shr7(w)
      +rest = W.octets(1n+q, P.write_varint.done(w2), w2)
      +ns = Equal.sym(Nat, size(U32.add(n, 1), rest), size(n, SCon{Chr{v}, rest}), next_size(n, v, rest, next_index(n, v, rest, bound, margin, wide)))
      (room(n, cap, bound, v, rest, fit, margin),
        rec(U32.add(n, 1), w2, last,
          (%ns : N.le(_, cap_at(cap)); fit), (%ns : N.lt(Nat.add(_, 3n), bound); margin)))
def plan(fuel: Nat, stop: Bool, +w: P.Word64, +n: U32, +cap: U32, +bound: Nat,
    e: {P.write_varint.done(w) == stop : Bool}, last: final(fuel, w),
    +fit: N.le(size(n, W.octets(fuel, stop, w)), cap_at(cap)),
    +margin: N.lt(Nat.add(size(n, W.octets(fuel, stop, w)), 3n), bound), +wide: N.le(bound, L.pow2(32n))) ->
    W.Space(fuel, stop, w, n, cap, bound):
  match fuel stop:
    case 0n _:
      last
    case 1n+p True{}:
      room(n, cap, bound, Width.lo(w), SNil{}, fit, margin)
    case 1n+ +p False{}:
      tail(p, w, n, cap, bound, e, last, fit, margin, wide,
        m => +d => nextlast => use_capacity => use_margin => plan(p, P.write_varint.done(d), d, m, cap, bound, {==}, nextlast, use_capacity, use_margin, wide))


def Encoded(r: Result<&2, &1, P.Error, B.Bytes>, +text: String) -> Type:
  &n: U32 -> &t: Tree.Tree<U32> -> {r == Done{V.bytes(n, t)} : Result<&2, &1, P.Error, B.Bytes>} &
    {W.observe(n, t) == text : String} & W.canon(n, t)

def observed(+r: V.Written, +text: String, h: W.Writes(r, text)) -> Encoded(V.view(r), text):
  (+n, (+t, (written, (obs, clean)))) = h
  (n, (t, (Equal.cong(V.Written, Result<&2, &1, P.Error, B.Bytes>, V.view, r, V.Wrote{n, t}, written), (obs, clean))))

def with_last(+w: P.Word64, +n: U32, +t: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    end: {P.write_varint.done(Width.iterate(9n, w)) == True{} : Bool} & {U32.is_le(Width.lo(Width.iterate(9n, w)), 1) == True{} : Bool},
    h: W.canon(n, t), fit: N.le(size(n, W.octets(10n, P.write_varint.done(w), w)), cap_at(cap)),
    margin: N.lt(Nat.add(size(n, W.octets(10n, P.write_varint.done(w), w)), 3n), bound), +wide: N.le(bound, L.pow2(32n))) ->
    Encoded(P.write_varint(w, V.bytes(n, t), cap), W.observe(n, t) ++ W.octets(10n, P.write_varint.done(w), w)):
  (last, last_byte) = end
  +stop = P.write_varint.done(w)
  +wire = W.octets(10n, stop, w)
  %Equal.sym(Result<&2, &1, P.Error, B.Bytes>, P.write_varint(w, V.bytes(n, t), cap), V.view(V.go(10n, V.Wrote{n, t}, stop, w, cap)), V.exact(10n, stop, w, n, t, cap)) :
    Encoded(_, W.observe(n, t) ++ wire)
  observed(V.go(10n, V.Wrote{n, t}, stop, w, cap), W.observe(n, t) ++ wire,
    W.exact(10n, stop, w, n, t, cap, bound, {==}, h, plan(10n, stop, w, n, cap, bound, {==}, last, fit, margin, wide), wide))

def encode(+w: P.Word64, +n: U32, +t: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    h: W.canon(n, t), fit: N.le(size(n, W.octets(10n, P.write_varint.done(w), w)), cap_at(cap)),
    margin: N.lt(Nat.add(size(n, W.octets(10n, P.write_varint.done(w), w)), 3n), bound), wide: N.le(bound, L.pow2(32n))) ->
    Encoded(P.write_varint(w, V.bytes(n, t), cap), W.observe(n, t) ++ W.octets(10n, P.write_varint.done(w), w)):
  with_last(w, n, t, cap, bound, Width.final64(w), h, fit, margin, wide)

def write_fits(+n: U32, +m: U32, +cap: U32, fit: N.le(Nat.add(U32.to_nat(n), U32.to_nat(m)), cap_at(cap))) ->
    {Bool.and(U32.is_le(n, U32.min(cap, 2147483647)), U32.is_le(m, U32.sub(U32.min(cap, 2147483647), n))) == True{} : Bool}:
  %Equal.sym(Bool, B.fits(U32.min(cap, 2147483647), m, n), Nat.is_le(Nat.add(U32.to_nat(m), U32.to_nat(n)), cap_at(cap)), L.u32_fits_nat(U32.min(cap, 2147483647), m, n)) : {_ == True{} : Bool}
  %N.add_comm(U32.to_nat(n), U32.to_nat(m)) : N.le(_, cap_at(cap))
  fit

def chain(-first: Result<&2, &1, P.Error, B.Bytes>, +left: String, +right: String,
    -next: B.Bytes -> Result<&2, &1, P.Error, B.Bytes>, h: Encoded(first, left),
    after: @+n: U32 -> @+t: Tree.Tree<U32> -> {W.observe(n, t) == left : String} -> W.canon(n, t) ->
      Encoded(next(V.bytes(n, t)), left ++ right)) ->
    Encoded(Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, first, next), left ++ right):
  (+n, (+t, (e, (text, clean)))) = h
  %Equal.sym(Result<&2, &1, P.Error, B.Bytes>, first, Done{V.bytes(n, t)}, e) :
    Encoded(Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, _, next), left ++ right)
  after(n, t, text, clean)

def written_size(+i: U32, +t: Tree.Tree<U32>, +j: U32, +a: Tree.Tree<U32>, +s: String,
    e: {W.observe(j, a) == W.observe(i, t) ++ s : String}) -> {U32.to_nat(j) == size(i, s) : Nat}:
  +x = W.observe(i, t)
  +l = String.length(s)
  +obs = W.observe(j, a)
  Equal.trans(Nat, U32.to_nat(j), String.length(obs), size(i, s),
    Equal.sym(Nat, String.length(obs), U32.to_nat(j), W.observed_length(j, a)),
    (%Equal.sym(String, obs, x ++ s, e) : {String.length(_) == size(i, s) : Nat};
     %Equal.sym(Nat, String.length(x ++ s), Nat.add(String.length(x), l), Packed.length_append(x, s)) : {_ == size(i, s) : Nat};
     Equal.cong(Nat, Nat, n => Nat.add(n, l), String.length(x), U32.to_nat(i), W.observed_length(i, t))))

def step_size(+i: U32, +t: Tree.Tree<U32>, +j: U32, +a: Tree.Tree<U32>, +l: String, +r: String,
    e: {W.observe(j, a) == W.observe(i, t) ++ l : String}) -> {size(j, r) == size(i, l ++ r) : Nat}:
  %Equal.sym(Nat, U32.to_nat(j), size(i, l), written_size(i, t, j, a, l, e)) : {Nat.add(_, String.length(r)) == size(i, l ++ r) : Nat}
  %Equal.sym(Nat, String.length(l ++ r), Nat.add(String.length(l), String.length(r)), Packed.length_append(l, r)) :
    {Nat.add(size(i, l), String.length(r)) == Nat.add(U32.to_nat(i), _) : Nat}
  N.add_assoc(U32.to_nat(i), String.length(l), String.length(r))

def join_step(+i: U32, +t: Tree.Tree<U32>, +j: U32, +a: Tree.Tree<U32>, +l: String, +r: String, +cap: U32, +bound: Nat,
    -next: B.Bytes -> Result<&2, &1, P.Error, B.Bytes>, +resize: {W.observe(j, a) == W.observe(i, t) ++ l : String},
    fits: N.le(size(i, l ++ r), cap_at(cap)), room: N.lt(Nat.add(size(i, l ++ r), 3n), bound), clean: W.canon(j, a),
    writer: W.canon(j, a) -> N.le(size(j, r), cap_at(cap)) -> N.lt(Nat.add(size(j, r), 3n), bound) ->
      Encoded(next(V.bytes(j, a)), W.observe(j, a) ++ r)) ->
    Encoded(next(V.bytes(j, a)), (W.observe(i, t) ++ l) ++ r):
  +e = step_size(i, t, j, a, l, r, resize)
  %resize : Encoded(next(V.bytes(j, a)), _ ++ r)
  writer(clean, (%Equal.sym(Nat, size(j, r), size(i, l ++ r), e) : N.le(_, cap_at(cap)); fits),
    (%Equal.sym(Nat, size(j, r), size(i, l ++ r), e) : N.lt(Nat.add(_, 3n), bound); room))

def join_write(+i: U32, +t: Tree.Tree<U32>, +l: String, +r: String, +cap: U32, +bound: Nat,
    -first: Result<&2, &1, P.Error, B.Bytes>, -next: B.Bytes -> Result<&2, &1, P.Error, B.Bytes>,
    fits: N.le(size(i, l ++ r), cap_at(cap)), room: N.lt(Nat.add(size(i, l ++ r), 3n), bound),
    written: Encoded(first, W.observe(i, t) ++ l),
    writer: @+j: U32 -> @+a: Tree.Tree<U32> -> W.canon(j, a) -> N.le(size(j, r), cap_at(cap)) -> N.lt(Nat.add(size(j, r), 3n), bound) ->
      Encoded(next(V.bytes(j, a)), W.observe(j, a) ++ r)) ->
    Encoded(Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, first, next), W.observe(i, t) ++ (l ++ r)):
  %Packed.append_assoc(W.observe(i, t), l, r) : Encoded(Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, first, next), _)
  chain(first, W.observe(i, t) ++ l, r, next, written,
    +j => +a => obs => clean => join_step(i, t, j, a, l, r, cap, bound, next, obs, fits, room, clean, writer(j, a)))

def left_size(+i: U32, +l: String, +r: String) -> N.le(size(i, l), size(i, l ++ r)):
  %Equal.sym(Nat, String.length(l ++ r), Nat.add(String.length(l), String.length(r)), Packed.length_append(l, r)) :
    N.le(size(i, l), Nat.add(U32.to_nat(i), _))
  N.add_le_add_left(String.length(l), Nat.add(String.length(l), String.length(r)), U32.to_nat(i), N.le_add_right(String.length(l), String.length(r)))

def left_fit(+i: U32, +l: String, +r: String, +cap: U32, fit: N.le(size(i, l ++ r), cap_at(cap))) -> N.le(size(i, l), cap_at(cap)):
  N.le_trans(size(i, l), size(i, l ++ r), cap_at(cap), left_size(i, l, r), fit)

def left_room(+i: U32, +l: String, +r: String, +bound: Nat, room: N.lt(Nat.add(size(i, l ++ r), 3n), bound)) ->
    N.lt(Nat.add(size(i, l), 3n), bound):
  N.lt_of_le_of_lt(Nat.add(size(i, l), 3n), Nat.add(size(i, l ++ r), 3n), bound, N.add_le_add_right(size(i, l), size(i, l ++ r), 3n, left_size(i, l, r)), room)
