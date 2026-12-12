import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ./protobuf.bend as P
import ./varint-split-proof.bend as Split
import ./varint-encode-proof.bend as V
import ./varint-width-proof.bend as Width
import ./varint-octet-proof.bend as Octet
import ./varint-wire-write-proof.bend as W
import ./varint-wire-flags-proof.bend as Flags
import ./varint-join-proof.bend as J
import ./varint-wire-read-proof.bend as R
import ./cursor-proof.bend as C
import ./varint-lane-proof.bend as Lane
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./wire-cursor-proof.bend as Window
import ./wire-segment-proof.bend as Segment
import ./varint-acc-proof.bend as A

def length(+fuel: Nat, stop: Bool, +w: P.Word64) -> N.le(String.length(W.octets(fuel, stop, w)), fuel):
  match fuel stop:
    case 0n _: {==}
    case 1n+p True{}: N.succ_le_succ(0n, p, N.zero_le(p))
    case 1n+ +p False{}:
      +rest = P.Word64.shr7(w)
      +more = P.write_varint.done(rest)
      N.succ_le_succ(String.length(W.octets(p, more, rest)), p, length(p, more, rest))

def one(w: P.Word64, +p: Nat,
    h: {U32.is_zero(Width.hi(w)) == True{} : Bool} & {U32.is_lt(Width.lo(w), 128) == True{} : Bool}) ->
    {J.join(W.octets(1n+p, True{}, w)) == w : P.Word64}:
  P.Word64{+hi, +lo} = w
  (zero, small) = h
  A.pair_eq(0, hi, U32.or(0, U32.and(lo, 127)), lo,
    Equal.sym(U32, hi, 0, Packed.u32_eq_true(hi, 0, zero)),
    Equal.trans(U32, U32.or(0, U32.and(lo, 127)), U32.and(lo, 127), lo, Lane.zero_left(U32.and(lo, 127)), Octet.small(lo, small)))

def empty_last(+w: P.Word64, +max: U32, e: {P.write_varint.done(w) == False{} : Bool}, h: Flags.Stops(1n, w, max)) ->
    {J.join(W.octets(1n, False{}, w)) == w : P.Word64}:
  (done, ignored) = h
  Empty.absurd({J.join(W.octets(1n, False{}, w)) == w : P.Word64}, BoolProof.false_ne_true()(Equal.trans(Bool, False{}, P.write_varint.done(w), True{}, Equal.sym(Bool, P.write_varint.done(w), False{}, e), done)))

def undo(fuel: Nat, stop: Bool, +w: P.Word64, +max: U32, e: {P.write_varint.done(w) == stop : Bool}, h: Flags.Stops(fuel, w, max)) ->
    {J.join(W.octets(fuel, stop, w)) == w : P.Word64}:
  match fuel stop:
    case 0n _:
      Empty.absurd({J.join(SNil{}) == w : P.Word64}, h)
    case 1n+p True{}:
      one(w, p, Octet.prefix(w, e))
    case 1n False{}:
      empty_last(w, max, e, h)
    case 2n+ +p False{}:
      P.Word64{+hi, +lo} = w
      +rest = P.Word64.shr7(P.Word64{hi, lo})
      +done = P.write_varint.done(rest)
      +tail = W.octets(1n+p, done, rest)
      %Equal.sym(P.Word64, J.join(tail), rest, undo(1n+p, done, rest, max, {==}, h)) :
        {Split.join(_, U32.and(V.continuation(lo), 127)) == P.Word64{hi, lo} : P.Word64}
      %Equal.sym(U32, U32.and(V.continuation(lo), 127), U32.and(lo, 127), Octet.same_digit(lo)) :
        {Split.join(rest, _) == P.Word64{hi, lo} : P.Word64}
      Split.inverse(P.Word64{hi, lo})

def same64(+w: P.Word64, +c: C.PbWindow, +end: C.PbWindow, reads: R.Reads(W.octets(10n, P.write_varint.done(w), w), c, end)) ->
    {P.read_varint(C.cursor(c)) == Done{(C.cursor(end), w)} : Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  +stop = P.write_varint.done(w)
  +s = W.octets(10n, stop, w)
  +decode = R.digits(s, 0, P.Word64{0, 0})
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Word64>, P.read_varint(C.cursor(c)), Done{(C.cursor(end), decode)}, R.read(10n, s, 9, 1, c, end, reads, Flags.full64(w))) :
    {_ == Done{(C.cursor(end), w)} : Result<&2, &1, P.Error, B.Cursor & P.Word64>}
  Equal.cong(P.Word64, Result<&2, &1, P.Error, B.Cursor & P.Word64>, v => Done{(C.cursor(end), v)}, decode, w,
    Equal.trans(P.Word64, decode, J.join(s), w, J.read_is_join(s, length(10n, stop, w)), undo(10n, stop, w, 1, {==}, Width.final64(w))))

def same32(+l: U32, +c: C.PbWindow, +end: C.PbWindow, reads: R.Reads(W.octets(5n, P.write_varint.done(P.Word64{0, l}), P.Word64{0, l}), c, end)) ->
    {P.read_varint32(C.cursor(c)) == Done{(C.cursor(end), P.Word64{0, l})} : Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  +w : P.Word64 = P.Word64{0, l}
  +stop = P.write_varint.done(w)
  +s = W.octets(5n, stop, w)
  +decode = R.digits(s, 0, P.Word64{0, 0})
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Word64>, P.read_varint32(C.cursor(c)), Done{(C.cursor(end), decode)}, R.read(5n, s, 4, 15, c, end, reads, Flags.full32(l))) :
    {_ == Done{(C.cursor(end), w)} : Result<&2, &1, P.Error, B.Cursor & P.Word64>}
  Equal.cong(P.Word64, Result<&2, &1, P.Error, B.Cursor & P.Word64>, v => Done{(C.cursor(end), v)}, decode, w,
    Equal.trans(P.Word64, decode, J.join(s), w, J.read_is_join(s, N.le_trans(String.length(s), 5n, 10n, length(5n, stop, w), {==})), undo(5n, stop, w, 15, {==}, Width.final32(l))))

def infeasible(+extra: Nat, +w: P.Word64, +max: U32, e: {P.write_varint.done(w) == False{} : Bool}, last: Flags.Stops(1n, w, max)) ->
    {W.octets(1n+extra, False{}, w) == W.octets(1n, False{}, w) : String}:
  (done, cap) = last
  Empty.absurd({W.octets(1n+extra, False{}, w) == W.octets(1n, False{}, w) : String}, BoolProof.false_ne_true()(Equal.trans(Bool, False{}, P.write_varint.done(w), True{}, Equal.sym(Bool, P.write_varint.done(w), False{}, e), done)))

def stable(fuel: Nat, stop: Bool, +extra: Nat, +w: P.Word64, +max: U32,
    e: {P.write_varint.done(w) == stop : Bool}, last: Flags.Stops(fuel, w, max)) ->
    {W.octets(Nat.add(fuel, extra), stop, w) == W.octets(fuel, stop, w) : String}:
  match fuel stop:
    case 0n _:
      Empty.absurd({W.octets(extra, stop, w) == SNil{} : String}, last)
    case 1n+p True{}:
      {==}
    case 1n False{}:
      infeasible(extra, w, max, e, last)
    case 2n+ +p False{}:
      +b : Char = Chr{V.continuation(Width.lo(w))}
      +rest = P.Word64.shr7(w)
      +done = P.write_varint.done(rest)
      Equal.cong(String, String, s => SCon{b, s}, W.octets(Nat.add(1n+p, extra), done, rest), W.octets(1n+p, done, rest), stable(1n+p, done, extra, rest, max, {==}, last))

def short32(+l: U32) -> {W.octets(10n, P.write_varint.done(P.Word64{0, l}), P.Word64{0, l}) == W.octets(5n, P.write_varint.done(P.Word64{0, l}), P.Word64{0, l}) : String}:
  stable(5n, P.write_varint.done(P.Word64{0, l}), 5n, P.Word64{0, l}, 15, {==}, Width.final32(l))

# Tags, lengths and values all use the same writer, but tags and lengths
# are read with a five-octet limit.
def wire(+w: P.Word64) -> String:
  W.octets(10n, P.write_varint.done(w), w)

def nonempty_if(stop: Bool, +w: P.Word64) -> N.lt(0n, String.length(W.octets(10n, stop, w))):
  match stop:
    case True{}: {==}
    case False{}:
      +rest = P.Word64.shr7(w)
      +k = String.length(W.octets(9n, P.write_varint.done(rest), rest))
      N.lt_of_succ_le(0n, 1n+k, N.succ_le_succ(0n, k, N.zero_le(k)))

def nonempty(+w: P.Word64) -> N.lt(0n, String.length(wire(w))):
  nonempty_if(P.write_varint.done(w), w)

def read64(+w: P.Word64, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String, +bound: Nat,
    room: N.lt(U32.to_nat(n), bound), wide: N.le(bound, L.pow2(32n)),
    obs: {W.observe(n, t) == before ++ (wire(w) ++ after) : String}, start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    {P.read_varint(C.cursor(Window.at(n, t, i))) ==
      Done{(C.cursor(Window.at(n, t, Packed.advance(String.length(wire(w)), i))), w)} : Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  same64(w, Window.at(n, t, i), Window.at(n, t, Packed.advance(String.length(wire(w)), i)),
    Segment.cursor_segment(n, t, before, wire(w), after, i, bound, room, wide, obs, start))

def read32(+l: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +after: String, +bound: Nat,
    room: N.lt(U32.to_nat(n), bound), wide: N.le(bound, L.pow2(32n)),
    obs: {W.observe(n, t) == before ++ (wire(P.Word64{0, l}) ++ after) : String}, start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    {P.read_varint32(C.cursor(Window.at(n, t, i))) ==
      Done{(C.cursor(Window.at(n, t, Packed.advance(String.length(wire(P.Word64{0, l})), i))), P.Word64{0, l})} : Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  +s = W.octets(5n, P.write_varint.done(P.Word64{0, l}), P.Word64{0, l})
  +e = Equal.sym(String, wire(P.Word64{0, l}), s, short32(l))
  +obs5 : {W.observe(n, t) == before ++ (s ++ after) : String} =
    %short32(l) : {W.observe(n, t) == before ++ (_ ++ after) : String}
    obs
  %e : {P.read_varint32(C.cursor(Window.at(n, t, i))) ==
    Done{(C.cursor(Window.at(n, t, Packed.advance(String.length(_), i))), P.Word64{0, l})} : Result<&2, &1, P.Error, B.Cursor & P.Word64>}
  same32(l, Window.at(n, t, i), Window.at(n, t, Packed.advance(String.length(s), i)),
    Segment.cursor_segment(n, t, before, s, after, i, bound, room, wide, obs5, start))
