import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ./wire-cursor-proof.bend as Window
import ./varint-wire-read-proof.bend as R
import ./varint-wire-write-proof.bend as W

def head(s: String) -> U32:
  match s:
    case SNil{}: 0
    case SCon{Chr{v}, tail}: v

def rest(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{v, tail}: tail

def forward_reads(s: String, +t: Tree.Tree<U32>, +i: U32, +bound: Nat,
    +wide: N.le(bound, L.pow2(32n)), +room: N.lt(Nat.add(String.length(s), U32.to_nat(i)), bound),
    e: {Packed.forward(String.length(s), t, i, SNil{}) == s : String}) -> Packed.Reads(s, t, i):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+v}, +tail}:
      +n = String.length(tail)
      +i1 = U32.add(i, 1)
      +p = Packed.peek(t, i)
      +r = Packed.forward(n, t, i1, SNil{})
      +es = Equal.trans(String, SCon{Chr{p}, r}, Packed.forward(1n+n, t, i, SNil{}), SCon{Chr{v}, tail},
        Equal.sym(String, Packed.forward(1n+n, t, i, SNil{}), SCon{Chr{p}, r}, Packed.forward_cons(n, t, i, SNil{}, bound, wide, room)), e)
      +step = Packed.add_one_nat(i, N.lt_of_lt_of_le(1n+U32.to_nat(i), bound, L.pow2(32n),
        N.lt_of_le_of_lt(1n+U32.to_nat(i), 1n+Nat.add(n, U32.to_nat(i)), bound,
          N.succ_le_succ(U32.to_nat(i), Nat.add(n, U32.to_nat(i)), N.le_add_left(U32.to_nat(i), n)), room), wide))
      +room1 : N.lt(Nat.add(n, U32.to_nat(i1)), bound) =
        %Equal.sym(Nat, U32.to_nat(i1), 1n+U32.to_nat(i), step) : N.lt(Nat.add(n, _), bound)
        %Equal.sym(Nat, Nat.add(n, 1n+U32.to_nat(i)), 1n+Nat.add(n, U32.to_nat(i)), N.add_succ(n, U32.to_nat(i))) : N.lt(_, bound)
        room
      (Equal.cong(String, U32, head, SCon{Chr{p}, r}, SCon{Chr{v}, tail}, es),
       forward_reads(tail, t, i1, bound, wide, room1, Equal.cong(String, String, rest, SCon{Chr{p}, r}, SCon{Chr{v}, tail}, es)))

def skip(before: String, +s: String, +t: Tree.Tree<U32>, +i: U32, h: Packed.Reads(before ++ s, t, i)) ->
    Packed.Reads(s, t, Packed.advance(String.length(before), i)):
  match before:
    case SNil{}: h
    case SCon{Chr{v}, tail}:
      (one, more) = h
      skip(tail, s, t, U32.add(i, 1), more)

def size_observation(+n: U32, +t: Tree.Tree<U32>, +s: String, obs: {W.observe(n, t) == s : String}) ->
    {String.length(s) == U32.to_nat(n) : Nat}:
  %obs : {String.length(_) == U32.to_nat(n) : Nat}
  W.observed_length(n, t)

def whole(+n: U32, +t: Tree.Tree<U32>, +s: String, +bound: Nat,
    +wide: N.le(bound, L.pow2(32n)), +room: N.lt(U32.to_nat(n), bound), +en: {String.length(s) == U32.to_nat(n) : Nat},
    obs: {W.observe(n, t) == s : String}) -> Packed.Reads(s, t, 0):
  +a = String.length(s)
  +end : N.lt(Nat.add(a, 0n), bound) = (%Equal.sym(Nat, Nat.add(a, 0n), a, N.add_zero(a)) : N.lt(_, bound); %Equal.sym(Nat, a, U32.to_nat(n), en) : N.lt(_, bound); room)
  +ei = L.u32_to_nat_inj(Packed.advance(a, 0), n,
    Equal.trans(Nat, U32.to_nat(Packed.advance(a, 0)), Nat.add(a, 0n), U32.to_nat(n), Packed.advance_nat(a, 0, bound, wide, end),
      Equal.trans(Nat, Nat.add(a, 0n), a, U32.to_nat(n), N.add_zero(a), en)))
  +ef = Packed.forward_to(a, t, n, Equal.sym(Nat, a, U32.to_nat(n), en), ei)
  forward_reads(s, t, 0, bound, wide, end,
    (%ef : {_ == s : String}; %Packed.to_bridge(n, t) : {_ == s : String}; obs))

def span_length(+before: String, +mid: String, +after: String) ->
    N.le(Nat.add(String.length(mid), String.length(before)), String.length(before ++ (mid ++ after))):
  +b = String.length(before)
  +m = String.length(mid)
  +a = String.length(after)
  %Equal.sym(Nat, String.length(before ++ (mid ++ after)), Nat.add(b, String.length(mid ++ after)), Packed.length_append(before, mid ++ after)) :
    N.le(Nat.add(m, b), _)
  %Equal.sym(Nat, String.length(mid ++ after), Nat.add(m, a), Packed.length_append(mid, after)) :
    N.le(Nat.add(m, b), Nat.add(b, _))
  %Equal.sym(Nat, Nat.add(m, b), Nat.add(b, m), N.add_comm(m, b)) :
    N.le(_, Nat.add(b, Nat.add(m, a)))
  N.add_le_add_left(m, Nat.add(m, a), b, N.le_add_right(m, a))

def inside_span(+n: U32, +t: Tree.Tree<U32>, +i: U32, +before: String, +mid: String, +after: String,
    obs: {W.observe(n, t) == before ++ (mid ++ after) : String}, start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    N.le(Nat.add(String.length(mid), U32.to_nat(i)), U32.to_nat(n)):
  +es = size_observation(n, t, before ++ (mid ++ after), obs)
  %Equal.sym(Nat, U32.to_nat(i), String.length(before), start) : N.le(Nat.add(String.length(mid), _), U32.to_nat(n))
  %es : N.le(Nat.add(String.length(mid), String.length(before)), _)
  span_length(before, mid, after)

def end_index(+n: U32, +i: U32, +before: String, +mid: String, +bound: Nat, room: N.lt(U32.to_nat(n), bound), wide: N.le(bound, L.pow2(32n)),
    fit: N.le(Nat.add(String.length(mid), U32.to_nat(i)), U32.to_nat(n)), start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    {U32.to_nat(Packed.advance(String.length(mid), i)) == String.length(before ++ mid) : Nat}:
  +m = String.length(mid)
  +b = String.length(before)
  +u = U32.to_nat(i)
  +r = N.lt_of_le_of_lt(Nat.add(m, u), U32.to_nat(n), bound, fit, room)
  Equal.trans(Nat, U32.to_nat(Packed.advance(m, i)), Nat.add(m, u), String.length(before ++ mid), Packed.advance_nat(m, i, bound, wide, r),
    Equal.trans(Nat, Nat.add(m, u), Nat.add(b, m), String.length(before ++ mid),
      (%Equal.sym(Nat, u, b, start) : {Nat.add(m, _) == Nat.add(b, m) : Nat}; N.add_comm(m, b)),
      Equal.sym(Nat, String.length(before ++ mid), Nat.add(b, m), Packed.length_append(before, mid))))

def segment(+n: U32, +t: Tree.Tree<U32>, +before: String, +mid: String, +after: String, +i: U32, +bound: Nat,
    +room: N.lt(U32.to_nat(n), bound), +wide: N.le(bound, L.pow2(32n)),
    +obs: {W.observe(n, t) == before ++ (mid ++ after) : String}, +start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    N.le(Nat.add(String.length(mid), U32.to_nat(i)), U32.to_nat(n)) & Packed.Reads(mid, t, i):
  +s = before ++ (mid ++ after)
  +es = size_observation(n, t, s, obs)
  +p = Packed.advance(String.length(before), 0)
  +inside = inside_span(n, t, i, before, mid, after, obs, start)
  +base : N.le(String.length(before), U32.to_nat(n)) = N.le_trans(String.length(before), Nat.add(String.length(mid), U32.to_nat(i)), U32.to_nat(n),
    (%start : N.le(_, Nat.add(String.length(mid), U32.to_nat(i))); N.le_add_left(U32.to_nat(i), String.length(mid))), inside)
  +left : N.lt(Nat.add(String.length(before), 0n), bound) =
    %Equal.sym(Nat, Nat.add(String.length(before), 0n), String.length(before), N.add_zero(String.length(before))) : N.lt(_, bound)
    N.lt_of_le_of_lt(String.length(before), U32.to_nat(n), bound, base, room)
  +ep = L.u32_to_nat_inj(p, i, Equal.trans(Nat, U32.to_nat(p), Nat.add(String.length(before), 0n), U32.to_nat(i),
    Packed.advance_nat(String.length(before), 0, bound, wide, left),
    Equal.trans(Nat, Nat.add(String.length(before), 0n), String.length(before), U32.to_nat(i), N.add_zero(String.length(before)), Equal.sym(Nat, U32.to_nat(i), String.length(before), start))))
  (inside, (%ep : Packed.Reads(mid, t, _); Window.prefix(mid, after, t, p, skip(before, mid ++ after, t, 0, whole(n, t, s, bound, wide, room, es, obs)))))

def cursor_reads(+n: U32, +t: Tree.Tree<U32>, +i: U32, +mid: String,
    h: N.le(Nat.add(String.length(mid), U32.to_nat(i)), U32.to_nat(n)) & Packed.Reads(mid, t, i)) ->
    R.Reads(mid, Window.at(n, t, i), Window.at(n, t, Packed.advance(String.length(mid), i))):
  (inside, reads) = h
  Window.witness(mid, n, t, i, reads, inside)

def cursor_segment(+n: U32, +t: Tree.Tree<U32>, +before: String, +mid: String, +after: String, +i: U32, +bound: Nat,
    room: N.lt(U32.to_nat(n), bound), wide: N.le(bound, L.pow2(32n)),
    obs: {W.observe(n, t) == before ++ (mid ++ after) : String}, start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    R.Reads(mid, Window.at(n, t, i), Window.at(n, t, Packed.advance(String.length(mid), i))):
  cursor_reads(n, t, i, mid, segment(n, t, before, mid, after, i, bound, room, wide, obs, start))
