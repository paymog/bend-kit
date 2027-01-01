import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/bytes.bend as Bytes
import ../bytes/append-proof.bend as Packed
import ./protobuf.bend as P
import ./varint-encode-proof.bend as V
import ./varint-width-proof.bend as Width
import ./varint-octet-proof.bend as Octet
import ./byte-append-proof.bend as Append

def octets(fuel: Nat, stop: Bool, +w: P.Word64) -> String:
  match fuel stop:
    case 0n _:
      SNil{}
    case 1n+p True{}:
      SCon{Chr{Width.lo(w)}, SNil{}}
    case 1n+p False{}:
      +next = P.Word64.shr7(w)
      SCon{Chr{V.continuation(Width.lo(w))}, octets(p, P.write_varint.done(next), next)}

def Room(+n: U32, +cap: U32, +bound: Nat) -> Type:
  {V.limit(n, cap) == True{} : Bool} & N.lt(Nat.add(Nat.add(U32.to_nat(n), 1n), 3n), bound)

def Space(fuel: Nat, stop: Bool, +w: P.Word64, +n: U32, +cap: U32, +bound: Nat) -> Type:
  match fuel stop:
    case 0n _: Empty
    case 1n+p True{}: Room(n, cap, bound)
    case 1n+p False{}:
      +next = P.Word64.shr7(w)
      Room(n, cap, bound) & Space(p, P.write_varint.done(next), next, U32.add(n, 1), cap, bound)

def canon(+n: U32, t: Tree.Tree<U32>) -> Data:
  {Bytes.canonical(Bytes.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool}

def observe(+n: U32, t: Tree.Tree<U32>) -> String:
  Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)})

def Writes(+r: V.Written, +str: String) -> Type:
  &n: U32 -> &t: Tree.Tree<U32> -> {r == V.Wrote{n, t} : V.Written} & {observe(n, t) == str : String} & canon(n, t)

def single(+n: U32, +t: Tree.Tree<U32>, +v: U32, +cap: U32, +bound: Nat,
    fit: {Bytes.b8(v) == v : U32}, h: canon(n, t), space: Room(n, cap, bound), wide: N.le(bound, L.pow2(32n))) ->
    Writes(V.byte_if(V.limit(n, cap), n, t, v), observe(n, t) ++ SCon{Chr{v}, SNil{}}):
  (ok, bound_step) = space
  %Equal.sym(Bool, V.limit(n, cap), True{}, ok) : Writes(V.byte_if(_, n, t, v), observe(n, t) ++ SCon{Chr{v}, SNil{}})
  (U32.add(n, 1), (V.next(n, t, v), ({==}, Append.extend(n, t, v, fit, bound, bound_step, wide, h))))

def frame(+r: V.Written, +pre: String, +byte: U32, +suffix: String, +new: String,
    e: {new == pre ++ SCon{Chr{byte}, SNil{}} : String}, h: Writes(r, new ++ suffix)) ->
    Writes(r, pre ++ SCon{Chr{byte}, suffix}):
  %Equal.sym(String, pre ++ SCon{Chr{byte}, suffix}, (pre ++ SCon{Chr{byte}, SNil{}}) ++ suffix,
    Equal.sym(String, (pre ++ SCon{Chr{byte}, SNil{}}) ++ suffix, pre ++ SCon{Chr{byte}, suffix}, Packed.append_assoc(pre, SCon{Chr{byte}, SNil{}}, suffix))) : Writes(r, _)
  %e : Writes(r, _ ++ suffix)
  h

def extend_step(+fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +v: U32, +w: P.Word64, +cap: U32,
    rec: canon(U32.add(n, 1), V.next(n, t, v)) ->
      Writes(V.go(fuel, V.Wrote{U32.add(n, 1), V.next(n, t, v)}, P.write_varint.done(w), w, cap), observe(U32.add(n, 1), V.next(n, t, v)) ++ octets(fuel, P.write_varint.done(w), w)),
    h: {observe(U32.add(n, 1), V.next(n, t, v)) == observe(n, t) ++ SCon{Chr{v}, SNil{}} : String} & canon(U32.add(n, 1), V.next(n, t, v))) ->
    Writes(V.go(fuel, V.Wrote{U32.add(n, 1), V.next(n, t, v)}, P.write_varint.done(w), w, cap), observe(n, t) ++ SCon{Chr{v}, octets(fuel, P.write_varint.done(w), w)}):
  (text, hc) = h
  frame(V.go(fuel, V.Wrote{U32.add(n, 1), V.next(n, t, v)}, P.write_varint.done(w), w, cap), observe(n, t), v, octets(fuel, P.write_varint.done(w), w), observe(U32.add(n, 1), V.next(n, t, v)), text, rec(hc))

def next_step(+fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +v: U32, +w: P.Word64, +cap: U32, +bound: Nat,
    h: canon(n, t), space: Room(n, cap, bound), +wide: N.le(bound, L.pow2(32n)),
    rec: canon(U32.add(n, 1), V.next(n, t, v)) ->
      Writes(V.go(fuel, V.Wrote{U32.add(n, 1), V.next(n, t, v)}, P.write_varint.done(w), w, cap), observe(U32.add(n, 1), V.next(n, t, v)) ++ octets(fuel, P.write_varint.done(w), w)),
    fit: {Bytes.b8(v) == v : U32}) ->
    Writes(V.go(fuel, V.byte_if(V.limit(n, cap), n, t, v), P.write_varint.done(w), w, cap), observe(n, t) ++ SCon{Chr{v}, octets(fuel, P.write_varint.done(w), w)}):
  (ok, bound_step) = space
  %Equal.sym(Bool, V.limit(n, cap), True{}, ok) :
    Writes(V.go(fuel, V.byte_if(_, n, t, v), P.write_varint.done(w), w, cap), observe(n, t) ++ SCon{Chr{v}, octets(fuel, P.write_varint.done(w), w)})
  extend_step(fuel, n, t, v, w, cap, rec, Append.extend(n, t, v, fit, bound, bound_step, wide, h))

def end(+fuel: Nat, w: P.Word64, +n: U32, +t: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    flag: {U32.is_zero(Width.hi(w)) == True{} : Bool} & {U32.is_lt(Width.lo(w), 128) == True{} : Bool},
    h: canon(n, t), room: Room(n, cap, bound), wide: N.le(bound, L.pow2(32n))) ->
    Writes(V.go(1n+fuel, V.Wrote{n, t}, True{}, w, cap), observe(n, t) ++ octets(1n+fuel, True{}, w)):
  P.Word64{hi, +l} = w
  (zero, low) = flag
  single(n, t, l, cap, bound, Octet.last_octet(l, low), h, room, wide)

def exact(fuel: Nat, stop: Bool, +w: P.Word64, +n: U32, +t: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    eq: {P.write_varint.done(w) == stop : Bool}, h: canon(n, t), room: Space(fuel, stop, w, n, cap, bound), +wide: N.le(bound, L.pow2(32n))) ->
    Writes(V.go(fuel, V.Wrote{n, t}, stop, w, cap), observe(n, t) ++ octets(fuel, stop, w)):
  match fuel stop:
    case 0n _:
      Empty.absurd(Writes(V.go(0n, V.Wrote{n, t}, stop, w, cap), observe(n, t) ++ octets(0n, stop, w)), room)
    case 1n+p True{}:
      end(p, w, n, t, cap, bound, Octet.prefix(w, eq), h, room, wide)
    case 1n+ +p False{}:
      P.Word64{+hi, +lo} = w
      (space, rest_room) = room
      +v = V.continuation(lo)
      +rest = P.Word64.shr7(P.Word64{hi, lo})
      next_step(p, n, t, v, rest, cap, bound, h, space, wide,
        hc => exact(p, P.write_varint.done(rest), rest, U32.add(n, 1), V.next(n, t, v), cap, bound, {==}, hc, rest_room, wide), Octet.more_octet(lo))

def observe_loop_length(+f: Nat, +t: Tree.Tree<U32>, +i: U32, +acc: String, +v: U32) ->
    {String.length(Packed.to.go(f, t, i, acc, v)) == Nat.add(f, String.length(acc)) : Nat}:
  match f:
    case 0n: {==}
    case 1n+ +p:
      %N.add_succ(p, String.length(acc)) : {String.length(Packed.to.go(p, t, U32.sub(i, 1), SCon{Chr{v}, acc}, Packed.peek(t, U32.sub(i, 1)))) == _ : Nat}
      observe_loop_length(p, t, U32.sub(i, 1), SCon{Chr{v}, acc}, Packed.peek(t, U32.sub(i, 1)))

def observed_length(+n: U32, +t: Tree.Tree<U32>) -> {String.length(observe(n, t)) == U32.to_nat(n) : Nat}:
  %Equal.sym(String, observe(n, t), Packed.to_string(n, t), Packed.to_bridge(n, t)) : {String.length(_) == U32.to_nat(n) : Nat}
  %N.add_zero(U32.to_nat(n)) : {String.length(Packed.to_string(n, t)) == _ : Nat}
  observe_loop_length(U32.to_nat(n), t, U32.sub(n, 1), SNil{}, Packed.peek(t, U32.sub(n, 1)))
