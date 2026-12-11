import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/LAWS.bend as Laws
import ../lemmas/array.bend as Tree
import ./packed-append-proof.bend as Bytes
import ./packed-concat-proof.bend as Cat
import ./packed-wire-proof.bend as Packet

def Safe(+xs: List<&2, Bytes.View>) -> Type:
  Laws.all_canonical(Buffer.rl(Cat.trees(xs)))

def size(+xs: List<&2, Bytes.View>, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), fit: Bytes.room(Packet.total(xs), bound)) ->
    {Bytes.count(Cat.concat(xs)) == Packet.total(xs) : Nat}:
  +n = Packet.total(xs)
  Buffer.tsum_nat(Cat.trees(xs), 0, bound, wide, N.lt_of_le_of_lt(n, Nat.add(n, 3n), bound, N.le_add_right(n, 3n), fit))

def Facts(+xs: List<&2, Bytes.View>) -> Type:
  {Bytes.count(Cat.concat(xs)) == Packet.total(xs) : Nat} & {Bytes.observe(Cat.concat(xs)) == Packet.cat(xs) : String} & Bytes.Canonical(Cat.concat(xs))

def facts(+xs: List<&2, Bytes.View>, +bound: Nat, +wide: N.le(bound, L.pow2(32n)), +fit: Bytes.room(Packet.total(xs), bound), safe: Safe(xs)) -> Facts(xs):
  (size(xs, bound, wide, fit), Cat.facts(xs, bound, safe, fit, wide))

def direct(+a: Bytes.View, +xs: List<&2, Bytes.View>, +bound: Nat, wide: N.le(bound, L.pow2(32n)),
    +sum: Bytes.room(Nat.add(Bytes.count(a), Bytes.count(Cat.concat(xs))), bound), whole: Bytes.room(Packet.total(Con{a, xs}), bound),
    +obs: {Bytes.observe(Cat.concat(xs)) == Packet.cat(xs) : String},
    both: Facts(Con{a, xs}), pair: Bytes.Facts(a, Cat.concat(xs))) ->
    {Bytes.wire(Cat.concat(Con{a, xs})) == B.append(Bytes.wire(a), Bytes.wire(Cat.concat(xs))) : B.Bytes}:
  Bytes.View{+n, +t} = a
  (size, (text, okay)) = both
  (plen, (ptext, clean)) = pair
  +head : Bytes.View = Bytes.View{n, t}
  +v = Cat.concat(Con{head, xs})
  +p = Bytes.append(head, Cat.concat(xs))
  +h = Bytes.observe(head)
  +s = Packet.cat(xs)
  eq : {Bytes.observe(v) == Bytes.observe(p) : String} = (
    %Equal.sym(String, Bytes.observe(v), h ++ s, text) : {_ == Bytes.observe(p) : String}
    %Equal.sym(String, Bytes.observe(p), h ++ Bytes.observe(Cat.concat(xs)), ptext) : {h ++ s == _ : String}
    %Equal.sym(String, Bytes.observe(Cat.concat(xs)), s, obs) : {h ++ s == h ++ _ : String}
    {==})
  %Equal.sym(B.Bytes, B.append(Bytes.wire(head), Bytes.wire(Cat.concat(xs))), Bytes.wire(p), Bytes.bridge(head, Cat.concat(xs))) :
    {Bytes.wire(v) == _ : B.Bytes}
  Bytes.ext(v, p, okay, clean, bound,
    (%Equal.sym(Nat, Bytes.count(v), Packet.total(Con{head, xs}), size) : Bytes.room(_, bound); whole),
    (%Equal.sym(Nat, Bytes.count(p), Nat.add(Bytes.count(head), Bytes.count(Cat.concat(xs))), plen) : Bytes.room(_, bound); sum), wide, eq)

def prep(+a: Bytes.View, +xs: List<&2, Bytes.View>, +bound: Nat, +wide: N.le(bound, L.pow2(32n)),
    +whole: Bytes.room(Packet.total(Con{a, xs}), bound), ca: Bytes.Canonical(a), rest: Facts(xs), both: Facts(Con{a, xs})) ->
    {Bytes.wire(Cat.concat(Con{a, xs})) == B.append(Bytes.wire(a), Bytes.wire(Cat.concat(xs))) : B.Bytes}:
  Bytes.View{+n, +t} = a
  (len, (text, clean)) = rest
  +p : Bytes.View = Bytes.View{n, t}
  +sum : Bytes.room(Nat.add(Bytes.count(p), Bytes.count(Cat.concat(xs))), bound) = (
    %Equal.sym(Nat, Bytes.count(Cat.concat(xs)), Packet.total(xs), len) : Bytes.room(Nat.add(Bytes.count(p), _), bound)
    whole)
  direct(p, xs, bound, wide, sum, whole, text, both, Bytes.facts(p, Cat.concat(xs), bound, ca, clean, sum, wide))

def safe_cons(+n: U32, +t: Tree.Tree<U32>, +xs: List<&2, Bytes.View>, +ca: Bytes.Canonical(Bytes.View{n, t}),
    h: Safe(xs) & Safe(xs)) -> Safe(Con{Bytes.View{n, t}, xs}) & Safe(Con{Bytes.View{n, t}, xs}):
  (a, b) = h
  ((ca, a), (ca, b))

def safe_pair(+xs: List<&2, Bytes.View>, h: Safe(xs)) -> Safe(xs) & Safe(xs):
  match xs h:
    case Nil{} Unit{}: (Unit{}, Unit{})
    case Con{Bytes.View{+n, +t}, +tail} Tuple{clean, rest}: safe_cons(n, t, tail, clean, safe_pair(tail, rest))

def linked_pair(+a: Bytes.View, +xs: List<&2, Bytes.View>, +bound: Nat, +wide: N.le(bound, L.pow2(32n)),
    +room: Bytes.room(Packet.total(Con{a, xs}), bound), +ca: Bytes.Canonical(a), safe: Safe(xs) & Safe(xs)) ->
    {B.concat(Cat.wires(Con{a, xs})) == B.append(Bytes.wire(a), B.concat(Cat.wires(xs))) : B.Bytes}:
  Bytes.View{+n, +t} = a
  (left, right) = safe
  +p : Bytes.View = Bytes.View{n, t}
  +k = Nat.add(U32.to_nat(n), Packet.total(xs))
  +fit = Bytes.room_le(Packet.total(xs), k, bound, N.le_add_left(Packet.total(xs), U32.to_nat(n)), room)
  %Equal.sym(B.Bytes, B.concat(Cat.wires(Con{p, xs})), Bytes.wire(Cat.concat(Con{p, xs})), Cat.bridge(Con{p, xs})) :
    {_ == B.append(Bytes.wire(p), B.concat(Cat.wires(xs))) : B.Bytes}
  %Equal.sym(B.Bytes, B.concat(Cat.wires(xs)), Bytes.wire(Cat.concat(xs)), Cat.bridge(xs)) :
    {Bytes.wire(Cat.concat(Con{p, xs})) == B.append(Bytes.wire(p), _) : B.Bytes}
  prep(p, xs, bound, wide, room, ca, facts(xs, bound, wide, fit, left), facts(Con{p, xs}, bound, wide, room, (ca, right)))

def linked(+a: Bytes.View, +xs: List<&2, Bytes.View>, +bound: Nat, +wide: N.le(bound, L.pow2(32n)),
    room: Bytes.room(Packet.total(Con{a, xs}), bound), ca: Bytes.Canonical(a), valid: Safe(xs)) ->
    {B.concat(Cat.wires(Con{a, xs})) == B.append(Bytes.wire(a), B.concat(Cat.wires(xs))) : B.Bytes}:
  linked_pair(a, xs, bound, wide, room, ca, safe_pair(xs, valid))
