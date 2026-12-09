import Base
import ./hpack.bend as Hp
import ./hpack-wire-size.bend as Size
import ./hpack-dynamic-index.bend as Index
import ./hpack-table-length.bend as Length
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as MNat

def add(+a: Nat, +b: Nat, +cap: Nat, +fit: MNat.lt(Nat.add(Nat.add(a, b), 3n), cap)) ->
    MNat.lt(Nat.add(a, 3n), cap) & MNat.lt(Nat.add(b, 3n), cap):
  +ab = Nat.add(a, b)
  (Size.room(a, ab, cap, MNat.le_add_right(a, b), fit), Size.room(b, ab, cap, MNat.le_add_left(b, a), fit))

def raw.name(+a: Nat, +b: Nat, +cap: Nat, +fit: MNat.lt(Nat.add(6n+Nat.add(a, b), 3n), cap)) ->
    MNat.lt(9n, cap) & (MNat.lt(Nat.add(a, 3n), cap) & MNat.lt(Nat.add(b, 3n), cap)):
  +sum = Nat.add(a, b)
  +whole : Nat = 6n+sum
  (Size.room(6n, whole, cap, MNat.le_add_right(6n, sum), fit),
    add(a, b, cap, Size.room(sum, whole, cap, MNat.le_add_left(sum, 6n), fit)))

def join(+a: String, +b: String, +m: Nat, +n: Nat,
    x: MNat.le(String.length(a), m), y: MNat.le(String.length(b), n)) -> MNat.le(String.length(a ++ b), Nat.add(m, n)):
  %Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), Packed.length_append(a, b)) : MNat.le(_, Nat.add(m, n))
  MNat.add_le_add(String.length(a), String.length(b), m, n, x, y)

def length(+a: String, +b: String, +m: Nat, +n: Nat,
    x: MNat.le(m, String.length(a)), y: MNat.le(n, String.length(b))) -> MNat.le(Nat.add(m, n), String.length(a ++ b)):
  %Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), Packed.length_append(a, b)) : MNat.le(Nat.add(m, n), _)
  MNat.add_le_add(m, n, String.length(a), String.length(b), x, y)

def TableFits(+n: Nat, +st: Hp.State, +limit: Nat) -> Data:
  MNat.lt(Nat.add(62n+Length.count(Index.entries(st)), n), limit)

def table.now(+n: Nat, +st: Hp.State, +limit: Nat, fit: TableFits(n, st, limit)) ->
    MNat.lt(62n+Length.count(Index.entries(st)), limit):
  +k : Nat = 62n+Length.count(Index.entries(st))
  MNat.lt_of_le_of_lt(k, Nat.add(k, n), limit, MNat.le_add_right(k, n), fit)

def table.next(+n: Nat, +st: Hp.State, +next: Hp.State, +limit: Nat,
    grows: MNat.le(Length.count(Index.entries(next)), 1n+Length.count(Index.entries(st))), fit: TableFits(1n+n, st, limit)) -> TableFits(n, next, limit):
  +a = Length.count(Index.entries(next))
  +b = Length.count(Index.entries(st))
  +small : MNat.le(Nat.add(62n+a, n), Nat.add(63n+b, n)) = MNat.add_le_add_right(62n+a, 63n+b, n, MNat.add_le_add_left(a, 1n+b, 62n, grows))
  +room : MNat.lt(Nat.add(63n+b, n), limit) = (%MNat.add_succ(62n+b, n) : MNat.lt(_, limit); fit)
  MNat.lt_of_le_of_lt(Nat.add(62n+a, n), Nat.add(63n+b, n), limit, small, room)
