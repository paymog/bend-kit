import Base
import ./pure.bend as WS
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/u32.bend as MU32

# A bounded run of reads keeps the original array, including the final lookahead.
def range(n: Nat, +t: Tree.Tree<U32>, +i: U32) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Packed.peek(t, i), range(p, t, U32.add(i, 1))}

def get.when(c: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32) ->
    {Bytes.get.if(c, len, Tree.reify(U32, t), i) ==
     (Bytes.Bytes{len, Tree.reify(U32, t)}, Bool.pick(Maybe<&2, U32>, c, Some{Packed.peek(t, i)}, None{})) : Bytes.Bytes & Maybe<&2, U32>}:
  match c:
    case True{}:
      Equal.cong(Array<U32> & U32, Bytes.Bytes & Maybe<&2, U32>, r => Bytes.get.some(len, r), Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), Hub.peek(t, i))
    case False{}:
      {==}

def is_inside(+i: U32, +len: U32, inside: MNat.lt(U32.to_nat(i), U32.to_nat(len))) -> {U32.is_lt(i, len) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(i, len), Nat.cmp(U32.to_nat(i), U32.to_nat(len)), MU32.u32_cmp_to_nat(i, len)) : {Cmp.is_lt(_) == True{} : Bool}
  inside

def get.inside(+len: U32, +t: Tree.Tree<U32>, +i: U32, inside: MNat.lt(U32.to_nat(i), U32.to_nat(len))) ->
    {Bytes.get(Bytes.Bytes{len, Tree.reify(U32, t)}, i) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{Packed.peek(t, i)}) : Bytes.Bytes & Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_lt(i, len), True{}, is_inside(i, len, inside)) : {Bytes.get.if(_, len, Tree.reify(U32, t), i) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{Packed.peek(t, i)}) : Bytes.Bytes & Maybe<&2, U32>}
  get.when(True{}, len, t, i)

def read.zero(c: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32) ->
    {WS.bytes.prefix.go(0n, Bytes.get.if(c, len, Tree.reify(U32, t), i), i) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Nil{}) : Bytes.Bytes & List<&2, U32>}:
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get.if(c, len, Tree.reify(U32, t), i), (Bytes.Bytes{len, Tree.reify(U32, t)}, Bool.pick(Maybe<&2, U32>, c, Some{Packed.peek(t, i)}, None{})), get.when(c, len, t, i)) : {WS.bytes.prefix.go(0n, _, i) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Nil{}) : Bytes.Bytes & List<&2, U32>}
  {==}

def step.room(+p: Nat, +len: U32, +i: U32, room: MNat.le(Nat.add(1n+p, U32.to_nat(i)), U32.to_nat(len))) ->
    MNat.le(1n+U32.to_nat(i), U32.to_nat(len)):
  +j = U32.to_nat(i)
  MNat.le_trans(1n+j, 1n+Nat.add(p, j), U32.to_nat(len), MNat.succ_le_succ(j, Nat.add(p, j), Packed.le_add_left(j, p)), room)

def step.index(+len: U32, +i: U32, room: MNat.le(1n+U32.to_nat(i), U32.to_nat(len))) ->
    {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  Packed.add_one_nat(i, MNat.lt_of_le_of_lt(1n+U32.to_nat(i), U32.to_nat(len), Lemmas.pow2(32n), room, Lemmas.u32_to_nat_lt(len)))

def next.room(+p: Nat, +len: U32, +i: U32, room: MNat.le(Nat.add(1n+p, U32.to_nat(i)), U32.to_nat(len)), step: {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}) ->
    MNat.le(Nat.add(p, U32.to_nat(U32.add(i, 1))), U32.to_nat(len)):
  +j = U32.to_nat(i)
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+j, step) : MNat.le(Nat.add(p, _), U32.to_nat(len))
  %Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), MNat.add_succ(p, j)) : MNat.le(_, U32.to_nat(len))
  room

def read(n: Nat, +len: U32, +t: Tree.Tree<U32>, +i: U32,
    +room: MNat.le(Nat.add(n, U32.to_nat(i)), U32.to_nat(len))) ->
    {WS.bytes.prefix.go(n, Bytes.get(Bytes.Bytes{len, Tree.reify(U32, t)}, i), i) == (Bytes.Bytes{len, Tree.reify(U32, t)}, range(n, t, i)) : Bytes.Bytes & List<&2, U32>}:
  match n:
    case 0n:
      read.zero(U32.is_lt(i, len), len, t, i)
    case 1n+ +p:
      +j = U32.to_nat(i)
      +end = U32.to_nat(len)
      +next = U32.add(i, 1)
      +e0 = step.room(p, len, i, room)
      -b = Tree.reify(U32, t)
      +inside = MNat.lt_of_succ_le(j, end, e0)
      +next_room = next.room(p, len, i, room, step.index(len, i, e0))
      %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get(Bytes.Bytes{len, b}, i), (Bytes.Bytes{len, b}, Some{Packed.peek(t, i)}), get.inside(len, t, i, inside)) : {WS.bytes.prefix.go(1n+p, _, i) == (Bytes.Bytes{len, b}, range(1n+p, t, i)) : Bytes.Bytes & List<&2, U32>}
      %Equal.sym(Bytes.Bytes & List<&2, U32>, WS.bytes.prefix.go(p, Bytes.get(Bytes.Bytes{len, b}, next), next), (Bytes.Bytes{len, b}, range(p, t, next)), read(p, len, t, next, next_room)) : {WS.bytes.prefix.con(Packed.peek(t, i), _) == (Bytes.Bytes{len, b}, range(1n+p, t, i)) : Bytes.Bytes & List<&2, U32>}
      {==}
