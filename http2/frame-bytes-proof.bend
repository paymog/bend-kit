import Base
import ./frame-header-proof.bend as Header
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/b64rt-proof.bend as Read
import ../bytes/hub-proof.bend as Hub
import ../bytes/canonical-model.bend as Model
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/search-proof.bend as Search
import ../bits/array-proof.bend as Bound
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def Canon(+len: U32, +t: Tree.Tree<U32>) -> Data:
  {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}

def canonical(b: Bytes.Bytes) -> Bool:
  Bytes.Bytes{len, buf} = b
  Local.canonical(Local.Bytes{len, buf})

def size(b: Bytes.Bytes) -> U32:
  Bytes.Bytes{len, _} = b
  len

def Bounded(+len: U32, +limit: Nat) -> Data:
  MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)

def shape(+len: U32, +t: Tree.Tree<U32>, c: Canon(len, t)) -> Bound.shape(Local.depth(Local.words(len)), Packed.as_bits(t)):
  +d = Local.depth(Local.words(len))
  Reverse.shape_of_canon(d, t, len, MBool.eq_true_of_and_right(U32.is_le(len, 4294967292), Local.canonical.go(d, Tree.reify(U32, t), len), c))

def text(+n: U32, +t: Tree.Tree<U32>) -> String:
  Bytes.to_string(Header.buf(n, t))

def visible(+n: U32, +t: Tree.Tree<U32>, +lim: Nat, c: Canon(n, t), +b: Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n))) ->
    {text(n, t) == Search.visible(n, t) : String}:
  Equal.trans(String, text(n, t), Packed.to_string(n, t), Search.visible(n, t), Hub.to_string.tree(n, t),
    Reverse.to_string_take(Local.depth(Local.words(n)), t, n, shape(n, t, c), Reverse.depth_of(n, lim, b, h), Reverse.cap_of(n, lim, b, h), Lemmas.u32_to_nat_lt(n)))

def length(+n: U32, +t: Tree.Tree<U32>, +lim: Nat, +c: Canon(n, t), +b: Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n))) ->
    {String.length(text(n, t)) == U32.to_nat(n) : Nat}:
  %Equal.sym(String, text(n, t), Search.visible(n, t), visible(n, t, lim, c, b, h)) : {String.length(_) == U32.to_nat(n) : Nat}
  Search.visible_len(n, t, shape(n, t, c), lim, b, h)

def octet(+n: U32, +t: Tree.Tree<U32>, +i: U32, +lim: Nat, +c: Canon(n, t), +b: Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), inside: MNat.lt(U32.to_nat(i), U32.to_nat(n))) ->
    {Packed.peek(t, i) == Model.byte_at(text(n, t), U32.to_nat(i)) : U32}:
  %Equal.sym(String, text(n, t), Search.visible(n, t), visible(n, t, lim, c, b, h)) : {Packed.peek(t, i) == Model.byte_at(_, U32.to_nat(i)) : U32}
  Search.index(n, t, i, shape(n, t, c), lim, b, h, inside)

def scan(k: Nat, +s: String, +j: Nat, +acc: U32) -> U32:
  match k:
    case 0n:
      acc
    case 1n+p:
      scan(p, s, 1n+j, U32.or(U32.shln(acc, 8n), Model.byte_at(s, j)))

def scan_tree(k: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +acc: U32, +lim: Nat,
    +c: Canon(n, t), +b: Bounded(n, lim), +h: MNat.le(lim, Lemmas.pow2(32n)), +room: MNat.le(Nat.add(k, U32.to_nat(i)), U32.to_nat(n))) ->
    {Read.ugo(k, t, i, True{}, acc, Packed.peek(t, i)) == scan(k, text(n, t), U32.to_nat(i), acc) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+ +p:
      +j = U32.to_nat(i)
      +end = U32.to_nat(n)
      +s = text(n, t)
      +next = U32.add(i, 1)
      +e0 : MNat.le(1n+j, end) = MNat.le_trans(1n+j, 1n+Nat.add(p, j), end, MNat.succ_le_succ(j, Nat.add(p, j), Packed.le_add_left(j, p)), room)
      +e1 = MNat.lt_of_le_of_lt(1n+j, end, Lemmas.pow2(32n), e0, Lemmas.u32_to_nat_lt(n))
      +step = Packed.add_one_nat(i, e1)
      +inside : MNat.lt(j, end) = MNat.lt_of_succ_le(j, end, e0)
      +next_room : MNat.le(Nat.add(p, U32.to_nat(next)), end) = (
        %Equal.sym(Nat, U32.to_nat(next), 1n+j, step) : MNat.le(Nat.add(p, _), end)
        %Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), MNat.add_succ(p, j)) : MNat.le(_, end)
        room)
      %step : {Read.ugo(p, t, next, True{}, U32.or(U32.shln(acc, 8n), Packed.peek(t, i)), Packed.peek(t, next)) == scan(p, s, _, U32.or(U32.shln(acc, 8n), Model.byte_at(s, j))) : U32}
      %octet(n, t, i, lim, c, b, h, inside) : {Read.ugo(p, t, next, True{}, U32.or(U32.shln(acc, 8n), Packed.peek(t, i)), Packed.peek(t, next)) == scan(p, s, U32.to_nat(next), U32.or(U32.shln(acc, 8n), _)) : U32}
      scan_tree(p, n, t, next, U32.or(U32.shln(acc, 8n), Packed.peek(t, i)), lim, c, b, h, next_room)

def scan_prefix(k: Nat, +s: String, +r: String, +j: Nat, +acc: U32, +room: MNat.le(Nat.add(k, j), String.length(s))) ->
    {scan(k, s ++ r, j, acc) == scan(k, s, j, acc) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+ +p:
      +end = String.length(s)
      +e0 : MNat.le(1n+j, end) = MNat.le_trans(1n+j, 1n+Nat.add(p, j), end, MNat.succ_le_succ(j, Nat.add(p, j), Packed.le_add_left(j, p)), room)
      +inside = MNat.lt_of_succ_le(j, end, e0)
      +rest : MNat.le(Nat.add(p, 1n+j), end) = (
        %Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), MNat.add_succ(p, j)) : MNat.le(_, end)
        room)
      %Equal.sym(U32, Model.byte_at(s ++ r, j), Model.byte_at(s, j), Model.byte_at_left(s, r, j, inside)) :
        {scan(p, s ++ r, 1n+j, U32.or(U32.shln(acc, 8n), _)) == scan(1n+p, s, j, acc) : U32}
      scan_prefix(p, s, r, 1n+j, U32.or(U32.shln(acc, 8n), Model.byte_at(s, j)), rest)
