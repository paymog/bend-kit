import Base
import ./header-proof.bend as H
import ./name-accepted-proof.bend as Accepted
import ./name-read-proof.bend as Name
import ./header-relocate-proof.bend as Rel
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def Stop(+f: Nat, +t: Tree.Tree<U32>, +p: U32) -> Type:
  match f:
    case 0n: Unit
    case 1n+k: {Packed.peek(t, p) == 0 : U32}

def suffix(f: Nat, +t: Tree.Tree<U32>, +p: U32, +n: U32, z: Stop(f, t, p)) ->
    {Name.scan(f, t, p, n) == (Tree.reify(U32, t), n) : Array<U32> & U32}:
  match f:
    case 0n:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), p), (Tree.reify(U32, t), Packed.peek(t, p)), Hub.peek(t, p)) :
        {Tar.cstr.go(0n, _, p, n, False{}) == (Tree.reify(U32, t), n) : Array<U32> & U32}
      {==}
    case 1n+ +k: Name.scan.nul(k, t, p, n, z)

def counted(+w: U32, +f: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +p: U32, +n: U32,
    width: {U32.to_nat(w) == Nat.add(H.span.len(xs), f) : Nat}, +end: {Packed.advance(H.span.len(xs), 0) == n : U32},
    ready: Name.NameBytes(xs, t, p), zero: {Name.scan(f, t, Packed.advance(H.span.len(xs), p), n) == (Tree.reify(U32, t), n) : Array<U32> & U32}) ->
    {Tar.cstr(Tree.reify(U32, t), p, w) == (Tree.reify(U32, t), n) : Array<U32> & U32}:
  Name.cstr.counted(w, f, xs, t, p, n, width, ready,
    (%Equal.sym(U32, Packed.advance(H.span.len(xs), 0), n, end) : {Name.scan(f, t, Packed.advance(H.span.len(xs), p), _) == (Tree.reify(U32, t), n) : Array<U32> & U32}; zero))

def main(+n: U32, +s: Tree.Tree<U32>, +a: Tree.Tree<U32>, +p: U32, +f: Nat,
    +width: {100n == Nat.add(U32.to_nat(n), f) : Nat}, +count: {Packed.advance(U32.to_nat(n), 0) == n : U32},
    nz: Accepted.Nonzero(U32.to_nat(n), s, 0), same: Rel.BytesAt(U32.to_nat(n), s, a, 0, p),
    zero_name: Stop(f, a, Packed.advance(U32.to_nat(n), p)), zero_prefix: {Packed.peek(a, U32.add(p, 345)) == 0 : U32}) ->
    Name.NameRead(n, p, a, Tar.header.name(Tree.reify(U32, a), p)):
  +xs = Accepted.observations(U32.to_nat(n), s, 0)
  +k = H.span.len(xs)
  +e = Accepted.observation_count(U32.to_nat(n), s, 0)
  Name.header.name(p, n, a, counted(100, f, xs, a, p, n,
    (%Equal.sym(Nat, k, U32.to_nat(n), e) : {100n == Nat.add(_, f) : Nat}; width),
    (%Equal.sym(Nat, k, U32.to_nat(n), e) : {Packed.advance(_, 0) == n : U32}; count),
    Accepted.named(U32.to_nat(n), s, a, 0, p, nz, same),
    (%Equal.sym(Nat, k, U32.to_nat(n), e) : {Name.scan(f, a, Packed.advance(_, p), n) == (Tree.reify(U32, a), n) : Array<U32> & U32};
      suffix(f, a, Packed.advance(U32.to_nat(n), p), n, zero_name))), zero_prefix)
