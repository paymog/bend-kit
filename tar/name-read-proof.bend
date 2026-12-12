import Base
import ./tar.bend as Tar
import ./header-proof.bend as H
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def NameBytes(xs: List<&2, U32>, +t: Tree.Tree<U32>, +p: U32) -> Type:
  match xs:
    case Nil{}:
      Unit
    case b <> tail:
      {Packed.peek(t, p) == b : U32} & {U32.is_eq(b, 0) == False{} : Bool} & NameBytes(tail, t, U32.add(p, 1))

def scan(+f: Nat, +t: Tree.Tree<U32>, +p: U32, +acc: U32) -> Array<U32> & U32:
  Tar.cstr.go(f, Bytes.peek(Tree.reify(U32, t), p), p, acc, False{})

def scan.head(+t: Tree.Tree<U32>, +p: U32, +b: U32, at: {Packed.peek(t, p) == b : U32}) ->
  {Bytes.peek(Tree.reify(U32, t), p) == (Tree.reify(U32, t), b) : Array<U32> & U32}:
  +c = Packed.peek(t, p)
  Equal.trans(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), p), (Tree.reify(U32, t), c), (Tree.reify(U32, t), b), Hub.peek(t, p),
    Equal.cong(U32, Array<U32> & U32, x => (Tree.reify(U32, t), x), c, b, at))

def scan.step(+f: Nat, +t: Tree.Tree<U32>, +p: U32, +acc: U32, +b: U32,
  at: {Packed.peek(t, p) == b : U32}, nz: {U32.is_eq(b, 0) == False{} : Bool}) ->
  {scan(1n+f, t, p, acc) == scan(f, t, U32.add(p, 1), U32.add(acc, 1)) : Array<U32> & U32}:
  +q = U32.add(p, 1)
  +c = U32.add(acc, 1)
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), p), (Tree.reify(U32, t), b), scan.head(t, p, b, at)) :
    {Tar.cstr.go(1n+f, _, p, acc, False{}) == scan(f, t, q, c) : Array<U32> & U32}
  %Equal.sym(Bool, U32.is_eq(b, 0), False{}, nz) :
    {Tar.cstr.go(f, Bytes.peek(Tree.reify(U32, t), q), q, Bool.pick(U32, _, acc, c), _) == scan(f, t, q, c) : Array<U32> & U32}
  {==}

def scan.prefix(+xs: List<&2, U32>, +f: Nat, +t: Tree.Tree<U32>, +p: U32, +acc: U32, bytes: NameBytes(xs, t, p)) ->
  {scan(Nat.add(H.span.len(xs), f), t, p, acc) == scan(f, t, Packed.advance(H.span.len(xs), p), Packed.advance(H.span.len(xs), acc)) : Array<U32> & U32}:
  match xs bytes:
    case Nil{} _:
      {==}
    case +b <> +tail Tuple{at, Tuple{nz, rest}}:
      +n = H.span.len(tail)
      +q = U32.add(p, 1)
      +c = U32.add(acc, 1)
      Equal.trans(Array<U32> & U32, scan(1n+Nat.add(n, f), t, p, acc), scan(Nat.add(n, f), t, q, c),
        scan(f, t, Packed.advance(n, q), Packed.advance(n, c)), scan.step(Nat.add(n, f), t, p, acc, b, at, nz), scan.prefix(tail, f, t, q, c, rest))

def name.count(a: Array<U32> & U32, +n: U32) -> Array<U32> & U32:
  (t, v) = a
  (t, n)

def scan.done(f: Nat, a: Array<U32> & U32, +p: U32, +acc: U32) ->
  {Tar.cstr.go(f, a, p, acc, True{}) == name.count(a, acc) : Array<U32> & U32}:
  match f a:
    case 0n Tuple{t, v}:
      {==}
    case 1n+n Tuple{t, v}:
      {==}

def scan.nul(+f: Nat, +t: Tree.Tree<U32>, +p: U32, +acc: U32, zero: {Packed.peek(t, p) == 0 : U32}) ->
  {scan(1n+f, t, p, acc) == (Tree.reify(U32, t), acc) : Array<U32> & U32}:
  +q = U32.add(p, 1)
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), p), (Tree.reify(U32, t), 0), scan.head(t, p, 0, zero)) :
    {Tar.cstr.go(1n+f, _, p, acc, False{}) == (Tree.reify(U32, t), acc) : Array<U32> & U32}
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), q), (Tree.reify(U32, t), Packed.peek(t, q)), Hub.peek(t, q)) :
    {Tar.cstr.go(f, _, q, acc, True{}) == (Tree.reify(U32, t), acc) : Array<U32> & U32}
  scan.done(f, (Tree.reify(U32, t), Packed.peek(t, q)), q, acc)

def cstr.counted(+w: U32, +f: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +p: U32, +n: U32,
  width: {U32.to_nat(w) == Nat.add(H.span.len(xs), f) : Nat}, bytes: NameBytes(xs, t, p),
  end: {scan(f, t, Packed.advance(H.span.len(xs), p), Packed.advance(H.span.len(xs), 0)) == (Tree.reify(U32, t), n) : Array<U32> & U32}) ->
  {Tar.cstr(Tree.reify(U32, t), p, w) == (Tree.reify(U32, t), n) : Array<U32> & U32}:
  +l = H.span.len(xs)
  %Equal.sym(Nat, U32.to_nat(w), Nat.add(l, f), width) : {scan(_, t, p, 0) == (Tree.reify(U32, t), n) : Array<U32> & U32}
  Equal.trans(Array<U32> & U32, scan(Nat.add(l, f), t, p, 0), scan(f, t, Packed.advance(l, p), Packed.advance(l, 0)),
    (Tree.reify(U32, t), n), scan.prefix(xs, f, t, p, 0, bytes), end)

def copy.zero.pick(aligned: Bool, +t: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +p: U32) ->
  {Packed.copy.pick(aligned, 0, t, dst, p, 0) == dst : Tree.Tree<U32>}:
  match aligned:
    case True{}:
      {==}
    case False{}:
      {==}

def pre.zero(+i: U32, +n: U32, +t: Tree.Tree<U32>) ->
  {Tar.name.pre(i, n, (Tree.reify(U32, t), 0)) ==
    (Tree.reify(U32, t), Bytes.Bytes{U32.add(0, n), Tree.reify(U32, Packed.copy(n, t, Packed.alloc(U32.add(0, n)), i, 0))}) : Array<U32> & Bytes.Bytes}:
  +n1 = U32.add(0, n)
  +j = U32.add(i, 345)
  +dst = Packed.alloc(n1)
  +out = Packed.copy(n, t, dst, i, 0)
  %Hub.alloc.model(n1) :
    {Tar.name.join(i, n, 0, Bytes.copy(0, Tree.reify(U32, t), _, j, 0)) ==
      (Tree.reify(U32, t), Bytes.Bytes{n1, Tree.reify(U32, out)}) : Array<U32> & Bytes.Bytes}
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(0, Tree.reify(U32, t), Tree.reify(U32, dst), j, 0),
    (Tree.reify(U32, t), Tree.reify(U32, Packed.copy(0, t, dst, j, 0))), Hub.copy_bridge(0, t, dst, j, 0)) :
    {Tar.name.join(i, n, 0, _) == (Tree.reify(U32, t), Bytes.Bytes{n1, Tree.reify(U32, out)}) : Array<U32> & Bytes.Bytes}
  %Equal.sym(Tree.Tree<U32>, Packed.copy(0, t, dst, j, 0), dst, copy.zero.pick(U32.is_eq(U32.and(j, 3), 0), t, dst, j)) :
    {Tar.name.join(i, n, 0, (Tree.reify(U32, t), Tree.reify(U32, _))) ==
      (Tree.reify(U32, t), Bytes.Bytes{n1, Tree.reify(U32, out)}) : Array<U32> & Bytes.Bytes}
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(n, Tree.reify(U32, t), Tree.reify(U32, dst), i, 0),
    (Tree.reify(U32, t), Tree.reify(U32, out)), Hub.copy_bridge(n, t, dst, i, 0)) :
    {Tar.name.fin(n1, _) == (Tree.reify(U32, t), Bytes.Bytes{n1, Tree.reify(U32, out)}) : Array<U32> & Bytes.Bytes}
  {==}

def NameRead(+n: U32, +i: U32, +t: Tree.Tree<U32>, -r: Array<U32> & Bytes.Bytes) -> Type:
  {r == (Tree.reify(U32, t), Bytes.Bytes{n, Tree.reify(U32, Packed.copy(n, t, Packed.alloc(n), i, 0))}) : Array<U32> & Bytes.Bytes}

def add.zero.bound(+n: Nat, +cap: Nat, h: MNat.lt(n, cap)) -> MNat.lt(Nat.add(U32.to_nat(0), n), cap):
  h

def add.zero(+n: U32) -> {U32.add(0, n) == n : U32}:
  Lemmas.u32_to_nat_inj(U32.add(0, n), n, Lemmas.u32_add_nat(0, n, add.zero.bound(U32.to_nat(n), Lemmas.pow2(32n), Lemmas.u32_to_nat_lt(n))))

def pre.no.prefix(+i: U32, +n: U32, +t: Tree.Tree<U32>) ->
  NameRead(n, i, t, Tar.name.pre(i, n, (Tree.reify(U32, t), 0))):
  +p = U32.add(0, n)
  +dst = Packed.copy(n, t, Packed.alloc(p), i, 0)
  Equal.trans(Array<U32> & Bytes.Bytes, Tar.name.pre(i, n, (Tree.reify(U32, t), 0)),
    (Tree.reify(U32, t), Bytes.Bytes{p, Tree.reify(U32, dst)}),
    (Tree.reify(U32, t), Bytes.Bytes{n, Tree.reify(U32, Packed.copy(n, t, Packed.alloc(n), i, 0))}),
    pre.zero(i, n, t), Equal.cong(U32, Array<U32> & Bytes.Bytes,
      x => (Tree.reify(U32, t), Bytes.Bytes{x, Tree.reify(U32, Packed.copy(n, t, Packed.alloc(x), i, 0))}), p, n, add.zero(n)))

def cstr.nul(+f: Nat, +w: U32, +t: Tree.Tree<U32>, +p: U32,
  width: {U32.to_nat(w) == 1n+f : Nat}, zero: {Packed.peek(t, p) == 0 : U32}) ->
  {Tar.cstr(Tree.reify(U32, t), p, w) == (Tree.reify(U32, t), 0) : Array<U32> & U32}:
  %Equal.sym(Nat, U32.to_nat(w), 1n+f, width) : {scan(_, t, p, 0) == (Tree.reify(U32, t), 0) : Array<U32> & U32}
  scan.nul(f, t, p, 0, zero)

def magic.no.prefix(magic: Bool, +i: U32, +n: U32, +t: Tree.Tree<U32>, zero: {Packed.peek(t, U32.add(i, 345)) == 0 : U32}) ->
  NameRead(n, i, t, Tar.name.magic(i, n, (Tree.reify(U32, t), magic))):
  match magic:
    case False{}:
      pre.no.prefix(i, n, t)
    case True{}:
      +j = U32.add(i, 345)
      %Equal.sym(Array<U32> & U32, Tar.cstr(Tree.reify(U32, t), j, 155), (Tree.reify(U32, t), 0), cstr.nul(154n, 155, t, j, {==}, zero)) :
        NameRead(n, i, t, Tar.name.pre(i, n, _))
      pre.no.prefix(i, n, t)

def header.name(+i: U32, +n: U32, +t: Tree.Tree<U32>,
  size: {Tar.cstr(Tree.reify(U32, t), i, 100) == (Tree.reify(U32, t), n) : Array<U32> & U32},
  zero: {Packed.peek(t, U32.add(i, 345)) == 0 : U32}) ->
  NameRead(n, i, t, Tar.header.name(Tree.reify(U32, t), i)):
  +j = U32.add(i, 257)
  +needle : String = "ustar\u{0}"
  +magic = Hub.find_match(needle, t, j)
  %Equal.sym(Array<U32> & U32, Tar.cstr(Tree.reify(U32, t), i, 100), (Tree.reify(U32, t), n), size) :
    NameRead(n, i, t, Tar.name.len(i, _))
  %Equal.sym(Array<U32> & Bool, Bytes.at(Tree.reify(U32, t), needle, j), (Tree.reify(U32, t), magic), Hub.find_match_bridge(needle, t, j)) :
    NameRead(n, i, t, Tar.name.magic(i, n, _))
  magic.no.prefix(magic, i, n, t, zero)
