import Base
import ./tar.bend as Tar
import ./header-proof.bend as H
import ./header-roundtrip-proof.bend as R
import ./header-checked-read-proof.bend as Read
import ./header-emitted-proof.bend as Emitted
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N

def Words(f: Nat, +block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, +k: U32, +j: U32) -> Type:
  match f:
    case 0n: Unit
    case 1n+p: {Tree.read(U32, block, k) == Tree.read(U32, archive, j) : U32} & Words(p, block, archive, U32.add(k, 1), U32.add(j, 1))

def sum(f: Nat, +block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, +k: U32, +j: U32, +acc: U32, words: Words(f, block, archive, k, j)) ->
    {H.sum(f, block, k, acc) == H.sum(f, archive, j, acc) : U32}:
  match f:
    case 0n: {==}
    case 1n+p:
      (head, tail) = words
      +before = Tree.read(U32, block, k)
      +next = U32.add(acc, Tar.wsum(before))
      %head :
        {H.sum(p, block, U32.add(k, 1), next) == H.sum(p, archive, U32.add(j, 1), U32.add(acc, Tar.wsum(_))) : U32}
      sum(p, block, archive, U32.add(k, 1), U32.add(j, 1), next, tail)

def at(f: Nat, +block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, +k: U32, +j: U32, index: Nat, within: N.lt(index, f), over: Words(f, block, archive, k, j)) ->
    {Tree.read(U32, block, Packed.advance(index, k)) == Tree.read(U32, archive, Packed.advance(index, j)) : U32}:
  match f index:
    case 0n _:
      Empty.absurd({Tree.read(U32, block, Packed.advance(index, k)) == Tree.read(U32, archive, Packed.advance(index, j)) : U32}, N.lt_zero(index)(within))
    case 1n+p 0n:
      (head, rest) = over
      head
    case 1n+p 1n+i:
      (head, rest) = over
      at(p, block, archive, U32.add(k, 1), U32.add(j, 1), i, within, rest)

def BytesAt(f: Nat, +block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, +p: U32, +q: U32) -> Type:
  match f:
    case 0n: Unit
    case 1n+k: {Packed.peek(block, p) == Packed.peek(archive, q) : U32} & BytesAt(k, block, archive, U32.add(p, 1), U32.add(q, 1))

def oct_model(f: Nat, +block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, +p: U32, +q: U32, +s: H.Oct, bytes: BytesAt(f, block, archive, p, q)) ->
    {H.oct.read(f, block, p, s) == H.oct.read(f, archive, q, s) : H.Oct}:
  match f:
    case 0n: {==}
    case 1n+k:
      (head, tail) = bytes
      +v = Packed.peek(block, p)
      %head :
        {H.oct.read(k, block, U32.add(p, 1), H.oct.step(s, v)) == H.oct.read(k, archive, U32.add(q, 1), H.oct.step(s, _)) : H.Oct}
      oct_model(k, block, archive, U32.add(p, 1), U32.add(q, 1), H.oct.step(s, v), tail)

def oct_replace(+archive: Tree.Tree<U32>, r: Array<U32> & U32 & Bool) -> Array<U32> & U32 & Bool:
  (original, value, ok) = r
  (Tree.reify(U32, archive), value, ok)

def oct_tree(+block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, s: H.Oct, +v: U32, +ok: Bool,
    eq: {H.oct.last(block, s) == (Tree.reify(U32, block), v, ok) : Array<U32> & U32 & Bool}) ->
    {H.oct.last(archive, s) == (Tree.reify(U32, archive), v, ok) : Array<U32> & U32 & Bool}:
  match s:
    case H.Oct{phase, +a, +good}:
      Equal.cong(Array<U32> & U32 & Bool, Array<U32> & U32 & Bool,
        r => oct_replace(archive, r), (Tree.reify(U32, block), a, good), (Tree.reify(U32, block), v, ok), eq)

def oct_value(+block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, +v: U32, +ok: Bool, +a: H.Oct, +b: H.Oct,
    ea: {H.oct.last(block, a) == (Tree.reify(U32, block), v, ok) : Array<U32> & U32 & Bool}, e: {a == b : H.Oct}) ->
    {H.oct.last(archive, b) == (Tree.reify(U32, archive), v, ok) : Array<U32> & U32 & Bool}:
  %e : {H.oct.last(archive, _) == (Tree.reify(U32, archive), v, ok) : Array<U32> & U32 & Bool}
  oct_tree(block, archive, a, v, ok, ea)

def oct_replay(+f: Nat, +block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, +p: U32, +q: U32, +s: H.Oct, +v: U32, +ok: Bool,
    bytes: BytesAt(f, block, archive, p, q), result: {H.oct.actual(f, block, p, s) == (Tree.reify(U32, block), v, ok) : Array<U32> & U32 & Bool}) ->
    {H.oct.actual(f, archive, q, s) == (Tree.reify(U32, archive), v, ok) : Array<U32> & U32 & Bool}:
  +a = H.oct.read(f, block, p, s)
  +b = H.oct.read(f, archive, q, s)
  %Equal.sym(Array<U32> & U32 & Bool, H.oct.actual(f, archive, q, s), H.oct.last(archive, b), H.oct.bridge(f, archive, q, s)) :
    {_ == (Tree.reify(U32, archive), v, ok) : Array<U32> & U32 & Bool}
  oct_value(block, archive, v, ok, a, b,
    Equal.trans(Array<U32> & U32 & Bool, H.oct.last(block, a), H.oct.actual(f, block, p, s), (Tree.reify(U32, block), v, ok),
      Equal.sym(Array<U32> & U32 & Bool, H.oct.actual(f, block, p, s), H.oct.last(block, a), H.oct.bridge(f, block, p, s)), result),
    oct_model(f, block, archive, p, q, s, bytes))

def revised(+block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, +p: U32, +s: U32, +ck: U32,
    first: {Tree.read(U32, block, 37) == Tree.read(U32, archive, U32.add(U32.shrn(p, 2n), 37)) : U32},
    second: {Tree.read(U32, block, 38) == Tree.read(U32, archive, U32.add(U32.shrn(p, 2n), 38)) : U32},
    check: {U32.is_eq(ck, R.Revised(s, block, 0)) == True{} : Bool}) ->
    {U32.is_eq(ck, R.Revised(s, archive, p)) == True{} : Bool}:
  +k = U32.shrn(p, 2n)
  +a = Tree.read(U32, block, 37)
  %first : {U32.is_eq(ck, U32.add(U32.sub(U32.sub(s, Tar.wsum(_)), Tar.wsum(Tree.read(U32, archive, U32.add(k, 38)))), 256)) == True{} : Bool}
  %second : {U32.is_eq(ck, U32.add(U32.sub(U32.sub(s, Tar.wsum(a)), Tar.wsum(_)), 256)) == True{} : Bool}
  check

def native_sum(+f: Nat, +block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, +k: U32, fuel: {f == 128n : Nat},
    words: Words(f, block, archive, 0, k)) ->
    {Tar.bsum(Tree.reify(U32, archive), k) == (Tree.reify(U32, archive), H.sum(f, block, 0, 0)) : Array<U32> & U32}:
  %Equal.sym(U32, H.sum(f, block, 0, 0), H.sum(f, archive, k, 0), sum(f, block, archive, 0, k, 0, words)) :
    {Tar.bsum(Tree.reify(U32, archive), k) == (Tree.reify(U32, archive), _) : Array<U32> & U32}
  %Equal.sym(Nat, f, 128n, fuel) : {Tar.bsum(Tree.reify(U32, archive), k) == (Tree.reify(U32, archive), H.sum(_, archive, k, 0)) : Array<U32> & U32}
  H.sum.go(128n, archive, k, 0)

def read(+f: Nat, +n: U32, +b: Tree.Tree<U32>, +a: Tree.Tree<U32>, +p: U32, +ck: U32, +sz: U32, +kind: U32,
    fuel: {f == 128n : Nat}, words: Words(f, b, a, 0, U32.shrn(p, 2n)),
    w37: {Tree.read(U32, b, 37) == Tree.read(U32, a, U32.add(U32.shrn(p, 2n), 37)) : U32},
    w38: {Tree.read(U32, b, 38) == Tree.read(U32, a, U32.add(U32.shrn(p, 2n), 38)) : U32},
    ck_at: BytesAt(8n, b, a, 148, U32.add(p, 148)), sz_at: BytesAt(12n, b, a, 124, U32.add(p, 124)),
    ty_at: {Packed.peek(b, 156) == Packed.peek(a, U32.add(p, 156)) : U32},
    local: Emitted.Evidence(f, b, ck, sz, kind)) ->
    R.HeaderRead(n, a, H.sum(f, b, 0, 0), sz, kind, Tar.hdr.read(Bytes.Bytes{n, Tree.reify(U32, a)}, p)):
  (checksum, nonzero, ck_local, sz_local, ty_local) = local
  +s = H.sum(f, b, 0, 0)
  +oct = {H.Oct{0, 0, True{}} : H.Oct}
  Read.read(n, a, p, ck, s, sz, kind, revised(b, a, p, s, ck, w37, w38, checksum), nonzero,
    native_sum(f, b, a, U32.shrn(p, 2n), fuel, words),
    oct_replay(8n, b, a, 148, U32.add(p, 148), oct, ck, True{}, ck_at, ck_local),
    oct_replay(12n, b, a, 124, U32.add(p, 124), oct, sz, True{}, sz_at, sz_local),
    Equal.trans(U32, Packed.peek(a, U32.add(p, 156)), Packed.peek(b, 156), kind,
      Equal.sym(U32, Packed.peek(b, 156), Packed.peek(a, U32.add(p, 156)), ty_at), ty_local))
