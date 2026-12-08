import Base
import ./cbor.bend as Cbor
import ./model.bend as Model
import ./writer-proof.bend as Writer
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def len(xs: List<&2, U32>) -> Nat:
  List.length(&2, U32, xs)

# The bytes of t from i are xs.
def At(xs: List<&2, U32>, +t: Tree.Tree<U32>, +i: U32) -> Data:
  match xs:
    case Nil{}:
      Unit
    case +c <> tail:
      Sigma<&2, &2, {Packed.peek(t, i) == c : U32}, h => At(tail, t, U32.add(i, 1))>

# The input of length n reads xs from i to its end.
def Cur(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32) -> Data:
  Sigma<&2, &2, At(xs, t, i), h => {Nat.add(len(xs), U32.to_nat(i)) == U32.to_nat(n) : Nat}>

def at.reads(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +i: U32, r: Packed.Reads(Model.byte.text(xs), t, i)) -> At(xs, t, i):
  match xs:
    case Nil{}:
      Unit{}
    case +c <> +rest:
      match r:
        case Tuple{e, more}:
          (e, at.reads(rest, t, U32.add(i, 1), more))

def first(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}:
      256
    case c <> t:
      c

def nat.lt.self(x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      nat.lt.self(p)

def lt.of.end(+i: U32, +n: U32, +k: Nat, e: {Nat.add(1n+k, U32.to_nat(i)) == U32.to_nat(n) : Nat}) -> MNat.lt(U32.to_nat(i), U32.to_nat(n)):
  +x = U32.to_nat(i)
  +le : MNat.le(1n+x, U32.to_nat(n)) = (%e : MNat.le(1n+x, _); MNat.succ_le_succ(x, Nat.add(k, x), Packed.le_add_left(x, k)))
  MNat.lt_of_lt_of_le(x, 1n+x, U32.to_nat(n), MNat.lt_succ_self(x), le)

def lt.nat(+i: U32, +n: U32) -> {Nat.is_lt(U32.to_nat(i), U32.to_nat(n)) == U32.is_lt(i, n) : Bool}:
  Equal.sym(Bool, U32.is_lt(i, n), Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), Lemmas.u32_is_lt_nat(i, n))

def in.range(+i: U32, +n: U32, +k: Nat, e: {Nat.add(1n+k, U32.to_nat(i)) == U32.to_nat(n) : Nat}) -> {True{} == U32.is_lt(i, n) : Bool}:
  %lt.nat(i, n) : {True{} == _ : Bool}
  Equal.sym(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), True{}, lt.of.end(i, n, k, e))

def at.end(+i: U32, +n: U32, e: {Nat.add(0n, U32.to_nat(i)) == U32.to_nat(n) : Nat}) -> {U32.is_lt(i, n) == False{} : Bool}:
  +same : {i == n : U32} = Lemmas.u32_to_nat_inj(i, n, e)
  %same : {U32.is_lt(i, _) == False{} : Bool}
  %lt.nat(i, i) : {_ == False{} : Bool}
  nat.lt.self(U32.to_nat(i))

def pos.eq(+i: U32, +j: U32, +k: Nat, +n: U32, ei: {Nat.add(k, U32.to_nat(i)) == U32.to_nat(n) : Nat}, ej: {Nat.add(k, U32.to_nat(j)) == U32.to_nat(n) : Nat}) -> {i == j : U32}:
  Lemmas.u32_to_nat_inj(i, j, MNat.add_left_cancel(k, U32.to_nat(i), U32.to_nat(j), Equal.trans(Nat, Nat.add(k, U32.to_nat(i)), U32.to_nat(n), Nat.add(k, U32.to_nat(j)), ei, Equal.sym(Nat, Nat.add(k, U32.to_nat(j)), U32.to_nat(n), ej))))

def pk.at(+t: Tree.Tree<U32>, +len: U32, +j: U32, +c: U32, ok: {True{} == U32.is_lt(j, len) : Bool}, same: {Packed.peek(t, j) == c : U32}) -> {(Tree.reify(U32, t), c) == Cbor.pk(Tree.reify(U32, t), len, j) : Array<U32> & U32}:
  %ok : {(Tree.reify(U32, t), c) == Cbor.pk.if(_, Tree.reify(U32, t), j) : Array<U32> & U32}
  %same : {(Tree.reify(U32, t), _) == Cbor.pk.if(True{}, Tree.reify(U32, t), j) : Array<U32> & U32}
  Writer.peek.pair(t, j)

def pk.cur(+c: U32, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Cur(c <> xs, t, n, i)) -> {(Tree.reify(U32, t), c) == Cbor.pk(Tree.reify(U32, t), n, i) : Array<U32> & U32}:
  match cur:
    case Tuple{Tuple{head, more}, e}:
      pk.at(t, n, i, c, in.range(i, n, len(xs), e), head)

def pk.end(+t: Tree.Tree<U32>, +n: U32, +i: U32, e: {Nat.add(0n, U32.to_nat(i)) == U32.to_nat(n) : Nat}) -> {(Tree.reify(U32, t), 256) == Cbor.pk(Tree.reify(U32, t), n, i) : Array<U32> & U32}:
  %Equal.sym(Bool, U32.is_lt(i, n), False{}, at.end(i, n, e)) : {(Tree.reify(U32, t), 256) == Cbor.pk.if(_, Tree.reify(U32, t), i) : Array<U32> & U32}
  {==}

# The byte at i, or 256 at the end.
def pk.first(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Cur(xs, t, n, i)) -> {(Tree.reify(U32, t), first(xs)) == Cbor.pk(Tree.reify(U32, t), n, i) : Array<U32> & U32}:
  match xs:
    case Nil{}:
      match cur:
        case Tuple{u, e}:
          pk.end(t, n, i, e)
    case +c <> +tail:
      pk.cur(c, tail, t, n, i, cur)

def next.fits(+i: U32, +n: U32, +k: Nat, e: {Nat.add(1n+k, U32.to_nat(i)) == U32.to_nat(n) : Nat}) -> MNat.lt(1n+U32.to_nat(i), Lemmas.pow2(32n)):
  MNat.lt_of_le_of_lt(1n+U32.to_nat(i), U32.to_nat(n), Lemmas.pow2(32n), MNat.succ_le_of_lt(U32.to_nat(i), U32.to_nat(n), lt.of.end(i, n, k, e)), Lemmas.u32_to_nat_lt(n))

def cur.next(+c: U32, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Cur(c <> xs, t, n, i)) -> Cur(xs, t, n, U32.add(i, 1)):
  match cur:
    case Tuple{Tuple{head, more}, +e}:
      +k = len(xs)
      +step : {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat} = Packed.add_one_nat(i, next.fits(i, n, k, e))
      (more, (%Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+U32.to_nat(i), step) : {Nat.add(k, _) == U32.to_nat(n) : Nat}
              %Equal.sym(Nat, Nat.add(k, 1n+U32.to_nat(i)), 1n+Nat.add(k, U32.to_nat(i)), MNat.add_succ(k, U32.to_nat(i))) : {_ == U32.to_nat(n) : Nat}
              e))

def next.nat(+c: U32, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Cur(c <> xs, t, n, i)) -> {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  match cur:
    case Tuple{a, +e}:
      Packed.add_one_nat(i, next.fits(i, n, len(xs), e))

def cur.at(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +j: U32, e: {i == j : U32}, +cur: Cur(xs, t, n, i)) -> Cur(xs, t, n, j):
  %e : Cur(xs, t, n, _)
  cur

def cur.len(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Cur(xs, t, n, i)) -> {Nat.add(len(xs), U32.to_nat(i)) == U32.to_nat(n) : Nat}:
  match cur:
    case Tuple{a, e}:
      e

def peek.any(+t: Tree.Tree<U32>, +i: U32) -> {Bytes.peek(Tree.reify(U32, t), i) == (Tree.reify(U32, t), Packed.peek(t, i)) : Array<U32> & U32}:
  Equal.sym(Array<U32> & U32, (Tree.reify(U32, t), Packed.peek(t, i)), Bytes.peek(Tree.reify(U32, t), i), Writer.peek.pair(t, i))

def peek.cur(+c: U32, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Cur(c <> xs, t, n, i)) -> {Bytes.peek(Tree.reify(U32, t), i) == (Tree.reify(U32, t), c) : Array<U32> & U32}:
  match cur:
    case Tuple{Tuple{head, more}, e}:
      %head : {Bytes.peek(Tree.reify(U32, t), i) == (Tree.reify(U32, t), _) : Array<U32> & U32}
      peek.any(t, i)

# Copying the run p feeds its bytes to the writer.
def span(p: List<&2, U32>, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -o: Cbor.W, +cur: Cur(List.append(&2, U32, p, xs), t, n, i)) ->
  {Cbor.w.span.go(len(p), Bytes.peek(Tree.reify(U32, t), i), i, o) == (Tree.reify(U32, t), Writer.feed(p, o)) : Array<U32> & Cbor.W}:
  match p:
    case Nil{}:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), peek.any(t, i)) : {Cbor.w.span.go(0n, _, i, o) == (Tree.reify(U32, t), o) : Array<U32> & Cbor.W}
      {==}
    case +c <> +rest:
      +whole = List.append(&2, U32, rest, xs)
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), c), peek.cur(c, whole, t, n, i, cur)) : {Cbor.w.span.go(1n+len(rest), _, i, o) == (Tree.reify(U32, t), Writer.feed(p, o)) : Array<U32> & Cbor.W}
      span(rest, xs, t, n, U32.add(i, 1), Cbor.w.put(o, c), cur.next(c, whole, t, n, i, cur))

def len.append(+p: List<&2, U32>, +q: List<&2, U32>) -> {len(List.append(&2, U32, p, q)) == Nat.add(len(p), len(q)) : Nat}:
  match p:
    case Nil{}:
      {==}
    case c <> +rest:
      Equal.cong(Nat, Nat, x => 1n+x, len(List.append(&2, U32, rest, q)), Nat.add(len(rest), len(q)), len.append(rest, q))

def cur.drop(p: List<&2, U32>, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +j: U32, +cur: Cur(List.append(&2, U32, p, rest), t, n, i), +ej: {Nat.add(len(rest), U32.to_nat(j)) == U32.to_nat(n) : Nat}) -> Cur(rest, t, n, j):
  match p:
    case Nil{}:
      cur.at(rest, t, n, i, j, pos.eq(i, j, len(rest), n, cur.len(rest, t, n, i, cur), ej), cur)
    case +c <> +more:
      cur.drop(more, rest, t, n, U32.add(i, 1), j, cur.next(c, List.append(&2, U32, more, rest), t, n, i, cur), ej)

# Where the input continues k bytes after i.
def skip.len(+k: U32, +rest: List<&2, U32>, +n: U32, +i: U32, +e: {Nat.add(Nat.add(U32.to_nat(k), len(rest)), U32.to_nat(i)) == U32.to_nat(n) : Nat}) -> {Nat.add(len(rest), U32.to_nat(U32.add(i, k))) == U32.to_nat(n) : Nat}:
  +K = U32.to_nat(k)
  +R = len(rest)
  +I = U32.to_nat(i)
  +E : {Nat.add(Nat.add(I, K), R) == U32.to_nat(n) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(I, K), R), Nat.add(I, Nat.add(K, R)), U32.to_nat(n), MNat.add_assoc(I, K, R),
      Equal.trans(Nat, Nat.add(I, Nat.add(K, R)), Nat.add(Nat.add(K, R), I), U32.to_nat(n), MNat.add_comm(I, Nat.add(K, R)), e))
  +le : MNat.le(Nat.add(I, K), U32.to_nat(n)) = (%E : MNat.le(Nat.add(I, K), _); MNat.le_add_right(Nat.add(I, K), R))
  +fits : MNat.lt(Nat.add(I, K), Lemmas.pow2(32n)) = MNat.lt_of_le_of_lt(Nat.add(I, K), U32.to_nat(n), Lemmas.pow2(32n), le, Lemmas.u32_to_nat_lt(n))
  +arith : {Nat.add(R, Nat.add(I, K)) == Nat.add(Nat.add(K, R), I) : Nat} =
    Equal.trans(Nat, Nat.add(R, Nat.add(I, K)), Nat.add(R, Nat.add(K, I)), Nat.add(Nat.add(K, R), I), Equal.cong(Nat, Nat, y => Nat.add(R, y), Nat.add(I, K), Nat.add(K, I), MNat.add_comm(I, K)),
      Equal.trans(Nat, Nat.add(R, Nat.add(K, I)), Nat.add(Nat.add(R, K), I), Nat.add(Nat.add(K, R), I), Equal.sym(Nat, Nat.add(Nat.add(R, K), I), Nat.add(R, Nat.add(K, I)), MNat.add_assoc(R, K, I)),
        Equal.cong(Nat, Nat, y => Nat.add(y, I), Nat.add(R, K), Nat.add(K, R), MNat.add_comm(R, K))))
  %Equal.sym(Nat, U32.to_nat(U32.add(i, k)), Nat.add(I, K), Lemmas.u32_add_nat(i, k, fits)) : {Nat.add(R, _) == U32.to_nat(n) : Nat}
  Equal.trans(Nat, Nat.add(R, Nat.add(I, K)), Nat.add(Nat.add(K, R), I), U32.to_nat(n), arith, e)

# The cursor k bytes on, for a prefix p of k bytes.
def cur.skip(+p: List<&2, U32>, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +k: U32, +ek: {U32.to_nat(k) == len(p) : Nat}, +cur: Cur(List.append(&2, U32, p, rest), t, n, i)) -> Cur(rest, t, n, U32.add(i, k)):
  +whole : {Nat.add(Nat.add(U32.to_nat(k), len(rest)), U32.to_nat(i)) == U32.to_nat(n) : Nat} = (
    %Equal.sym(Nat, U32.to_nat(k), len(p), ek) : {Nat.add(Nat.add(_, len(rest)), U32.to_nat(i)) == U32.to_nat(n) : Nat}
    %len.append(p, rest) : {Nat.add(_, U32.to_nat(i)) == U32.to_nat(n) : Nat}
    cur.len(List.append(&2, U32, p, rest), t, n, i, cur))
  cur.drop(p, rest, t, n, i, U32.add(i, k), cur, skip.len(k, rest, n, i, whole))

def eq.refl(+c: U32) -> {True{} == U32.is_eq(c, c) : Bool}:
  Equal.trans(Bool, True{}, Nat.is_eq(U32.to_nat(c), U32.to_nat(c)), U32.is_eq(c, c), Equal.sym(Bool, Nat.is_eq(U32.to_nat(c), U32.to_nat(c)), True{}, MNat.is_eq_refl(U32.to_nat(c))), Equal.sym(Bool, U32.is_eq(c, c), Nat.is_eq(U32.to_nat(c), U32.to_nat(c)), Lemmas.u32_is_eq_nat(c, c)))
