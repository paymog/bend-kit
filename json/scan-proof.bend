import Base
import ./json.bend as Json
import ./parser-proof.bend as Parse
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

def pos.eq(+i: U32, +j: U32, +k: Nat, +n: U32, ei: {Nat.add(k, U32.to_nat(i)) == U32.to_nat(n) : Nat}, ej: {Nat.add(k, U32.to_nat(j)) == U32.to_nat(n) : Nat}) -> {i == j : U32}:
  Lemmas.u32_to_nat_inj(i, j, MNat.add_left_cancel(k, U32.to_nat(i), U32.to_nat(j), Equal.trans(Nat, Nat.add(k, U32.to_nat(i)), U32.to_nat(n), Nat.add(k, U32.to_nat(j)), ei, Equal.sym(Nat, Nat.add(k, U32.to_nat(j)), U32.to_nat(n), ej))))

def pk.cur(+c: U32, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Cur(c <> xs, t, n, i)) -> {(Tree.reify(U32, t), c) == Json.pk(Tree.reify(U32, t), n, i) : Array<U32> & U32}:
  match cur:
    case Tuple{Tuple{head, more}, e}:
      Parse.pk.at(t, n, i, c, in.range(i, n, len(xs), e), head)

def pk.end(+t: Tree.Tree<U32>, +n: U32, +i: U32, e: {Nat.add(0n, U32.to_nat(i)) == U32.to_nat(n) : Nat}) -> {(Tree.reify(U32, t), 256) == Json.pk(Tree.reify(U32, t), n, i) : Array<U32> & U32}:
  +same : {i == n : U32} = Lemmas.u32_to_nat_inj(i, n, e)
  +off : {U32.is_lt(i, n) == False{} : Bool} = (%same : {U32.is_lt(i, _) == False{} : Bool}; %lt.nat(i, i) : {_ == False{} : Bool}; nat.lt.self(U32.to_nat(i)))
  %Equal.sym(Bool, U32.is_lt(i, n), False{}, off) : {(Tree.reify(U32, t), 256) == Json.pk.if(_, Tree.reify(U32, t), i) : Array<U32> & U32}
  {==}

# The byte at i, or 256 at the end.
def pk.first(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Cur(xs, t, n, i)) -> {(Tree.reify(U32, t), first(xs)) == Json.pk(Tree.reify(U32, t), n, i) : Array<U32> & U32}:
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

def cur.at(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +j: U32, e: {i == j : U32}, +cur: Cur(xs, t, n, i)) -> Cur(xs, t, n, j):
  %e : Cur(xs, t, n, _)
  cur

def cur.len(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Cur(xs, t, n, i)) -> {Nat.add(len(xs), U32.to_nat(i)) == U32.to_nat(n) : Nat}:
  match cur:
    case Tuple{a, e}:
      e

def Oks(~ok: @+c: U32 -> Bool, xs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case +c <> tail:
      Sigma<&2, &2, {ok(c) == True{} : Bool}, h => Oks(~ok, tail)>

def cls.step(~ok: @+c: U32 -> Bool, +c: U32, -a: Array<U32>, e: {ok(c) == True{} : Bool}) -> {Json.run.cls(~ok, (a, c)) == (a, c, True{}) : Array<U32> & U32 & Bool}:
  %Equal.sym(Bool, ok(c), True{}, e) : {(a, c, _) == (a, c, True{}) : Array<U32> & U32 & Bool}
  {==}

# A run of ok bytes p ends at the first byte after p that is not ok.
def run.walk(~ok: @+c: U32 -> Bool, p: List<&2, U32>, g: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +j: U32,
  +cur: Cur(List.append(&2, U32, p, xs), t, n, i), oks: Oks(~ok, p), +room: MNat.le(len(p), g), stop: {ok(first(xs)) == False{} : Bool}, +ej: {Nat.add(len(xs), U32.to_nat(j)) == U32.to_nat(n) : Nat}) ->
  {Json.run(~ok, g, Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), j, first(xs)) : Array<U32> & U32 & U32}:
  match p g:
    case Nil{} _:
      +same = pos.eq(i, j, len(xs), n, cur.len(xs, t, n, i, cur), ej)
      %pk.first(xs, t, n, i, cur) : {Json.run.go(~ok, g, Json.run.cls(~ok, _), n, i) == (Tree.reify(U32, t), j, first(xs)) : Array<U32> & U32 & U32}
      %Equal.sym(Bool, ok(first(xs)), False{}, stop) : {Json.run.go(~ok, g, (Tree.reify(U32, t), first(xs), _), n, i) == (Tree.reify(U32, t), j, first(xs)) : Array<U32> & U32 & U32}
      %same : {Json.run.go(~ok, g, (Tree.reify(U32, t), first(xs), False{}), n, i) == (Tree.reify(U32, t), _, first(xs)) : Array<U32> & U32 & U32}
      Equal.sym(Array<U32> & U32 & U32, (Tree.reify(U32, t), i, first(xs)), Json.run.go(~ok, g, (Tree.reify(U32, t), first(xs), False{}), n, i), Parse.run.go.stopped(~ok, g, Tree.reify(U32, t), first(xs), n, i))
    case +c <> +rest 0n:
      Empty.absurd({Json.run(~ok, g, Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), j, first(xs)) : Array<U32> & U32 & U32}, MNat.lt_irrefl(0n)(MNat.lt_of_lt_of_le(0n, 1n+len(rest), 0n, {==}, room)))
    case +c <> +rest 1n+h:
      match oks:
        case Tuple{okc, more}:
          +whole = List.append(&2, U32, rest, xs)
          %pk.cur(c, whole, t, n, i, cur) : {Json.run.go(~ok, g, Json.run.cls(~ok, _), n, i) == (Tree.reify(U32, t), j, first(xs)) : Array<U32> & U32 & U32}
          %Equal.sym(Array<U32> & U32 & Bool, Json.run.cls(~ok, (Tree.reify(U32, t), c)), (Tree.reify(U32, t), c, True{}), cls.step(~ok, c, Tree.reify(U32, t), okc)) : {Json.run.go(~ok, g, _, n, i) == (Tree.reify(U32, t), j, first(xs)) : Array<U32> & U32 & U32}
          run.walk(~ok, rest, h, xs, t, n, U32.add(i, 1), j, cur.next(c, whole, t, n, i, cur), more, room, stop, ej)

def peek.cur(+c: U32, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Cur(c <> xs, t, n, i)) -> {Bytes.peek(Tree.reify(U32, t), i) == (Tree.reify(U32, t), c) : Array<U32> & U32}:
  match cur:
    case Tuple{Tuple{head, more}, e}:
      %head : {Bytes.peek(Tree.reify(U32, t), i) == (Tree.reify(U32, t), _) : Array<U32> & U32}
      Equal.sym(Array<U32> & U32, (Tree.reify(U32, t), Packed.peek(t, i)), Bytes.peek(Tree.reify(U32, t), i), Writer.peek.pair(t, i))

def peek.any(+t: Tree.Tree<U32>, +i: U32) -> {Bytes.peek(Tree.reify(U32, t), i) == (Tree.reify(U32, t), Packed.peek(t, i)) : Array<U32> & U32}:
  Equal.sym(Array<U32> & U32, (Tree.reify(U32, t), Packed.peek(t, i)), Bytes.peek(Tree.reify(U32, t), i), Writer.peek.pair(t, i))

# Copying the run p feeds its bytes to the writer.
def span(p: List<&2, U32>, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -o: Json.W, +cur: Cur(List.append(&2, U32, p, xs), t, n, i)) ->
  {Json.w.span.go(len(p), Bytes.peek(Tree.reify(U32, t), i), i, o) == (Tree.reify(U32, t), Writer.feed(p, o)) : Array<U32> & Json.W}:
  match p:
    case Nil{}:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), peek.any(t, i)) : {Json.w.span.go(0n, _, i, o) == (Tree.reify(U32, t), o) : Array<U32> & Json.W}
      {==}
    case +c <> +rest:
      +whole = List.append(&2, U32, rest, xs)
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), c), peek.cur(c, whole, t, n, i, cur)) : {Json.w.span.go(1n+len(rest), _, i, o) == (Tree.reify(U32, t), Writer.feed(p, o)) : Array<U32> & Json.W}
      span(rest, xs, t, n, U32.add(i, 1), Json.w.put(o, c), cur.next(c, whole, t, n, i, cur))

def feed.append(+p: List<&2, U32>, +q: List<&2, U32>, -o: Json.W) -> {Writer.feed(List.append(&2, U32, p, q), o) == Writer.feed(q, Writer.feed(p, o)) : Json.W}:
  match p:
    case Nil{}:
      {==}
    case +c <> +rest:
      feed.append(rest, q, Json.w.put(o, c))

def len.append(+p: List<&2, U32>, +q: List<&2, U32>) -> {len(List.append(&2, U32, p, q)) == Nat.add(len(p), len(q)) : Nat}:
  match p:
    case Nil{}:
      {==}
    case c <> +rest:
      Equal.cong(Nat, Nat, x => 1n+x, len(List.append(&2, U32, rest, q)), Nat.add(len(rest), len(q)), len.append(rest, q))

# The distance from i to j, where j is |p| bytes later.
def gap(+p: List<&2, U32>, +xs: List<&2, U32>, +n: U32, +i: U32, +j: U32, ei: {Nat.add(len(List.append(&2, U32, p, xs)), U32.to_nat(i)) == U32.to_nat(n) : Nat}, ej: {Nat.add(len(xs), U32.to_nat(j)) == U32.to_nat(n) : Nat}) -> {U32.to_nat(U32.sub(j, i)) == len(p) : Nat}:
  +P = len(p)
  +X = len(xs)
  +I = U32.to_nat(i)
  +J = U32.to_nat(j)
  +A = len(List.append(&2, U32, p, xs))
  +ei2 : {Nat.add(X, Nat.add(P, I)) == U32.to_nat(n) : Nat} =
    Equal.trans(Nat, Nat.add(X, Nat.add(P, I)), Nat.add(P, Nat.add(X, I)), U32.to_nat(n), MNat.add_left_comm(X, P, I),
      Equal.trans(Nat, Nat.add(P, Nat.add(X, I)), Nat.add(Nat.add(P, X), I), U32.to_nat(n), Equal.sym(Nat, Nat.add(Nat.add(P, X), I), Nat.add(P, Nat.add(X, I)), MNat.add_assoc(P, X, I)),
        Equal.trans(Nat, Nat.add(Nat.add(P, X), I), Nat.add(A, I), U32.to_nat(n), Equal.cong(Nat, Nat, y => Nat.add(y, I), Nat.add(P, X), A, Equal.sym(Nat, A, Nat.add(P, X), len.append(p, xs))), ei)))
  +ej2 : {J == Nat.add(P, I) : Nat} = MNat.add_left_cancel(X, J, Nat.add(P, I), Equal.trans(Nat, Nat.add(X, J), U32.to_nat(n), Nat.add(X, Nat.add(P, I)), ej, Equal.sym(Nat, Nat.add(X, Nat.add(P, I)), U32.to_nat(n), ei2)))
  +le : MNat.le(I, J) = (%Equal.sym(Nat, J, Nat.add(P, I), ej2) : MNat.le(I, _); Packed.le_add_left(I, P))
  %Equal.sym(Nat, U32.to_nat(U32.sub(j, i)), Nat.sub(J, I), Lemmas.u32_sub_nat(j, i, le)) : {_ == P : Nat}
  %Equal.sym(Nat, J, Nat.add(P, I), ej2) : {Nat.sub(_, I) == P : Nat}
  MNat.add_sub_cancel(P, I)

def run.one(~ok: @+c: U32 -> Bool, +c: U32, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, h: Nat, +cur: Cur(c <> xs, t, n, i), okc: {ok(c) == True{} : Bool}) ->
  {Json.run(~ok, 1n+h, Tree.reify(U32, t), n, i) == Json.run(~ok, h, Tree.reify(U32, t), n, U32.add(i, 1)) : Array<U32> & U32 & U32}:
  %pk.cur(c, xs, t, n, i, cur) : {Json.run.go(~ok, 1n+h, Json.run.cls(~ok, _), n, i) == Json.run(~ok, h, Tree.reify(U32, t), n, U32.add(i, 1)) : Array<U32> & U32 & U32}
  %Equal.sym(Array<U32> & U32 & Bool, Json.run.cls(~ok, (Tree.reify(U32, t), c)), (Tree.reify(U32, t), c, True{}), cls.step(~ok, c, Tree.reify(U32, t), okc)) : {Json.run.go(~ok, 1n+h, _, n, i) == Json.run(~ok, h, Tree.reify(U32, t), n, U32.add(i, 1)) : Array<U32> & U32 & U32}
  {==}

# The run stops at once on a byte that is not ok.
def run.stop(~ok: @+c: U32 -> Bool, +g: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Cur(xs, t, n, i), stop: {ok(first(xs)) == False{} : Bool}) ->
  {Json.run(~ok, g, Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), i, first(xs)) : Array<U32> & U32 & U32}:
  run.walk(~ok, Nil{}, g, xs, t, n, i, i, cur, Unit{}, MNat.zero_le(g), stop, cur.len(xs, t, n, i, cur))

def pos.first(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Cur(xs, t, n, i)) -> {Json.pos(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), i, first(xs)) : Array<U32> & U32 & U32}:
  %pk.first(xs, t, n, i, cur) : {Json.pos.of(i, _) == (Tree.reify(U32, t), i, first(xs)) : Array<U32> & U32 & U32}
  {==}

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
