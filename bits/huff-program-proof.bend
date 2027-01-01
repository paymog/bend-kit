import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-count-proof.bend as Count
import ./huff-cursors-proof.bend as C
import ./huff-assign-proof.bend as Assign

def save(long: Bool, +msb: Bool, +root: U32, +max: U32, +sym: U32, +len: U32, +code: U32, ts: Assign.Tables) -> Assign.Tables:
  match long ts:
    case False{} Assign.Tables{t, sub}:
      Assign.Tables{Assign.short_write(msb, root, sym, len, code, t), sub}
    case True{} Assign.Tables{+t, sub}:
      Assign.Tables{t, Assign.long_write(msb, root, max, sym, len, code, A.get(t, B.prefix(msb, root, len, code)), sub)}

def run(es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +max: U32, ts: Assign.Tables) -> Assign.Tables:
  match es:
    case Nil{}:
      ts
    case Con{B.Encoding{s, +l, c}, tail}:
      run(tail, msb, root, max, save(U32.is_gt(l, root), msb, root, max, s, l, c, ts))

def zero_first(a: Nat) -> {Cmp.is_gt(Nat.cmp(0n, a)) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def zero_short(+root: U32) -> {U32.is_gt(0, root) == False{} : Bool}:
  %L.u32_cmp_nat_sym(0, root) : {Cmp.is_gt(_) == False{} : Bool}
  zero_first(U32.to_nat(root))
def with_cursors(n: A.Tree, ts: Assign.Tables) -> Assign.Assignment:
  Assign.Tables{t, sub} = ts
  Assign.Assignment{n, t, sub}


def updated(long: Bool, +msb: Bool, +root: U32, +max: U32, +sym: U32, +len: U32, +n: A.Tree, +t: A.Tree, +sub: A.Tree,
    e: {U32.is_eq(len, 0) == False{} : Bool}) ->
    {Assign.update(long, msb, root, max, sym, len, n, t, sub) == with_cursors(C.bump(n, len), save(long, msb, root, max, sym, len, A.get(n, len), Assign.Tables{t, sub})) : Assign.Assignment}:
  match long:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(len, 0), False{}, e) :
        {Assign.short_update(_, msb, root, sym, len, n, t, sub) == Assign.Assignment{C.bump(n, len), Assign.short_write(msb, root, sym, len, A.get(n, len), t), sub} : Assign.Assignment}
      {==}

def skip_zero(+msb: Bool, +root: U32, +max: U32, +sym: U32, +len: U32, +n: A.Tree, +t: A.Tree, +sub: A.Tree, e: {U32.is_eq(len, 0) == True{} : Bool}) ->
    {Assign.consume(msb, root, max, sym, len, Assign.Assignment{n, t, sub}) == Assign.Assignment{n, t, sub} : Assign.Assignment}:
  %Equal.sym(U32, len, 0, Count.same_index(len, 0, e)) :
    {Assign.consume(msb, root, max, sym, _, Assign.Assignment{n, t, sub}) == Assign.Assignment{n, t, sub} : Assign.Assignment}
  %Equal.sym(Bool, U32.is_gt(0, root), False{}, zero_short(root)) :
    {Assign.update(_, msb, root, max, sym, 0, n, t, sub) == Assign.Assignment{n, t, sub} : Assign.Assignment}
  {==}

def exact_step(zero: Bool, +msb: Bool, +root: U32, +max: U32, +sym: U32, +len: U32, +n: A.Tree, +t: A.Tree, +sub: A.Tree, +tail: List<&2, B.Code>,
    e: {U32.is_eq(len, 0) == zero : Bool}, next: @cursor: A.Tree -> @ts: Assign.Tables ->
      {Assign.run(tail, msb, root, max, with_cursors(cursor, ts)) == run(C.ordered(tail, cursor), msb, root, max, ts) : Assign.Tables}) ->
    {Assign.run(tail, msb, root, max, Assign.consume(msb, root, max, sym, len, Assign.Assignment{n, t, sub})) ==
      run(C.pick(List<&2, B.Encoding>, zero, u => C.ordered(tail, n), u => Con{C.stamp(n, sym, len), C.ordered(tail, C.bump(n, len))}),
        msb, root, max, Assign.Tables{t, sub}) : Assign.Tables}:
  match zero:
    case True{}:
      %Equal.sym(Assign.Assignment, Assign.consume(msb, root, max, sym, len, Assign.Assignment{n, t, sub}), Assign.Assignment{n, t, sub},
        skip_zero(msb, root, max, sym, len, n, t, sub, e)) :
        {Assign.run(tail, msb, root, max, _) == run(C.ordered(tail, n), msb, root, max, Assign.Tables{t, sub}) : Assign.Tables}
      next(n, Assign.Tables{t, sub})
    case False{}:
      +ts = save(U32.is_gt(len, root), msb, root, max, sym, len, A.get(n, len), Assign.Tables{t, sub})
      %Equal.sym(Assign.Assignment, Assign.consume(msb, root, max, sym, len, Assign.Assignment{n, t, sub}), with_cursors(C.bump(n, len), ts),
        updated(U32.is_gt(len, root), msb, root, max, sym, len, n, t, sub, e)) :
        {Assign.run(tail, msb, root, max, _) == run(C.ordered(tail, C.bump(n, len)), msb, root, max, ts) : Assign.Tables}
      next(C.bump(n, len), ts)

def exact(xs: List<&2, B.Code>, +msb: Bool, +root: U32, +max: U32, +n: A.Tree, ts: Assign.Tables) ->
    {Assign.run(xs, msb, root, max, with_cursors(n, ts)) == run(C.ordered(xs, n), msb, root, max, ts) : Assign.Tables}:
  match xs ts:
    case Nil{} Assign.Tables{t, sub}:
      {==}
    case Con{B.Code{+s, +l}, +tail} Assign.Tables{+t, +sub}:
      exact_step(U32.is_eq(l, 0), msb, root, max, s, l, n, t, sub, tail, {==}, cursor => a => exact(tail, msb, root, max, cursor, a))
