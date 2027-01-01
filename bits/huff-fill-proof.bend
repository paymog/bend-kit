import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-count-proof.bend as C

def fill(f: Nat, t: A.Tree, +i: U32, +step: U32, +value: U32) -> A.Tree:
  match f:
    case 0n:
      t
    case 1n+p:
      fill(p, A.set(t, i, value), U32.add(i, step), step, value)

def bridge(f: Nat, +t: A.Tree, +i: U32, +step: U32, +value: U32) ->
    {B.fill(f, A.build(t), i, step, value) == A.build(fill(f, t, i, step, value)) : Array<U32>}:
  match f:
    case 0n:
      {==}
    case 1n+ +p:
      %Equal.sym(Array<U32>, Array.set(U32, A.build(t), i, value), A.build(A.set(t, i, value)), A.set_bridge(t, i, value)) :
        {B.fill(p, _, U32.add(i, step), step, value) == A.build(fill(1n+p, t, i, step, value)) : Array<U32>}
      bridge(p, A.set(t, i, value), U32.add(i, step), step, value)

def visited(f: Nat, +i: U32, +step: U32, +q: U32) -> Bool:
  match f:
    case 0n:
      False{}
    case 1n+p:
      Bool.or(U32.is_eq(i, q), visited(p, U32.add(i, step), step, q))

def fits(+d: Nat, f: Nat, +i: U32, +step: U32) -> Type:
  match f:
    case 0n:
      Unit
    case 1n+p:
      N.lt(U32.to_nat(i), L.pow2(d)) & fits(d, p, U32.add(i, step), step)

def shape(+d: Nat, f: Nat, +t: A.Tree, +i: U32, +step: U32, +value: U32, h: A.shape(d, t)) -> A.shape(d, fill(f, t, i, step, value)):
  match f:
    case 0n:
      h
    case 1n+ +p:
      shape(d, p, A.set(t, i, value), U32.add(i, step), step, value, A.set_shape(d, t, i, value, h))

def pick_repeat(b: Bool, +x: U32) -> {Bool.pick(U32, b, x, x) == x : U32}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def read_step(same: Bool, +d: Nat, +f: Nat, +t: A.Tree, +i: U32, +step: U32, +q: U32, +value: U32, sh: A.shape(d, t),
    hd: N.lt(d, 32n), hi: N.lt(U32.to_nat(i), L.pow2(d)), hq: N.lt(U32.to_nat(q), L.pow2(d)),
    eq: {U32.is_eq(i, q) == same : Bool},
    tail: {A.get(fill(f, A.set(t, i, value), U32.add(i, step), step, value), q) ==
      Bool.pick(U32, visited(f, U32.add(i, step), step, q), value, A.get(A.set(t, i, value), q)) : U32}) ->
    {A.get(fill(f, A.set(t, i, value), U32.add(i, step), step, value), q) ==
      Bool.pick(U32, Bool.or(same, visited(f, U32.add(i, step), step, q)), value, A.get(t, q)) : U32}:
  match same:
    case False{}:
      %A.frame(d, t, i, q, value, sh, hd, hi, hq, eq) :
        {A.get(fill(f, A.set(t, i, value), U32.add(i, step), step, value), q) == Bool.pick(U32, visited(f, U32.add(i, step), step, q), value, _) : U32}
      tail
    case True{}:
      +pick = visited(f, U32.add(i, step), step, q)
      +same_slot = C.same_index(i, q, eq)
      +hit : {A.get(A.set(t, i, value), q) == value : U32} = (
        %same_slot : {A.get(A.set(t, i, value), _) == value : U32}
        A.get_set(t, i, value))
      %pick_repeat(pick, value) : {A.get(fill(f, A.set(t, i, value), U32.add(i, step), step, value), q) == _ : U32}
      %hit : {A.get(fill(f, A.set(t, i, value), U32.add(i, step), step, value), q) == Bool.pick(U32, pick, value, _) : U32}
      tail

def read_both(+d: Nat, +f: Nat, +t: A.Tree, +i: U32, +step: U32, +q: U32, +value: U32,
    hs: A.shape(d, t) & A.shape(d, t), hd: N.lt(d, 32n), hi: N.lt(U32.to_nat(i), L.pow2(d)), hq: N.lt(U32.to_nat(q), L.pow2(d)),
    next: A.shape(d, A.set(t, i, value)) -> {A.get(fill(f, A.set(t, i, value), U32.add(i, step), step, value), q) ==
      Bool.pick(U32, visited(f, U32.add(i, step), step, q), value, A.get(A.set(t, i, value), q)) : U32}) ->
    {A.get(fill(1n+f, t, i, step, value), q) == Bool.pick(U32, visited(1n+f, i, step, q), value, A.get(t, q)) : U32}:
  (sx, sy) = hs
  read_step(U32.is_eq(i, q), d, f, t, i, step, q, value, sx, hd, hi, hq, {==}, next(A.set_shape(d, t, i, value, sy)))

def read(+d: Nat, f: Nat, +t: A.Tree, +i: U32, +step: U32, +q: U32, +value: U32, sh: A.shape(d, t), +hd: N.lt(d, 32n),
    +hq: N.lt(U32.to_nat(q), L.pow2(d)), each: fits(d, f, i, step)) ->
    {A.get(fill(f, t, i, step, value), q) == Bool.pick(U32, visited(f, i, step, q), value, A.get(t, q)) : U32}:
  match f:
    case 0n:
      {==}
    case 1n+ +p:
      (hi, next) = each
      read_both(d, p, t, i, step, q, value, A.shape_copy(d, t, sh), hd, hi, hq,
        s => read(d, p, A.set(t, i, value), U32.add(i, step), step, q, value, s, hd, hq, next))
