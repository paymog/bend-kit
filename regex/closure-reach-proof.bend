import Base
import ./closure-graph-proof.bend as G
import ./dfa-lead-closure-proof.bend as Cover
import ./dfa-first-proof.bend as Member
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/bool.bend as B

def skip(+a: U32, +q: U32, +xs: List<&2, U32>, next: Cover.In(q, xs)) -> Cover.In(q, a <> xs):
  Member.ref.tail(U32.is_eq(a, q), q, xs, next)

def right(xs: List<&2, U32>, +ys: List<&2, U32>, +q: U32, proof: Cover.In(q, ys)) -> Cover.In(q, List.append(&2, U32, xs, ys)):
  match xs:
    case Nil{}:
      proof
    case Con{a, +rest}:
      skip(a, q, List.append(&2, U32, rest, ys), right(rest, ys, q, proof))

def split(hit: Bool, +a: U32, +q: U32, +xs: List<&2, U32>, eq: {U32.is_eq(a, q) == hit : Bool}, proof: Cover.In(q, a <> xs)) ->
    {a == q : U32} | Cover.In(q, xs):
  match hit:
    case True{}:
      Inl{Word.eq.word(a, q, eq)}
    case False{}:
      Inr{(%eq : {List.any.if(_ => List.contains(~U32, ~U32.is_eq, xs, q), _) == True{} : Bool}; proof)}

def append.branch(+a: U32, +q: U32, +rest: List<&2, U32>, +xs: List<&2, U32>, side: {a == q : U32} | Cover.In(q, rest),
    go: Cover.In(q, rest) -> Cover.In(q, xs)) -> Cover.In(q, a <> xs):
  match side:
    case Inl{eq}:
      %eq : Cover.In(_, a <> xs)
      Member.ref.head(a, xs)
    case Inr{proof}:
      skip(a, q, xs, go(proof))

def append.left(xs: List<&2, U32>, +ys: List<&2, U32>, +q: U32, have: Cover.In(q, xs)) ->
    Cover.In(q, List.append(&2, U32, xs, ys)):
  match xs:
    case Nil{}:
      Empty.absurd(Cover.In(q, ys), B.false_ne_true()(have))
    case Con{+a, +rest}:
      append.branch(a, q, rest, List.append(&2, U32, rest, ys), split(U32.is_eq(a, q), a, q, rest, {==}, have),
        proof => append.left(rest, ys, q, proof))
