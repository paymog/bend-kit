import Base
import ./v6-run-model.bend as M
import ./show-v6-fields-proof.bend as F
import ./show-v6-decode-proof.bend as D
import ./show-decimal-proof.bend as Num
import bend-mathlib@0.8.0.0/nat.bend as N

def Leading(+gs: List<&2, U32>, +n: Nat) -> Data:
  +Sigma<List<&2, U32>, t => {gs == D.app(D.zeros(n), t) : List<&2, U32>}>

def lead.case(+x: U32, +t: List<&2, U32>, b: Bool, eq: {U32.is_zero(x) == b : Bool}, h: Leading(t, M.starts(M.flags(t)))) ->
  Leading(x <> t, M.starts(b <> M.flags(t))):
  match b:
    case False{}:
      (x <> t, {==})
    case True{}:
      (+rest, e) = h
      +xz = Num.zero.eq(x, eq)
      (rest, (%Equal.sym(U32, x, 0, xz) : {_ <> t == 0 <> D.app(D.zeros(M.starts(M.flags(t))), rest) : List<&2, U32>};
        Equal.cong(List<&2, U32>, List<&2, U32>, xs => 0 <> xs, t, D.app(D.zeros(M.starts(M.flags(t))), rest), e)))

def lead(+gs: List<&2, U32>) -> Leading(gs, M.starts(M.flags(gs))):
  match gs:
    case Nil{}:
      (Nil{}, {==})
    case Con{+x, +t}:
      lead.case(x, t, U32.is_zero(x), {==}, lead(t))

def window.len(+xs: List<&2, U32>, +i: Nat, +start: Nat, k: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+ +p:
      +Sigma<List<&2, U32>, pre => +Sigma<List<&2, U32>, post =>
        +Sigma<{start == Nat.add(i, D.len(pre)) : Nat}, _ => {xs == D.expanded(pre, 1n+p, post) : List<&2, U32>}>>>

def RunWindow(+xs: List<&2, U32>, +i: Nat, r: M.Run) -> Data:
  match r:
    case M.Run{s, k}:
      window.len(xs, i, s, k)

def window.lead(+xs: List<&2, U32>, +i: Nat, k: Nat, h: Leading(xs, k)) -> window.len(xs, i, i, k):
  match k:
    case 0n:
      Unit{}
    case 1n+ +p:
      (post, e) = h
      (Nil{}, post, N.add_zero_sym(i), e)

def window.cons(+x: U32, +xs: List<&2, U32>, +i: Nat, +s: Nat, k: Nat, h: window.len(xs, 1n+i, s, k)) -> window.len(x <> xs, i, s, k):
  match k:
    case 0n:
      Unit{}
    case 1n+ +p:
      (+pre, +post, start, e) = h
      (x <> pre, post,
        Equal.trans(Nat, s, 1n+Nat.add(i, D.len(pre)), Nat.add(i, 1n+D.len(pre)), start, N.add_succ_sym(i, D.len(pre))),
        Equal.cong(List<&2, U32>, List<&2, U32>, t => x <> t, xs, D.expanded(pre, 1n+p, post), e))

def choose.case(+x: U32, +xs: List<&2, U32>, +i: Nat, +cur: Nat, +s: Nat, +k: Nat, b: Bool,
  front: Leading(x <> xs, cur), back: window.len(xs, 1n+i, s, k)) -> RunWindow(x <> xs, i, M.choose.case(i, cur, b, M.Run{s, k})):
  match b:
    case True{}:
      window.lead(x <> xs, i, cur, front)
    case False{}:
      window.cons(x, xs, i, s, k, back)

def choose(+x: U32, +xs: List<&2, U32>, +i: Nat, r: M.Run, front: Leading(x <> xs, M.starts(M.flags(x <> xs))), back: RunWindow(xs, 1n+i, r)) ->
  RunWindow(x <> xs, i, M.choose(i, M.starts(M.flags(x <> xs)), r)):
  match r:
    case M.Run{+s, +k}:
      +cur = M.starts(M.flags(x <> xs))
      choose.case(x, xs, i, cur, s, k, Bool.and(Nat.is_lt(0n, cur), Nat.is_le(k, cur)), front, back)

def best(+gs: List<&2, U32>, +i: Nat) -> RunWindow(gs, i, M.best(M.flags(gs), i)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      choose(x, t, i, M.best(M.flags(t), 1n+i), lead(x <> t), best(t, 1n+i))

def take(k: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match k xs:
    case 0n _:
      Nil{}
    case 1n+p Nil{}:
      Nil{}
    case 1n+p Con{x, t}:
      x <> take(p, t)

def drop(k: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match k xs:
    case 0n _:
      xs
    case 1n+p Nil{}:
      Nil{}
    case 1n+p Con{x, t}:
      drop(p, t)

def take.app(+xs: List<&2, U32>, +ys: List<&2, U32>) -> {take(D.len(xs), D.app(xs, ys)) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, gs => x <> gs, take(D.len(t), D.app(t, ys)), t, take.app(t, ys))

def drop.app(+xs: List<&2, U32>, +ys: List<&2, U32>) -> {drop(D.len(xs), D.app(xs, ys)) == ys : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      drop.app(t, ys)

def drop.zeros(+k: Nat, +xs: List<&2, U32>) -> {drop(k, D.app(D.zeros(k), xs)) == xs : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      drop.zeros(p, xs)

def text.len(+gs: List<&2, U32>, +s: Nat, k: Nat) -> String:
  match k:
    case 0n:
      F.plain(gs)
    case 1n:
      F.plain(gs)
    case 2n+p:
      F.gap(take(s, gs), drop(2n+p, drop(s, gs)))

def text(+gs: List<&2, U32>, r: M.Run) -> String:
  match r:
    case M.Run{s, k}:
      text.len(gs, s, k)

def text.expanded(+pre: List<&2, U32>, +post: List<&2, U32>, +p: Nat) ->
  {text.len(D.expanded(pre, 2n+p, post), D.len(pre), 2n+p) == F.gap(pre, post) : String}:
  +q = D.app(D.zeros(2n+p), post)
  +s = D.len(pre)
  %Equal.sym(List<&2, U32>, take(s, D.app(pre, q)), pre, take.app(pre, q)) :
    {F.gap(_, drop(2n+p, drop(s, D.app(pre, q)))) == F.gap(pre, post) : String}
  %Equal.sym(List<&2, U32>, drop(s, D.app(pre, q)), q, drop.app(pre, q)) :
    {F.gap(pre, drop(2n+p, _)) == F.gap(pre, post) : String}
  Equal.cong(List<&2, U32>, String, t => F.gap(pre, t), drop(2n+p, q), post, drop.zeros(2n+p, post))
