import Base
import ./netip.bend as Netip
import ./v6-run-model.bend as M
import ./show-octet-proof.bend as O
import bend-mathlib@0.8.0.0/bool.bend as B

def and.left(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      {==}

def and.right(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}:
      Empty.absurd({b == True{} : Bool}, B.false_ne_true()(h))
    case True{}:
      h

def sample.zero(b: Bool) -> {U32.is_zero(Bool.pick(U32, b, 0, 1)) == b : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def step(+xs: List<&2, U32>, +zero: Bool, +i: U32, +run: U32, +start: U32, +best: U32, +length: U32) -> U32 & U32:
  +next = Bool.pick(U32, zero, U32.add(run, 1), 0)
  +begin = Bool.pick(U32, U32.is_zero(run), i, start)
  +longer = U32.is_gt(next, length)
  Netip.zeros.best(xs, U32.add(i, 1), next, begin, Bool.pick(U32, longer, begin, best), Bool.pick(U32, longer, next, length))

def bridge.go(+xs: List<&2, U32>, +i: U32, +run: U32, +start: U32, +best: U32, +len: U32) ->
  {Netip.zeros.best(xs, i, run, start, best, len) == Netip.zeros.best(M.sample(M.flags(xs)), i, run, start, best, len) : U32 & U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +tail}:
      +b = U32.is_zero(x)
      +more = M.sample(M.flags(tail))
      +next = Bool.pick(U32, b, U32.add(run, 1), 0)
      +begin = Bool.pick(U32, U32.is_zero(run), i, start)
      +longer = U32.is_gt(next, len)
      %Equal.sym(Bool, U32.is_zero(Bool.pick(U32, b, 0, 1)), b, sample.zero(b)) :
        {step(tail, b, i, run, start, best, len) == step(more, _, i, run, start, best, len) : U32 & U32}
      bridge.go(tail, U32.add(i, 1), next, begin, Bool.pick(U32, longer, begin, best), Bool.pick(U32, longer, next, len))

def same(a: U32 & U32, b: U32 & U32) -> Bool:
  (+x, +y) = a
  (+s, +t) = b
  Bool.and(U32.is_eq(x, s), U32.is_eq(y, t))

def same.ok(a: U32 & U32, b: U32 & U32, +h: {same(a, b) == True{} : Bool}) -> {a == b : U32 & U32}:
  (+x, +y) = a
  (+s, +t) = b
  +left = O.eq.of.word(x, s, and.left(U32.is_eq(x, s), U32.is_eq(y, t), h))
  +right = O.eq.of.word(y, t, and.right(U32.is_eq(x, s), U32.is_eq(y, t), h))
  %left : {(x, y) == (_, t) : U32 & U32}
  Equal.cong(U32, U32 & U32, u => (x, u), y, t, right)

def verdict(+bs: List<&2, Bool>) -> Bool:
  same(Netip.zeros.best(M.sample(bs), 0, 0, 0, 0, 0), M.words(M.best(bs, 0n)))

def app(a: List<&2, Bool>, b: List<&2, Bool>) -> List<&2, Bool>:
  List.append(&2, Bool, a, b)

def count(a: List<&2, Bool>) -> Nat:
  List.length(&2, Bool, a)

def all(f: Nat, +bs: List<&2, Bool>) -> Bool:
  match f:
    case 0n:
      verdict(bs)
    case 1n+ +p:
      Bool.and(all(p, app(bs, [False{}])), all(p, app(bs, [True{}])))

# There are only eight zero/nonzero flags, regardless of the 128 address bits.
def all.v6() -> {all(8n, Nil{}) == True{} : Bool}:
  {==}

def app.nil(+xs: List<&2, Bool>) -> {app(xs, Nil{}) == xs : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, bs => h <> bs, app(t, Nil{}), t, app.nil(t))

def app.snoc(+xs: List<&2, Bool>, +b: Bool, +ys: List<&2, Bool>) -> {app(app(xs, [b]), ys) == app(xs, b <> ys) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, bs => h <> bs, app(app(t, [b]), ys), app(t, b <> ys), app.snoc(t, b, ys))

def one(+n: Nat, +xs: List<&2, Bool>, b: Bool,
  h: {Bool.and(all(n, app(xs, [False{}])), all(n, app(xs, [True{}]))) == True{} : Bool}) -> {all(n, app(xs, [b])) == True{} : Bool}:
  match b:
    case False{}:
      and.left(all(n, app(xs, [False{}])), all(n, app(xs, [True{}])), h)
    case True{}:
      and.right(all(n, app(xs, [False{}])), all(n, app(xs, [True{}])), h)

def select(+bs: List<&2, Bool>, +pre: List<&2, Bool>, h: {all(count(bs), pre) == True{} : Bool}) -> {verdict(app(pre, bs)) == True{} : Bool}:
  match bs:
    case Nil{}:
      %Equal.sym(List<&2, Bool>, app(pre, Nil{}), pre, app.nil(pre)) : {verdict(_) == True{} : Bool}
      h
    case Con{+b, +t}:
      %app.snoc(pre, b, t) : {verdict(_) == True{} : Bool}
      select(t, app(pre, [b]), one(count(t), pre, b, h))

def count.flags(+gs: List<&2, U32>) -> {count(M.flags(gs)) == List.length(&2, U32, gs) : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{h, +t}:
      Equal.cong(Nat, Nat, p => 1n+p, count(M.flags(t)), List.length(&2, U32, t), count.flags(t))

def agrees(+gs: List<&2, U32>, e: {List.length(&2, U32, gs) == 8n : Nat}) ->
  {Netip.zeros.best(gs, 0, 0, 0, 0, 0) == M.words(M.best(M.flags(gs), 0n)) : U32 & U32}:
  +bs = M.flags(gs)
  +width = Equal.trans(Nat, count(bs), List.length(&2, U32, gs), 8n, count.flags(gs), e)
  +covers : {all(count(bs), Nil{}) == True{} : Bool} =
    (%Equal.sym(Nat, count(bs), 8n, width) : {all(_, Nil{}) == True{} : Bool}; all.v6())
  -w = M.words(M.best(bs, 0n))
  -orig = Netip.zeros.best(gs, 0, 0, 0, 0, 0)
  -sample = Netip.zeros.best(M.sample(bs), 0, 0, 0, 0, 0)
  Equal.trans(U32 & U32, orig, sample, w, bridge.go(gs, 0, 0, 0, 0, 0),
    same.ok(Netip.zeros.best(M.sample(bs), 0, 0, 0, 0, 0), M.words(M.best(bs, 0n)), select(bs, Nil{}, covers)))
