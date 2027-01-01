import Base
import ./xml.bend as X
import ../bytes/decimal-proof.bend as Dec
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Prefix(+s: String) -> Data:
  +Sigma<{X.ent(SCon{'#', s}) == X.ent.char(U32.read(s)) : Maybe<&2, U32>}, _ =>
    {U32.read(s) == U32.read.go(s, 0) : Maybe<&2, U32>}>

def Digit(+word: U32, +t: String) -> Data:
  +Sigma<{U32.sub(U32.add(48, word), 48) == word : U32}, _ => Prefix(SCon{Chr{U32.add(48, word)}, t})>

def digit(n: Nat, +t: String, ok: N.lt(n, 10n)) -> Digit(U32.from_nat(n), t):
  match n:
    case 0n:
      ({==}, ({==}, {==}))
    case 1n:
      ({==}, ({==}, {==}))
    case 2n:
      ({==}, ({==}, {==}))
    case 3n:
      ({==}, ({==}, {==}))
    case 4n:
      ({==}, ({==}, {==}))
    case 5n:
      ({==}, ({==}, {==}))
    case 6n:
      ({==}, ({==}, {==}))
    case 7n:
      ({==}, ({==}, {==}))
    case 8n:
      ({==}, ({==}, {==}))
    case 9n:
      ({==}, ({==}, {==}))
    case 10n+k:
      Empty.absurd(Digit(U32.from_nat(10n+k), t), N.lt_zero(k)(ok))

def shown(+n: U32, +t: String, bound: N.lt(U32.to_nat(U32.mod(n, 10)), 10n)) -> Digit(U32.mod(n, 10), t):
  +d = U32.mod(n, 10)
  %L.u32_from_to_nat(d) : Digit(_, t)
  digit(U32.to_nat(d), t, bound)

def info(+n: U32, +t: String, spec: {Nat.add(Nat.mul(U32.to_nat(U32.div(n, 10)), 10n), U32.to_nat(U32.mod(n, 10))) == U32.to_nat(n) : Nat} &
    N.lt(U32.to_nat(U32.mod(n, 10)), 10n)) -> Digit(U32.mod(n, 10), t):
  (_, bound) = spec
  shown(n, t, bound)

def peel(+n: U32, +t: String, cancel: {U32.sub(U32.add(48, U32.mod(n, 10)), 48) == U32.mod(n, 10) : U32}) ->
    {U32.read.go(SCon{Chr{U32.add(48, U32.mod(n, 10))}, t}, U32.div(n, 10)) == U32.read.go(t, n) : Maybe<&2, U32>}:
  +q = U32.div(n, 10)
  +d = U32.mod(n, 10)
  %Equal.sym(U32, U32.sub(U32.add(48, d), 48), d, cancel) : {U32.read.if(t, U32.add(U32.mul(q, 10), _),
    U32.is_eq(U32.div(U32.add(U32.mul(q, 10), _), 10), q)) == U32.read.go(t, n) : Maybe<&2, U32>}
  %Equal.sym(U32, U32.add(U32.mul(q, 10), d), n, L.u32_div_mul_add_mod(n, 10, {==})) :
    {U32.read.if(t, _, U32.is_eq(U32.div(_, 10), q)) == U32.read.go(t, n) : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(q, q), True{}, Dec.eq_refl(q)) : {U32.read.if(t, n, _) == U32.read.go(t, n) : Maybe<&2, U32>}
  {==}

def Proven(+s: String, +v: Maybe<&2, U32>) -> Data:
  +Sigma<Prefix(s), _ => {U32.read.go(s, 0) == v : Maybe<&2, U32>}>

def unstep(+n: U32, +acc: String, +s: String, proof: Proven(s, U32.read.go(SCon{Chr{U32.add(48, U32.mod(n, 10))}, acc}, U32.div(n, 10))),
    cancel: {U32.sub(U32.add(48, U32.mod(n, 10)), 48) == U32.mod(n, 10) : U32}) -> Proven(s, U32.read.go(acc, n)):
  (prefix, parses) = proof
  (prefix, Equal.trans(Maybe<&2, U32>, U32.read.go(s, 0), U32.read.go(SCon{Chr{U32.add(48, U32.mod(n, 10))}, acc}, U32.div(n, 10)), U32.read.go(acc, n),
    parses, peel(n, acc, cancel)))

def stopped(+n: U32, +acc: String, zero: {n == 0 : U32}, seed: Prefix(acc)) -> Proven(acc, U32.read.go(acc, n)):
  %Equal.sym(U32, n, 0, zero) : Proven(acc, U32.read.go(acc, _))
  (seed, {==})

def divided(+n: U32) -> {Dec.divide(10n, n) == 0 : U32}:
  Dec.zero_of_le(Dec.divide(10n, n), Dec.divide_zero(n))

def zero.test(+n: U32, eq: {U32.is_zero(n) == True{} : Bool}) -> {n == 0 : U32}:
  Dec.zero_of_le(n, L.u32_eq0_to_le(n, eq))

def finish.push(+f: Nat, +n: U32, +acc: String, facts: Digit(U32.mod(n, 10), acc),
    recur: Prefix(SCon{Chr{U32.add(48, U32.mod(n, 10))}, acc}) ->
      Proven(U32.show.go(f, U32.div(n, 10), SCon{Chr{U32.add(48, U32.mod(n, 10))}, acc}), U32.read.go(SCon{Chr{U32.add(48, U32.mod(n, 10))}, acc}, U32.div(n, 10)))) ->
    Proven(U32.show.fin(f, acc, n, False{}), U32.read.go(acc, n)):
  (cancel, prefix) = facts
  +s : String = SCon{Chr{U32.add(48, U32.mod(n, 10))}, acc}
  unstep(n, acc, U32.show.go(f, U32.div(n, 10), s), recur(prefix), cancel)

def finish(done: Bool, +f: Nat, +n: U32, +acc: String, +seed: Prefix(acc), eq: {U32.is_zero(n) == done : Bool},
    recur: Prefix(SCon{Chr{U32.add(48, U32.mod(n, 10))}, acc}) ->
      Proven(U32.show.go(f, U32.div(n, 10), SCon{Chr{U32.add(48, U32.mod(n, 10))}, acc}), U32.read.go(SCon{Chr{U32.add(48, U32.mod(n, 10))}, acc}, U32.div(n, 10)))) ->
    Proven(U32.show.fin(f, acc, n, done), U32.read.go(acc, n)):
  match done:
    case True{}:
      stopped(n, acc, zero.test(n, eq), seed)
    case False{}:
      finish.push(f, n, acc, info(n, acc, L.u32_divmod_nat(n, 10, {==})), recur)

def go(f: Nat, +n: U32, +acc: String, seed: Prefix(acc), bound: {Dec.divide(f, n) == 0 : U32}) ->
    Proven(U32.show.go(f, n, acc), U32.read.go(acc, n)):
  match f:
    case 0n:
      stopped(n, acc, bound, seed)
    case 1n+ +k:
      finish(U32.is_zero(n), k, n, acc, seed, {==},
        next => go(k, U32.div(n, 10), SCon{Chr{U32.add(48, U32.mod(n, 10))}, acc}, next, bound))

def shown.succ(+n: U32, bound: {Dec.divide(10n, n) == 0 : U32}, facts: Digit(U32.mod(n, 10), SNil{}), nz: {U32.is_zero(n) == False{} : Bool}) ->
    Proven(U32.show.if(n, False{}), Some{n}):
  (cancel, prefix) = facts
  +s : String = SCon{Chr{U32.add(48, U32.mod(n, 10))}, SNil{}}
  %Equal.sym(Bool, U32.is_zero(n), False{}, nz) : Proven(U32.show.fin(9n, SNil{}, n, _), Some{n})
  unstep(n, SNil{}, U32.show.go(9n, U32.div(n, 10), s), go(9n, U32.div(n, 10), s, prefix, bound), cancel)

def show.if(zero: Bool, +n: U32, eq: {U32.is_zero(n) == zero : Bool}) -> Proven(U32.show.if(n, zero), Some{n}):
  match zero:
    case True{}:
      %Equal.sym(U32, n, 0, zero.test(n, eq)) : Proven("0", Some{_})
      (({==}, {==}), {==})
    case False{}:
      shown.succ(n, divided(n), info(n, SNil{}, L.u32_divmod_nat(n, 10, {==})), eq)

def exact(+s: String, +n: U32, proof: Proven(s, Some{n})) -> {X.ent("#" ++ s) == X.ent.char(Some{n}) : Maybe<&2, U32>}:
  ((prefix, direct), read) = proof
  Equal.trans(Maybe<&2, U32>, X.ent("#" ++ s), X.ent.char(U32.read(s)), X.ent.char(Some{n}), prefix,
    Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, X.ent.char, U32.read(s), Some{n},
      Equal.trans(Maybe<&2, U32>, U32.read(s), U32.read.go(s, 0), Some{n}, direct, read)))

def ent(+n: U32) -> {X.ent("#" ++ U32.show(n)) == X.ent.char(Some{n}) : Maybe<&2, U32>}:
  exact(U32.show(n), n, show.if(U32.is_zero(n), n, {==}))

