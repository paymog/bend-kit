import Base
import ./pure.bend as Jwt
import ./LAWS.bend as Laws
import ../lemmas/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool
import bend-mathlib@0.8.0.0/string.bend as MStr

def false_only(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def impossible_false(e: {False{} == True{} : Bool}) -> Empty:
  %e : false_only(_)
  Unit{}

def false_elim(-T: Type, e: {False{} == True{} : Bool}) -> T:
  Empty.absurd(T, impossible_false(e))

# ---- exp, nbf and iat compare without U32 wrap

def and_lt_sub(+a: Nat, +b: Nat, +c: Nat) -> {Bool.and(Nat.is_lt(a, c), Nat.is_lt(b, Nat.sub(c, a))) == Nat.is_lt(Nat.add(a, b), c) : Bool}:
  match a b c:
    case 0n 0n 0n:
      {==}
    case 0n 1n+p 0n:
      {==}
    case 0n +b 1n+q:
      {==}
    case 1n+p +b 0n:
      {==}
    case 1n+p +b 1n+q:
      and_lt_sub(p, b, q)

def and_lt_wrap(c: Bool, +now: Nat, +t: Nat, +lw: Nat, -s: Nat,
  +hc: {Nat.is_lt(now, t) == c : Bool},
  hs: MNat.le(now, t) -> {s == Nat.sub(t, now) : Nat}
) -> {Bool.and(c, Nat.is_lt(lw, s)) == Nat.is_lt(Nat.add(now, lw), t) : Bool}:
  match c:
    case True{}:
      %Equal.sym(Nat, s, Nat.sub(t, now), hs(MNat.le_of_lt(now, t, hc))) :
        {Bool.and(True{}, Nat.is_lt(lw, _)) == Nat.is_lt(Nat.add(now, lw), t) : Bool}
      %hc : {Bool.and(_, Nat.is_lt(lw, Nat.sub(t, now))) == Nat.is_lt(Nat.add(now, lw), t) : Bool}
      and_lt_sub(now, lw, t)
    case False{}:
      %and_lt_sub(now, lw, t) : {Bool.and(False{}, Nat.is_lt(lw, s)) == _ : Bool}
      %Equal.sym(Bool, Nat.is_lt(now, t), False{}, hc) :
        {Bool.and(False{}, Nat.is_lt(lw, s)) == Bool.and(_, Nat.is_lt(lw, Nat.sub(t, now))) : Bool}
      {==}

def late_nat(+now: U32, +t: U32, +lw: U32) ->
    {Jwt.late(now, lw, Some{t}) == Nat.is_le(Nat.add(U32.to_nat(t), U32.to_nat(lw)), U32.to_nat(now)) : Bool}:
  %MNat.add_comm(U32.to_nat(lw), U32.to_nat(t)) :
    {Jwt.late(now, lw, Some{t}) == Nat.is_le(_, U32.to_nat(now)) : Bool}
  Lemmas.u32_fits_nat(now, lw, t)

def early_nat(+now: U32, +t: U32, +lw: U32) ->
    {Jwt.early(now, lw, Some{t}) == Nat.is_lt(Nat.add(U32.to_nat(now), U32.to_nat(lw)), U32.to_nat(t)) : Bool}:
  %Equal.sym(Bool, U32.is_lt(now, t), Nat.is_lt(U32.to_nat(now), U32.to_nat(t)), Lemmas.u32_is_lt_nat(now, t)) :
    {Bool.and(_, U32.is_lt(lw, U32.sub(t, now))) == Nat.is_lt(Nat.add(U32.to_nat(now), U32.to_nat(lw)), U32.to_nat(t)) : Bool}
  %Equal.sym(Bool, U32.is_lt(lw, U32.sub(t, now)), Nat.is_lt(U32.to_nat(lw), U32.to_nat(U32.sub(t, now))), Lemmas.u32_is_lt_nat(lw, U32.sub(t, now))) :
    {Bool.and(Nat.is_lt(U32.to_nat(now), U32.to_nat(t)), _) == Nat.is_lt(Nat.add(U32.to_nat(now), U32.to_nat(lw)), U32.to_nat(t)) : Bool}
  and_lt_wrap(Nat.is_lt(U32.to_nat(now), U32.to_nat(t)), U32.to_nat(now), U32.to_nat(t), U32.to_nat(lw), U32.to_nat(U32.sub(t, now)), {==}, h => Lemmas.u32_sub_nat(t, now, h))

# ---- a do step passes when its value passes and the rest passes on that value

def bind.done(-A: Type, r: Result<&1, &1, Jwt.Err, A>, -d: A, -K: A -> Result<&1, &1, Jwt.Err, Unit>) ->
    {Laws.done(Result.bind(&1, &1, Jwt.Err, A, Unit, r, K)) ==
      Bool.and(Result.is_done(&1, &1, Jwt.Err, A, r), Laws.done(K(Result.default(&1, &1, Jwt.Err, A, r, d)))) : Bool}:
  match r:
    case Fail{e}:
      {==}
    case Done{x}:
      {==}

def tw(m: Maybe<&2, Jwt.Lit>) -> Bool:
  Result.is_done(&1, &1, Jwt.Err, Maybe<&2, U32>, Jwt.when(m))

def vw(m: Maybe<&2, Jwt.Lit>) -> Maybe<&2, U32>:
  Result.default(&1, &1, Jwt.Err, Maybe<&2, U32>, Jwt.when(m), None{})

def tt(m: Maybe<&2, Jwt.Lit>) -> Bool:
  Result.is_done(&1, &1, Jwt.Err, Maybe<&2, String>, Jwt.text(m))

def vt(m: Maybe<&2, Jwt.Lit>) -> Maybe<&2, String>:
  Result.default(&1, &1, Jwt.Err, Maybe<&2, String>, Jwt.text(m), None{})

def ta(m: Maybe<&2, Jwt.Lit>) -> Bool:
  Result.is_done(&1, &1, Jwt.Err, Maybe<&2, List<&2, String>>, Jwt.auds(m))

def va(m: Maybe<&2, Jwt.Lit>) -> Maybe<&2, List<&2, String>>:
  Result.default(&1, &1, Jwt.Err, Maybe<&2, List<&2, String>>, Jwt.auds(m), None{})

# ---- each claim: its type check then its value check is the spec's test of it

def exp.lem(+now: U32, +lw: U32, m: Maybe<&2, Jwt.Lit>) ->
    {Laws.exp.ok(U32.to_nat(now), U32.to_nat(lw), m) == Bool.and(tw(m), Bool.not(Jwt.late(now, lw, vw(m)))) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Jwt.LNum{Some{+t}}}:
      +n = U32.to_nat(now)
      +s = Nat.add(U32.to_nat(t), U32.to_nat(lw))
      %Equal.sym(Bool, Jwt.late(now, lw, Some{t}), Nat.is_le(s, n), late_nat(now, t, lw)) :
        {Nat.is_lt(n, s) == Bool.not(_) : Bool}
      Equal.sym(Bool, Bool.not(Nat.is_le(s, n)), Nat.is_lt(n, s), MNat.not_is_le(s, n))
    case Some{Jwt.LNum{None{}}}:
      {==}
    case Some{Jwt.LStr{x}}:
      {==}
    case Some{Jwt.LStrs{x}}:
      {==}
    case Some{Jwt.LOther{}}:
      {==}

def since.lem(+now: U32, +lw: U32, m: Maybe<&2, Jwt.Lit>) ->
    {Laws.since.ok(U32.to_nat(now), U32.to_nat(lw), m) == Bool.and(tw(m), Bool.not(Jwt.early(now, lw, vw(m)))) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Jwt.LNum{Some{+t}}}:
      +s = Nat.add(U32.to_nat(now), U32.to_nat(lw))
      +k = U32.to_nat(t)
      %Equal.sym(Bool, Jwt.early(now, lw, Some{t}), Nat.is_lt(s, k), early_nat(now, t, lw)) :
        {Nat.is_le(k, s) == Bool.not(_) : Bool}
      Equal.sym(Bool, Bool.not(Nat.is_lt(s, k)), Nat.is_le(k, s), MNat.not_is_lt(s, k))
    case Some{Jwt.LNum{None{}}}:
      {==}
    case Some{Jwt.LStr{x}}:
      {==}
    case Some{Jwt.LStrs{x}}:
      {==}
    case Some{Jwt.LOther{}}:
      {==}

def iss.lem(+wi: Maybe<&2, String>, m: Maybe<&2, Jwt.Lit>) ->
    {Laws.iss.ok(wi, m) == Bool.and(tt(m), Bool.not(Jwt.iss.bad(wi, vt(m)))) : Bool}:
  match wi m:
    case None{} None{}:
      {==}
    case None{} Some{Jwt.LStr{s}}:
      {==}
    case None{} Some{Jwt.LNum{x}}:
      {==}
    case None{} Some{Jwt.LStrs{x}}:
      {==}
    case None{} Some{Jwt.LOther{}}:
      {==}
    case Some{w} None{}:
      {==}
    case Some{+w} Some{Jwt.LStr{+s}}:
      Equal.sym(Bool, Bool.not(Bool.not(String.eq(Jwt.octets(w), s))), String.eq(Jwt.octets(w), s), MBool.not_not(String.eq(Jwt.octets(w), s)))
    case Some{w} Some{Jwt.LNum{x}}:
      {==}
    case Some{w} Some{Jwt.LStrs{x}}:
      {==}
    case Some{w} Some{Jwt.LOther{}}:
      {==}

def aud.lem(+wa: Maybe<&2, String>, m: Maybe<&2, Jwt.Lit>) ->
    {Laws.aud.ok(wa, m) == Bool.and(ta(m), Bool.not(Jwt.aud.bad(wa, va(m)))) : Bool}:
  match wa m:
    case None{} None{}:
      {==}
    case None{} Some{Jwt.LStr{s}}:
      {==}
    case None{} Some{Jwt.LStrs{Some{xs}}}:
      {==}
    case None{} Some{Jwt.LStrs{None{}}}:
      {==}
    case None{} Some{Jwt.LNum{x}}:
      {==}
    case None{} Some{Jwt.LOther{}}:
      {==}
    case Some{w} None{}:
      {==}
    case Some{+w} Some{Jwt.LStr{+s}}:
      +q = String.eq(s, Jwt.octets(w))
      %Equal.sym(Bool, Bool.or(q, False{}), q, MBool.or_false(q)) : {q == Bool.not(Bool.not(_)) : Bool}
      Equal.sym(Bool, Bool.not(Bool.not(q)), q, MBool.not_not(q))
    case Some{+w} Some{Jwt.LStrs{Some{+xs}}}:
      +q = Jwt.aud.has(xs, Jwt.octets(w))
      Equal.sym(Bool, Bool.not(Bool.not(q)), q, MBool.not_not(q))
    case Some{w} Some{Jwt.LStrs{None{}}}:
      {==}
    case Some{w} Some{Jwt.LNum{x}}:
      {==}
    case Some{w} Some{Jwt.LOther{}}:
      {==}

# ---- the claim chain: all type checks, then all value checks

def verdict(b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool) ->
    {Laws.done(Jwt.claims.verdict(b1, b2, b3, b4, b5)) ==
      Bool.and(Bool.not(b1), Bool.and(Bool.not(b2), Bool.and(Bool.not(b3), Bool.and(Bool.not(b4), Bool.not(b5))))) : Bool}:
  match b1:
    case True{}:
      {==}
    case False{}:
      match b2:
        case True{}:
          {==}
        case False{}:
          match b3:
            case True{}:
              {==}
            case False{}:
              match b4:
                case True{}:
                  {==}
                case False{}:
                  match b5:
                    case True{}:
                      {==}
                    case False{}:
                      {==}

def judged(+now: U32, +lw: U32, +wi: Maybe<&2, String>, +wa: Maybe<&2, String>, +exp: Maybe<&2, U32>, +nbf: Maybe<&2, U32>,
    +iat: Maybe<&2, U32>, +gi: Maybe<&2, String>, +ga: Maybe<&2, List<&2, String>>) -> Bool:
  Bool.and(Bool.not(Jwt.late(now, lw, exp)), Bool.and(Bool.not(Jwt.early(now, lw, nbf)), Bool.and(Bool.not(Jwt.early(now, lw, iat)),
    Bool.and(Bool.not(Jwt.iss.bad(wi, gi)), Bool.not(Jwt.aud.bad(wa, ga))))))

def aud.step(+now: U32, +lw: U32, +wi: Maybe<&2, String>, +wa: Maybe<&2, String>, +exp: Maybe<&2, U32>, +nbf: Maybe<&2, U32>,
    +iat: Maybe<&2, U32>, +gi: Maybe<&2, String>, +c: List<&2, Jwt.Field>) ->
    {Laws.done(Jwt.claims.aud(now, lw, wi, wa, exp, nbf, iat, gi, c)) ==
      Bool.and(ta(Jwt.field(c, "aud")), judged(now, lw, wi, wa, exp, nbf, iat, gi, va(Jwt.field(c, "aud")))) : Bool}:
  +m = Jwt.field(c, "aud")
  +v = va(m)
  %verdict(Jwt.late(now, lw, exp), Jwt.early(now, lw, nbf), Jwt.early(now, lw, iat), Jwt.iss.bad(wi, gi), Jwt.aud.bad(wa, v)) :
    {Laws.done(Jwt.claims.aud(now, lw, wi, wa, exp, nbf, iat, gi, c)) == Bool.and(ta(m), _) : Bool}
  bind.done(Maybe<&2, List<&2, String>>, Jwt.auds(m), None{},
    ga => Jwt.claims.verdict(Jwt.late(now, lw, exp), Jwt.early(now, lw, nbf), Jwt.early(now, lw, iat), Jwt.iss.bad(wi, gi), Jwt.aud.bad(wa, ga)))

def iss.step(+now: U32, +lw: U32, +wi: Maybe<&2, String>, +wa: Maybe<&2, String>, +exp: Maybe<&2, U32>, +nbf: Maybe<&2, U32>,
    +iat: Maybe<&2, U32>, +c: List<&2, Jwt.Field>) ->
    {Laws.done(Jwt.claims.iss(now, lw, wi, wa, exp, nbf, iat, c)) ==
      Bool.and(tt(Jwt.field(c, "iss")), Bool.and(ta(Jwt.field(c, "aud")),
        judged(now, lw, wi, wa, exp, nbf, iat, vt(Jwt.field(c, "iss")), va(Jwt.field(c, "aud"))))) : Bool}:
  +m = Jwt.field(c, "iss")
  +v = vt(m)
  %aud.step(now, lw, wi, wa, exp, nbf, iat, v, c) :
    {Laws.done(Jwt.claims.iss(now, lw, wi, wa, exp, nbf, iat, c)) == Bool.and(tt(m), _) : Bool}
  bind.done(Maybe<&2, String>, Jwt.text(m), None{}, gi => Jwt.claims.aud(now, lw, wi, wa, exp, nbf, iat, gi, c))

def iat.step(+now: U32, +lw: U32, +wi: Maybe<&2, String>, +wa: Maybe<&2, String>, +exp: Maybe<&2, U32>, +nbf: Maybe<&2, U32>,
    +c: List<&2, Jwt.Field>) ->
    {Laws.done(Jwt.claims.iat(now, lw, wi, wa, exp, nbf, c)) ==
      Bool.and(tw(Jwt.field(c, "iat")), Bool.and(tt(Jwt.field(c, "iss")), Bool.and(ta(Jwt.field(c, "aud")),
        judged(now, lw, wi, wa, exp, nbf, vw(Jwt.field(c, "iat")), vt(Jwt.field(c, "iss")), va(Jwt.field(c, "aud")))))) : Bool}:
  +m = Jwt.field(c, "iat")
  +v = vw(m)
  %iss.step(now, lw, wi, wa, exp, nbf, v, c) :
    {Laws.done(Jwt.claims.iat(now, lw, wi, wa, exp, nbf, c)) == Bool.and(tw(m), _) : Bool}
  bind.done(Maybe<&2, U32>, Jwt.when(m), None{}, iat => Jwt.claims.iss(now, lw, wi, wa, exp, nbf, iat, c))

def nbf.step(+now: U32, +lw: U32, +wi: Maybe<&2, String>, +wa: Maybe<&2, String>, +exp: Maybe<&2, U32>, +c: List<&2, Jwt.Field>) ->
    {Laws.done(Jwt.claims.nbf(now, lw, wi, wa, exp, c)) ==
      Bool.and(tw(Jwt.field(c, "nbf")), Bool.and(tw(Jwt.field(c, "iat")), Bool.and(tt(Jwt.field(c, "iss")), Bool.and(ta(Jwt.field(c, "aud")),
        judged(now, lw, wi, wa, exp, vw(Jwt.field(c, "nbf")), vw(Jwt.field(c, "iat")), vt(Jwt.field(c, "iss")), va(Jwt.field(c, "aud"))))))) : Bool}:
  +m = Jwt.field(c, "nbf")
  +v = vw(m)
  %iat.step(now, lw, wi, wa, exp, v, c) :
    {Laws.done(Jwt.claims.nbf(now, lw, wi, wa, exp, c)) == Bool.and(tw(m), _) : Bool}
  bind.done(Maybe<&2, U32>, Jwt.when(m), None{}, nbf => Jwt.claims.iat(now, lw, wi, wa, exp, nbf, c))

def z1(j1: Bool) -> {False{} == Bool.and(j1, False{}) : Bool}:
  match j1:
    case False{}:
      {==}
    case True{}:
      {==}

def z2(j1: Bool, j2: Bool) -> {False{} == Bool.and(j1, Bool.and(j2, False{})) : Bool}:
  match j1:
    case False{}:
      {==}
    case True{}:
      z1(j2)

def z3(j1: Bool, j2: Bool, j3: Bool) -> {False{} == Bool.and(j1, Bool.and(j2, Bool.and(j3, False{}))) : Bool}:
  match j1:
    case False{}:
      {==}
    case True{}:
      z2(j2, j3)

def z4(j1: Bool, j2: Bool, j3: Bool, j4: Bool) -> {False{} == Bool.and(j1, Bool.and(j2, Bool.and(j3, Bool.and(j4, False{})))) : Bool}:
  match j1:
    case False{}:
      {==}
    case True{}:
      z3(j2, j3, j4)

# All five type checks first, then the value checks, is each claim's type check beside its value check.
def regroup(t1: Bool, t2: Bool, t3: Bool, t4: Bool, t5: Bool, j1: Bool, j2: Bool, j3: Bool, j4: Bool, -j5: Bool) ->
    {Bool.and(t1, Bool.and(t2, Bool.and(t3, Bool.and(t4, Bool.and(t5, Bool.and(j1, Bool.and(j2, Bool.and(j3, Bool.and(j4, j5))))))))) ==
      Bool.and(Bool.and(t1, j1), Bool.and(Bool.and(t2, j2), Bool.and(Bool.and(t3, j3), Bool.and(Bool.and(t4, j4), Bool.and(t5, j5))))) : Bool}:
  match t1:
    case False{}:
      {==}
    case True{}:
      match t2:
        case False{}:
          z1(j1)
        case True{}:
          match t3:
            case False{}:
              z2(j1, j2)
            case True{}:
              match t4:
                case False{}:
                  z3(j1, j2, j3)
                case True{}:
                  match t5:
                    case False{}:
                      z4(j1, j2, j3, j4)
                    case True{}:
                      {==}

def chain(-a: Jwt.Alg, +now: U32, +lw: U32, +wi: Maybe<&2, String>, +wa: Maybe<&2, String>, +c: List<&2, Jwt.Field>) ->
    {Laws.done(Jwt.claims.check(Jwt.Policy{a, wi, wa, lw}, now, c)) ==
      Bool.and(tw(Jwt.field(c, "exp")), Bool.and(tw(Jwt.field(c, "nbf")), Bool.and(tw(Jwt.field(c, "iat")), Bool.and(tt(Jwt.field(c, "iss")),
        Bool.and(ta(Jwt.field(c, "aud")), judged(now, lw, wi, wa, vw(Jwt.field(c, "exp")), vw(Jwt.field(c, "nbf")), vw(Jwt.field(c, "iat")),
          vt(Jwt.field(c, "iss")), va(Jwt.field(c, "aud")))))))) : Bool}:
  +m = Jwt.field(c, "exp")
  +v = vw(m)
  %nbf.step(now, lw, wi, wa, v, c) :
    {Laws.done(Jwt.claims.check(Jwt.Policy{a, wi, wa, lw}, now, c)) == Bool.and(tw(m), _) : Bool}
  bind.done(Maybe<&2, U32>, Jwt.when(m), None{}, exp => Jwt.claims.nbf(now, lw, wi, wa, exp, c))

def claims.lem(+p: Jwt.Policy, +now: U32, +c: List<&2, Jwt.Field>) ->
    {Laws.done(Jwt.claims.check(p, now, c)) == Laws.claims.ok(p, now, c) : Bool}:
  match p:
    case Jwt.Policy{a, +wi, +wa, +lw}:
      +m1 = Jwt.field(c, "exp")
      +m2 = Jwt.field(c, "nbf")
      +m3 = Jwt.field(c, "iat")
      +m4 = Jwt.field(c, "iss")
      +m5 = Jwt.field(c, "aud")
      +n = U32.to_nat(now)
      +l = U32.to_nat(lw)
      +j1 = Bool.not(Jwt.late(now, lw, vw(m1)))
      +j2 = Bool.not(Jwt.early(now, lw, vw(m2)))
      +j3 = Bool.not(Jwt.early(now, lw, vw(m3)))
      +j4 = Bool.not(Jwt.iss.bad(wi, vt(m4)))
      +j5 = Bool.not(Jwt.aud.bad(wa, va(m5)))
      %Equal.sym(Bool, Laws.exp.ok(n, l, m1), Bool.and(tw(m1), j1), exp.lem(now, lw, m1)) :
        {Laws.done(Jwt.claims.check(Jwt.Policy{a, wi, wa, lw}, now, c)) == Bool.and(_, Bool.and(Laws.since.ok(n, l, m2),
          Bool.and(Laws.since.ok(n, l, m3), Bool.and(Laws.iss.ok(wi, m4), Laws.aud.ok(wa, m5))))) : Bool}
      %Equal.sym(Bool, Laws.since.ok(n, l, m2), Bool.and(tw(m2), j2), since.lem(now, lw, m2)) :
        {Laws.done(Jwt.claims.check(Jwt.Policy{a, wi, wa, lw}, now, c)) == Bool.and(Bool.and(tw(m1), j1), Bool.and(_,
          Bool.and(Laws.since.ok(n, l, m3), Bool.and(Laws.iss.ok(wi, m4), Laws.aud.ok(wa, m5))))) : Bool}
      %Equal.sym(Bool, Laws.since.ok(n, l, m3), Bool.and(tw(m3), j3), since.lem(now, lw, m3)) :
        {Laws.done(Jwt.claims.check(Jwt.Policy{a, wi, wa, lw}, now, c)) == Bool.and(Bool.and(tw(m1), j1), Bool.and(Bool.and(tw(m2), j2),
          Bool.and(_, Bool.and(Laws.iss.ok(wi, m4), Laws.aud.ok(wa, m5))))) : Bool}
      %Equal.sym(Bool, Laws.iss.ok(wi, m4), Bool.and(tt(m4), j4), iss.lem(wi, m4)) :
        {Laws.done(Jwt.claims.check(Jwt.Policy{a, wi, wa, lw}, now, c)) == Bool.and(Bool.and(tw(m1), j1), Bool.and(Bool.and(tw(m2), j2),
          Bool.and(Bool.and(tw(m3), j3), Bool.and(_, Laws.aud.ok(wa, m5))))) : Bool}
      %Equal.sym(Bool, Laws.aud.ok(wa, m5), Bool.and(ta(m5), j5), aud.lem(wa, m5)) :
        {Laws.done(Jwt.claims.check(Jwt.Policy{a, wi, wa, lw}, now, c)) == Bool.and(Bool.and(tw(m1), j1), Bool.and(Bool.and(tw(m2), j2),
          Bool.and(Bool.and(tw(m3), j3), Bool.and(Bool.and(tt(m4), j4), _)))) : Bool}
      Equal.trans(Bool, Laws.done(Jwt.claims.check(Jwt.Policy{a, wi, wa, lw}, now, c)),
        Bool.and(tw(m1), Bool.and(tw(m2), Bool.and(tw(m3), Bool.and(tt(m4), Bool.and(ta(m5), Bool.and(j1, Bool.and(j2, Bool.and(j3, Bool.and(j4, j5))))))))),
        Bool.and(Bool.and(tw(m1), j1), Bool.and(Bool.and(tw(m2), j2), Bool.and(Bool.and(tw(m3), j3), Bool.and(Bool.and(tt(m4), j4), Bool.and(ta(m5), j5))))),
        chain(a, now, lw, wi, wa, c),
        regroup(tw(m1), tw(m2), tw(m3), tt(m4), ta(m5), j1, j2, j3, j4, j5))

# ---- the header

def got2(q: Bool, +c: Bool) ->
    {Laws.done(Result.bind(&1, &1, Jwt.Err, Unit, Unit, Jwt.fail.if(Bool.not(q), Jwt.AlgMismatch{}), u => Jwt.fail.if(c, Jwt.Crit{}))) ==
      Bool.and(q, Bool.not(c)) : Bool}:
  match q:
    case True{}:
      match c:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      {==}

def head.lem(+a: Jwt.Alg, +h: List<&2, Jwt.Field>, m: Maybe<&2, Jwt.Lit>) ->
    {Laws.done(Jwt.head.got(a, h, m)) == Bool.and(Laws.alg.ok(Jwt.alg.name(a), m), Bool.not(Bool.or(Jwt.has(h, "crit"), Jwt.has(h, "b64")))) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Jwt.LStr{+s}}:
      got2(String.eq(s, Jwt.alg.name(a)), Bool.or(Jwt.has(h, "crit"), Jwt.has(h, "b64")))
    case Some{Jwt.LNum{x}}:
      {==}
    case Some{Jwt.LStrs{x}}:
      {==}
    case Some{Jwt.LOther{}}:
      {==}

# ---- inspect

def parts.lem(+p: Jwt.Policy, +now: U32, r: Result<&1, &1, Jwt.Err, Jwt.Parts>) ->
    {Laws.done(Jwt.inspect.parts(p, now, r)) == Laws.accepts(p, r, now) : Bool}:
  match r:
    case Fail{e}:
      {==}
    case Done{Jwt.Parts{+h, +f, v, input, sig}}:
      +a = Jwt.policy.alg(p)
      %head.lem(a, h, Jwt.field(h, "alg")) :
        {Laws.done(Jwt.inspect.parts(p, now, Done{Jwt.Parts{h, f, v, input, sig}})) == Bool.and(_, Laws.claims.ok(p, now, f)) : Bool}
      %claims.lem(p, now, f) :
        {Laws.done(Jwt.inspect.parts(p, now, Done{Jwt.Parts{h, f, v, input, sig}})) == Bool.and(Laws.done(Jwt.head.got(a, h, Jwt.field(h, "alg"))), _) : Bool}
      bind.done(Unit, Jwt.head.check(a, h), Unit{}, u => Jwt.claims.check(p, now, f))

def Laws.inspect_spec(p, tok, now):
  parts.lem(p, now, Jwt.parse(tok))

def alg.got(+want: String, m: Maybe<&2, Jwt.Lit>, h: {Laws.alg.ok(want, m) == True{} : Bool}) -> {Jwt.str(m) == Some{want} : Maybe<&2, String>}:
  match m:
    case None{}:
      false_elim({None{} == Some{want} : Maybe<&2, String>}, h)
    case Some{Jwt.LStr{+s}}:
      %MStr.eq_of_eq_true(s, want, h) : {Some{s} == Some{_} : Maybe<&2, String>}
      {==}
    case Some{Jwt.LNum{x}}:
      false_elim({None{} == Some{want} : Maybe<&2, String>}, h)
    case Some{Jwt.LStrs{x}}:
      false_elim({None{} == Some{want} : Maybe<&2, String>}, h)
    case Some{Jwt.LOther{}}:
      false_elim({None{} == Some{want} : Maybe<&2, String>}, h)

def accepted.alg(+p: Jwt.Policy, r: Result<&1, &1, Jwt.Err, Jwt.Parts>, +now: U32, h: {Laws.accepts(p, r, now) == True{} : Bool}) ->
    {Laws.header_alg(r) == Some{Jwt.alg.name(Jwt.policy.alg(p))} : Maybe<&2, String>}:
  match r:
    case Fail{e}:
      false_elim({None{} == Some{Jwt.alg.name(Jwt.policy.alg(p))} : Maybe<&2, String>}, h)
    case Done{Jwt.Parts{+hd, +f, v, input, sig}}:
      +name = Jwt.alg.name(Jwt.policy.alg(p))
      +m = Jwt.field(hd, "alg")
      +crit = Bool.not(Bool.or(Jwt.has(hd, "crit"), Jwt.has(hd, "b64")))
      alg.got(name, m, MBool.eq_true_of_and_left(Laws.alg.ok(name, m), crit,
        MBool.eq_true_of_and_left(Laws.head.ok(Jwt.policy.alg(p), hd), Laws.claims.ok(p, now, f), h)))

def Laws.alg_pinned(p, tok, now, ok):
  accepted.alg(p, Jwt.parse(tok), now,
    Equal.trans(Bool, Laws.accepts(p, Jwt.parse(tok), now), Laws.done(Jwt.inspect(p, tok, now)), True{},
      Equal.sym(Bool, Laws.done(Jwt.inspect(p, tok, now)), Laws.accepts(p, Jwt.parse(tok), now), Laws.inspect_spec(p, tok, now)),
      Equal.cong(Result<&1, &1, Jwt.Err, Unit>, Bool, r => Laws.done(r), Jwt.inspect(p, tok, now), Done{Unit{}}, ok)))
