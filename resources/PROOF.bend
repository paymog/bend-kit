import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./resources.bend as Res
import ./LAWS.bend as Laws

def Laws.reserve_admits(o, c, h, n, e):
  %Equal.sym(Bool, Nat.is_le(Nat.add(h, n), c), True{}, e) : {Laws.reserve.view(Res.reserve.go(_, o, c, h, n)) == (Res.Pool{o, c, Nat.add(h, n)}, Some{Laws.Held{o, n}}) : Res.Pool & Maybe<&2, Laws.Held>}
  {==}

def Laws.reserve_rejects(o, c, h, n, e):
  %Equal.sym(Bool, Nat.is_le(Nat.add(h, n), c), False{}, e) : {Laws.reserve.view(Res.reserve.go(_, o, c, h, n)) == (Res.Pool{o, c, h}, None{}) : Res.Pool & Maybe<&2, Laws.Held>}
  {==}

def reserve_bounded.go(b: Bool, -o: Nat, -c: Nat, -h: Nat, -n: Nat, eb: {Nat.is_le(Nat.add(h, n), c) == b : Bool}, e: MNat.le(h, c)) -> MNat.le(Res.reserved(Laws.reserve.pool(Res.reserve.go(b, o, c, h, n))), c):
  match b:
    case True{}:
      eb
    case False{}:
      e

def Laws.reserve_bounded(o, c, h, n, e):
  +c = c
  +h = h
  +n = n
  reserve_bounded.go(Nat.is_le(Nat.add(h, n), c), o, c, h, n, {==}, e)

def reserve_release.go(b: Bool, +o: Nat, +c: Nat, +h: Nat, +n: Nat) -> {Laws.round_trip(Res.reserve.go(b, o, c, h, n)) == Res.Pool{o, c, h} : Res.Pool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(o, o), True{}, MNat.is_eq_refl(o)) : {Laws.release.pool(Res.release.go(Bool.and(_, Nat.is_le(n, Nat.add(h, n))), o, c, Nat.add(h, n), o, n)) == Res.Pool{o, c, h} : Res.Pool}
      %Equal.sym(Bool, Nat.is_le(n, Nat.add(h, n)), True{}, MNat.le_add_left(n, h)) : {Laws.release.pool(Res.release.go(_, o, c, Nat.add(h, n), o, n)) == Res.Pool{o, c, h} : Res.Pool}
      %Equal.sym(Nat, Nat.sub(Nat.add(h, n), n), h, MNat.add_sub_cancel(h, n)) : {Res.Pool{o, c, _} == Res.Pool{o, c, h} : Res.Pool}
      {==}
    case False{}:
      {==}

def Laws.reserve_release(o, c, h, n):
  +c = c
  +h = h
  +n = n
  reserve_release.go(Nat.is_le(Nat.add(h, n), c), o, c, h, n)

def Laws.release_frees(o, c, h, n, e):
  %Equal.sym(Bool, Nat.is_eq(o, o), True{}, MNat.is_eq_refl(o)) : {Laws.release.view(Res.release.go(Bool.and(_, Nat.is_le(n, h)), o, c, h, o, n)) == (Res.Pool{o, c, Nat.sub(h, n)}, None{}) : Res.Pool & Maybe<&2, Laws.Held>}
  %Equal.sym(Bool, Nat.is_le(n, h), True{}, e) : {Laws.release.view(Res.release.go(_, o, c, h, o, n)) == (Res.Pool{o, c, Nat.sub(h, n)}, None{}) : Res.Pool & Maybe<&2, Laws.Held>}
  {==}

def Laws.release_foreign(o, c, h, q, n, e):
  %Equal.sym(Bool, Nat.is_eq(o, q), False{}, e) : {Laws.release.view(Res.release.go(Bool.and(_, Nat.is_le(n, h)), o, c, h, q, n)) == (Res.Pool{o, c, h}, Some{Laws.Held{q, n}}) : Res.Pool & Maybe<&2, Laws.Held>}
  {==}

def release_excess.go(b: Bool, -o: Nat, -c: Nat, -h: Nat, -q: Nat, -n: Nat) -> {Laws.release.view(Res.release.go(Bool.and(b, False{}), o, c, h, q, n)) == (Res.Pool{o, c, h}, Some{Laws.Held{q, n}}) : Res.Pool & Maybe<&2, Laws.Held>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.release_excess(o, c, h, q, n, e):
  +o = o
  +q = q
  %Equal.sym(Bool, Nat.is_le(n, h), False{}, e) : {Laws.release.view(Res.release.go(Bool.and(Nat.is_eq(o, q), _), o, c, h, q, n)) == (Res.Pool{o, c, h}, Some{Laws.Held{q, n}}) : Res.Pool & Maybe<&2, Laws.Held>}
  release_excess.go(Nat.is_eq(o, q), o, c, h, q, n)

def release_bounded.go(b: Bool, -o: Nat, +c: Nat, +h: Nat, -q: Nat, +n: Nat, e: MNat.le(h, c)) -> MNat.le(Res.reserved(Laws.release.pool(Res.release.go(b, o, c, h, q, n))), c):
  match b:
    case True{}:
      MNat.le_trans(Nat.sub(h, n), h, c, MNat.sub_le(h, n), e)
    case False{}:
      e

def Laws.release_bounded(o, c, h, q, n, e):
  +o = o
  +q = q
  +n = n
  +h = h
  release_bounded.go(Bool.and(Nat.is_eq(o, q), Nat.is_le(n, h)), o, c, h, q, n, e)

def Laws.split_parts(o, a, n, e):
  %Equal.sym(Bool, Nat.is_le(n, a), True{}, e) : {Laws.split.view(Res.split.go(_, o, a, n)) == [Laws.Held{o, n}, Laws.Held{o, Nat.sub(a, n)}] : List<&2, Laws.Held>}
  {==}

def split_total.go(b: Bool, -o: Nat, +a: Nat, +n: Nat, eb: {Nat.is_le(n, a) == b : Bool}) -> {Laws.total(Laws.split.view(Res.split.go(b, o, a, n))) == a : Nat}:
  match b:
    case True{}:
      %Equal.sym(Nat, Nat.add(Nat.sub(a, n), 0n), Nat.sub(a, n), MNat.add_zero(Nat.sub(a, n))) : {Nat.add(n, _) == a : Nat}
      MNat.add_sub_of_le(n, a, eb)
    case False{}:
      MNat.add_zero(a)

def split_total(o: Nat, +a: Nat, +n: Nat) -> {Laws.total(Laws.split.view(Res.split(Res.Grant{o, a}, n))) == a : Nat}:
  split_total.go(Nat.is_le(n, a), o, a, n, {==})

def Laws.combine_joins(o, a, b):
  %Equal.sym(Bool, Nat.is_eq(o, o), True{}, MNat.is_eq_refl(o)) : {Laws.combine.view(Res.combine.go(_, o, a, o, b)) == [Laws.Held{o, Nat.add(a, b)}] : List<&2, Laws.Held>}
  {==}

def Laws.combine_apart(o, a, q, b, e):
  %Equal.sym(Bool, Nat.is_eq(o, q), False{}, e) : {Laws.combine.view(Res.combine.go(_, o, a, q, b)) == [Laws.Held{o, a}, Laws.Held{q, b}] : List<&2, Laws.Held>}
  {==}

def combine_total.go(s: Bool, -o: Nat, +a: Nat, -q: Nat, +b: Nat) -> {Laws.total(Laws.combine.view(Res.combine.go(s, o, a, q, b))) == Nat.add(a, b) : Nat}:
  match s:
    case True{}:
      MNat.add_zero(Nat.add(a, b))
    case False{}:
      Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(b, 0n), b, MNat.add_zero(b))

def combine_total(+o: Nat, a: Nat, +q: Nat, b: Nat) -> {Laws.total(Laws.combine.view(Res.combine(Res.Grant{o, a}, Res.Grant{q, b}))) == Nat.add(a, b) : Nat}:
  combine_total.go(Nat.is_eq(o, q), o, a, q, b)

def Laws.grant_view_roundtrip(g):
  match g:
    case Res.Grant{o, n}:
      {==}

def total_append(xs: List<&2, Laws.Held>, +ys: List<&2, Laws.Held>) ->
    {Laws.total(List.append(&2, Laws.Held, xs, ys)) == Nat.add(Laws.total(xs), Laws.total(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Laws.Held{o, +n}, +t}:
      %Equal.sym(Nat, Laws.total(List.append(&2, Laws.Held, t, ys)), Nat.add(Laws.total(t), Laws.total(ys)), total_append(t, ys)) :
        {Nat.add(n, _) == Nat.add(Nat.add(n, Laws.total(t)), Laws.total(ys)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(n, Laws.total(t)), Laws.total(ys)), Nat.add(n, Nat.add(Laws.total(t), Laws.total(ys))), MNat.add_assoc(n, Laws.total(t), Laws.total(ys)))

def add_swap(+a: Nat, +b: Nat, +t: Nat) -> {Nat.add(a, Nat.add(b, t)) == Nat.add(b, Nat.add(a, t)) : Nat}:
  %MNat.add_assoc(a, b, t) : {_ == Nat.add(b, Nat.add(a, t)) : Nat}
  %Equal.sym(Nat, Nat.add(a, b), Nat.add(b, a), MNat.add_comm(a, b)) : {Nat.add(_, t) == Nat.add(b, Nat.add(a, t)) : Nat}
  MNat.add_assoc(b, a, t)

def total_insert(d: Nat, +o: Nat, +n: Nat, xs: List<&2, Laws.Held>) ->
    {Laws.total(Laws.insert(d, Laws.Held{o, n}, xs)) == Nat.add(n, Laws.total(xs)) : Nat}:
  match d xs:
    case 0n _:
      {==}
    case 1n+i Nil{}:
      {==}
    case 1n+i Con{Laws.Held{q, +m}, +t}:
      %Equal.sym(Nat, Laws.total(Laws.insert(i, Laws.Held{o, n}, t)), Nat.add(n, Laws.total(t)), total_insert(i, o, n, t)) :
        {Nat.add(m, _) == Nat.add(n, Nat.add(m, Laws.total(t))) : Nat}
      add_swap(m, n, Laws.total(t))

def take_accounts(fits: Bool, +o: Nat, +c: Nat, +h: Nat, +n: Nat, +xs: List<&2, Laws.Held>, e: {h == Laws.total(xs) : Nat}) ->
    Laws.accounts(Laws.update(Laws.reserve.view(Res.reserve.go(fits, o, c, h, n)), xs)):
  match fits:
    case False{}:
      e
    case True{}:
      %e : {Nat.add(h, n) == Nat.add(n, _) : Nat}
      MNat.add_comm(h, n)

def give_accounts(ok: Bool, +o: Nat, +c: Nat, +h: Nat, +q: Nat, +n: Nat, +xs: List<&2, Laws.Held>, e: {h == Nat.add(n, Laws.total(xs)) : Nat}) ->
    Laws.accounts(Laws.update(Laws.release.view(Res.release.go(ok, o, c, h, q, n)), xs)):
  match ok:
    case False{}:
      e
    case True{}:
      +t = Laws.total(xs)
      %Equal.sym(Nat, h, Nat.add(n, t), e) : {Nat.sub(_, n) == t : Nat}
      %Equal.sym(Nat, Nat.add(n, t), Nat.add(t, n), MNat.add_comm(n, t)) : {Nat.sub(_, n) == t : Nat}
      MNat.add_sub_cancel(t, n)

def cut_accounts(+p: Res.Pool, +o: Nat, +a: Nat, +n: Nat, +t: List<&2, Laws.Held>, e: {Res.reserved(p) == Nat.add(a, Laws.total(t)) : Nat}) ->
    Laws.accounts(Laws.step(Laws.Cut{n}, p, Con{Laws.Held{o, a}, t})):
  +cut = Laws.split.view(Res.split(Res.Grant{o, a}, n))
  %Equal.sym(Nat, Laws.total(List.append(&2, Laws.Held, cut, t)), Nat.add(Laws.total(cut), Laws.total(t)), total_append(cut, t)) :
    {Res.reserved(p) == _ : Nat}
  %Equal.sym(Nat, Laws.total(cut), a, split_total(o, a, n)) : {Res.reserved(p) == Nat.add(_, Laws.total(t)) : Nat}
  e

def join_accounts(+p: Res.Pool, +o: Nat, +a: Nat, +q: Nat, +b: Nat, +t: List<&2, Laws.Held>, e: {Res.reserved(p) == Nat.add(a, Nat.add(b, Laws.total(t))) : Nat}) ->
    Laws.accounts(Laws.step(Laws.Join{}, p, Con{Laws.Held{o, a}, Con{Laws.Held{q, b}, t}})):
  +joined = Laws.combine.view(Res.combine(Res.Grant{o, a}, Res.Grant{q, b}))
  %Equal.sym(Nat, Laws.total(List.append(&2, Laws.Held, joined, t)), Nat.add(Laws.total(joined), Laws.total(t)), total_append(joined, t)) :
    {Res.reserved(p) == _ : Nat}
  %Equal.sym(Nat, Laws.total(joined), Nat.add(a, b), combine_total(o, a, q, b)) : {Res.reserved(p) == Nat.add(_, Laws.total(t)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), Laws.total(t)), Nat.add(a, Nat.add(b, Laws.total(t))), MNat.add_assoc(a, b, Laws.total(t))) :
    {Res.reserved(p) == _ : Nat}
  e

def bury_accounts(+p: Res.Pool, +n: Nat, +o: Nat, +a: Nat, +t: List<&2, Laws.Held>, e: {Res.reserved(p) == Nat.add(a, Laws.total(t)) : Nat}) ->
    Laws.accounts(Laws.step(Laws.Bury{n}, p, Con{Laws.Held{o, a}, t})):
  %Equal.sym(Nat, Laws.total(Laws.insert(n, Laws.Held{o, a}, t)), Nat.add(a, Laws.total(t)), total_insert(n, o, a, t)) :
    {Res.reserved(p) == _ : Nat}
  e

def step_accounts(op: Laws.Op, +o: Nat, +c: Nat, +h: Nat, xs: List<&2, Laws.Held>, e: {h == Laws.total(xs) : Nat}) ->
    Laws.accounts(Laws.step(op, Res.Pool{o, c, h}, xs)):
  match op xs:
    case Laws.Take{+n} _:
      take_accounts(Nat.is_le(Nat.add(h, n), c), o, c, h, n, xs, e)
    case Laws.Give{} Nil{}:
      e
    case Laws.Give{} Con{Laws.Held{+q, +n}, t}:
      give_accounts(Bool.and(Nat.is_eq(o, q), Nat.is_le(n, h)), o, c, h, q, n, t, e)
    case Laws.Cut{n} Nil{}:
      e
    case Laws.Cut{n} Con{Laws.Held{q, a}, t}:
      cut_accounts(Res.Pool{o, c, h}, q, a, n, t, e)
    case Laws.Join{} Nil{}:
      e
    case Laws.Join{} Con{g, Nil{}}:
      e
    case Laws.Join{} Con{Laws.Held{q, a}, Con{Laws.Held{r, b}, t}}:
      join_accounts(Res.Pool{o, c, h}, q, a, r, b, t, e)
    case Laws.Bury{n} Nil{}:
      e
    case Laws.Bury{n} Con{Laws.Held{q, a}, t}:
      bury_accounts(Res.Pool{o, c, h}, n, q, a, t, e)

def step_from(op: Laws.Op, state: Laws.Trace, e: Laws.accounts(state)) -> Laws.accounts(Laws.next(op, state)):
  match state:
    case Laws.Trace{Res.Pool{o, c, h}, xs}:
      step_accounts(op, o, c, h, xs, e)

def run_accounts(ops: List<&2, Laws.Op>, +state: Laws.Trace, e: Laws.accounts(state)) -> Laws.accounts(Laws.run(ops, state)):
  match ops:
    case Nil{}:
      e
    case Con{+op, t}:
      run_accounts(t, Laws.next(op, state), step_from(op, state, e))

def Laws.trace_accounting(ops, o, c):
  run_accounts(ops, Laws.Trace{Res.new(o, c), Nil{}}, {==})
