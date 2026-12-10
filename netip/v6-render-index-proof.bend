import Base
import ./netip.bend as Netip
import ./show-v6-decode-proof.bend as D
import ../bits/field-proof.bend as F
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def put(+g: U32, inside: Bool, start: Bool, bare: Bool) -> String:
  match inside:
    case True{}:
      Bool.pick(String, start, "::", "")
    case False{}:
      Bool.pick(String, bare, "", ":") ++ Netip.hex.group(g)

def field(+g: U32, +i: Nat, +s: Nat, +e: Nat) -> String:
  put(g, Bool.and(Nat.is_ge(i, s), Nat.is_lt(i, e)), Nat.is_eq(i, s), Bool.or(Nat.is_eq(i, 0n), Nat.is_eq(i, e)))

def render(xs: List<&2, U32>, +i: Nat, +s: Nat, +e: Nat) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{x, t}:
      field(x, i, s, e) ++ render(t, 1n+i, s, e)

def put.word(+g: U32, +i: U32, +s: U32, +e: U32, b: Bool) ->
  {Netip.v6.field.if(b, g, i, s, e) == put(g, b, U32.is_eq(i, s), Bool.or(U32.is_zero(i), U32.is_eq(i, e))) : String}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def cmp.nat(+a: U32, +b: U32, +x: Nat, +y: Nat, ex: {U32.to_nat(a) == x : Nat}, ey: {U32.to_nat(b) == y : Nat}) ->
  {U32.cmp(a, b) == Nat.cmp(x, y) : Cmp}:
  %ex : {U32.cmp(a, b) == Nat.cmp(_, y) : Cmp}
  %ey : {U32.cmp(a, b) == Nat.cmp(U32.to_nat(a), _) : Cmp}
  L.u32_cmp_nat(a, b)

def field.model(+g: U32, +wi: U32, +ws: U32, +wl: U32, +i: Nat, +s: Nat, +e: Nat,
  +ei: {U32.to_nat(wi) == i : Nat}, +es: {U32.to_nat(ws) == s : Nat}, +ee: {U32.to_nat(U32.add(ws, wl)) == e : Nat}) ->
  {Netip.v6.field(g, wi, ws, wl) == field(g, i, s, e) : String}:
  +we = U32.add(ws, wl)
  +inside = Bool.and(U32.is_ge(wi, ws), U32.is_lt(wi, we))
  +loc = U32.is_eq(wi, ws)
  +bare = Bool.or(U32.is_zero(wi), U32.is_eq(wi, we))
  +he = cmp.nat(wi, we, i, e, ei, ee)
  +hs = cmp.nat(wi, ws, i, s, ei, es)
  +hz = cmp.nat(wi, 0, i, 0n, ei, {==})
  %Equal.sym(String, Netip.v6.field.if(inside, g, wi, ws, we), put(g, inside, loc, bare), put.word(g, wi, ws, we, inside)) : {_ == field(g, i, s, e) : String}
  %Equal.sym(Cmp, U32.cmp(wi, ws), Nat.cmp(i, s), hs) :
    {put(g, Bool.and(Cmp.is_ge(_), U32.is_lt(wi, we)), Cmp.is_eq(_), bare) == field(g, i, s, e) : String}
  %Equal.sym(Cmp, U32.cmp(wi, we), Nat.cmp(i, e), he) :
    {put(g, Bool.and(Nat.is_ge(i, s), Cmp.is_lt(_)), Nat.is_eq(i, s), Bool.or(U32.is_zero(wi), Cmp.is_eq(_))) == field(g, i, s, e) : String}
  %Equal.sym(Cmp, U32.cmp(wi, 0), Nat.cmp(i, 0n), hz) :
    {put(g, Bool.and(Nat.is_ge(i, s), Nat.is_lt(i, e)), Nat.is_eq(i, s), Bool.or(Cmp.is_eq(_), Nat.is_eq(i, e))) == field(g, i, s, e) : String}
  {==}

def lim.small(+i: Nat, h: N.le(i, 8n)) -> N.lt(i, L.pow2(32n)):
  N.lt_of_le_of_lt(i, L.pow2(3n), L.pow2(32n), h, F.pow2_lt(3n, 32n, {==}))

def room.cursor(+i: Nat, +k: Nat, h: N.le(Nat.add(i, k), 8n)) -> N.le(i, 8n):
  N.le_trans(i, Nat.add(i, k), 8n, N.le_add_right(i, k), h)

def room.next(+i: Nat, +k: Nat, h: N.le(Nat.add(i, 1n+k), 8n)) -> N.le(Nat.add(1n+i, k), 8n):
  %N.add_succ(i, k) : N.le(_, 8n)
  h

def render.step(+x: U32, +xs: List<&2, U32>, +i: Nat, +s: Nat, +e: Nat, +ws: U32, +wl: U32,
  head: {Netip.v6.field(x, U32.from_nat(i), ws, wl) == field(x, i, s, e) : String},
  tail: {Netip.v6.render(xs, U32.from_nat(1n+i), ws, wl) == render(xs, 1n+i, s, e) : String}) ->
  {Netip.v6.render(x <> xs, U32.from_nat(i), ws, wl) == render(x <> xs, i, s, e) : String}:
  %Equal.sym(U32, U32.add(U32.from_nat(i), 1), U32.from_nat(1n+i), L.u32_add_one(U32.from_nat(i))) :
    {Netip.v6.field(x, U32.from_nat(i), ws, wl) ++ Netip.v6.render(xs, _, ws, wl) == render(x <> xs, i, s, e) : String}
  %Equal.sym(String, Netip.v6.field(x, U32.from_nat(i), ws, wl), field(x, i, s, e), head) :
    {_ ++ Netip.v6.render(xs, U32.from_nat(1n+i), ws, wl) == render(x <> xs, i, s, e) : String}
  Equal.cong(String, String, t => field(x, i, s, e) ++ t, Netip.v6.render(xs, U32.from_nat(1n+i), ws, wl), render(xs, 1n+i, s, e), tail)

def render.model(+xs: List<&2, U32>, +i: Nat, +s: Nat, +e: Nat, +ws: U32, +wl: U32, +es: {U32.to_nat(ws) == s : Nat},
  +ee: {U32.to_nat(U32.add(ws, wl)) == e : Nat}, +room: N.le(Nat.add(i, D.len(xs)), 8n)) ->
  {Netip.v6.render(xs, U32.from_nat(i), ws, wl) == render(xs, i, s, e) : String}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +ei = L.u32_to_from_nat(i, lim.small(i, room.cursor(i, 1n+D.len(t), room)))
      render.step(x, t, i, s, e, ws, wl, field.model(x, U32.from_nat(i), ws, wl, i, s, e, ei, es, ee),
        render.model(t, 1n+i, s, e, ws, wl, es, ee, room.next(i, D.len(t), room)))
