import Base
import ./regex.bend as R
import ./dfa-cache-trace-proof.bend as Trace
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Cursor is Data:
  At{suffix: String, prev: U32}

def step(at: Cursor, +wb: Bool) -> Cursor:
  match at:
    case At{SNil{}, kind}:
      At{SNil{}, kind}
    case At{SCon{Chr{+x}, t}, _}:
      At{t, R.dk.of(wb, x)}

def at(k: Nat, +cur: Cursor, +wb: Bool) -> Cursor:
  match k:
    case 0n:
      cur
    case 1n+j:
      at(j, step(cur, wb), wb)

def compose(a: Nat, +b: Nat, +cur: Cursor, +wb: Bool) ->
    {at(Nat.add(a, b), cur, wb) == at(b, at(a, cur, wb), wb) : Cursor}:
  match a:
    case 0n:
      {==}
    case 1n+j:
      compose(j, b, step(cur, wb), wb)

def one(+k: Nat, +cur: Cursor, +wb: Bool) -> {at(1n+k, cur, wb) == step(at(k, cur, wb), wb) : Cursor}:
  %N.add_comm(k, 1n) : {at(_, cur, wb) == step(at(k, cur, wb), wb) : Cursor}
  compose(k, 1n, cur, wb)

def resume(at: Cursor, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Bool:
  match at:
    case At{s, kind}:
      Trace.trace(s, R.dk.key(kind, Nil{}), prog, fuel, wb)

# Advancing the physical U32 index and the abstract input cursor agree.
def advance(+i: U32, +whole: Cursor, +s: String, +c: U32, +kind: U32, +wb: Bool,
    fit: N.lt(1n+U32.to_nat(i), L.pow2(32n)), suffix: {at(U32.to_nat(i), whole, wb) == At{SCon{Chr{c}, s}, kind} : Cursor}) ->
    {at(U32.to_nat((i + 1 : U32)), whole, wb) == At{s, R.dk.of(wb, c)} : Cursor}:
  %Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+U32.to_nat(i), Packed.add_one_nat(i, fit)) : {at(_, whole, wb) == At{s, R.dk.of(wb, c)} : Cursor}
  %Equal.sym(Cursor, at(1n+U32.to_nat(i), whole, wb), step(at(U32.to_nat(i), whole, wb), wb), one(U32.to_nat(i), whole, wb)) :
    {_ == At{s, R.dk.of(wb, c)} : Cursor}
  Equal.cong(Cursor, Cursor, cur => step(cur, wb), at(U32.to_nat(i), whole, wb), At{SCon{Chr{c}, s}, kind}, suffix)

def advance.fit(+i: U32, +s: String, +limit: Nat, fit: N.lt(1n+Nat.add(String.length(s), U32.to_nat(i)), limit)) ->
    N.lt(1n+U32.to_nat(i), limit):
  +n = U32.to_nat(i)
  N.lt_of_le_of_lt(1n+n, 1n+Nat.add(String.length(s), n), limit,
    N.succ_le_succ(n, Nat.add(String.length(s), n), Packed.le_add_left(n, String.length(s))), fit)

def tail.fit(+i: U32, +s: String, +limit: Nat, +le: N.le(limit, L.pow2(32n)),
    +fit: N.lt(1n+Nat.add(String.length(s), U32.to_nat(i)), limit)) ->
    N.lt(Nat.add(String.length(s), U32.to_nat((i + 1 : U32))), limit):
  +n = U32.to_nat(i)
  +inside = advance.fit(i, s, limit, fit)
  %Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+n, Packed.add_one_nat(i, N.lt_of_lt_of_le(1n+n, limit, L.pow2(32n), inside, le))) :
    N.lt(Nat.add(String.length(s), _), limit)
  %Equal.sym(Nat, Nat.add(String.length(s), 1n+n), 1n+Nat.add(String.length(s), n), N.add_succ(String.length(s), n)) :
    N.lt(_, limit)
  fit

def suffix(cur: Cursor) -> String:
  At{s, _} = cur
  s

def empty(k: Nat, +kind: U32, +wb: Bool) -> {at(k, At{SNil{}, kind}, wb) == At{SNil{}, kind} : Cursor}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      empty(j, kind, wb)

def drop(k: Nat, +s: String, +kind: U32, +wb: Bool) ->
    {suffix(at(k, At{s, kind}, wb)) == R.str.drop(k, s) : String}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      match s:
        case SNil{}:
          Equal.cong(Cursor, String, suffix, at(j, At{SNil{}, kind}, wb), At{SNil{}, kind}, empty(j, kind, wb))
        case SCon{Chr{+x}, +t}:
          drop(j, t, R.dk.of(wb, x), wb)

def kind(cur: Cursor) -> U32:
  At{_, k} = cur
  k

def prev.kind(+wb: Bool, prev: Maybe<&2, Char>) -> U32:
  match prev:
    case None{}:
      0
    case Some{Chr{x}}:
      R.dk.of(wb, x)

def previous(k: Nat, +s: String, +prior: U32, +wb: Bool, h: N.le(1n+k, String.length(s))) ->
    {kind(at(1n+k, At{s, prior}, wb)) == prev.kind(wb, String.get(s, k)) : U32}:
  match k:
    case 0n:
      match s:
        case SNil{}:
          Empty.absurd({prior == 0 : U32}, N.internal_false_ne_true(h))
        case SCon{Chr{_}, _}:
          {==}
    case 1n+j:
      match s:
        case SNil{}:
          Empty.absurd({kind(at(2n+j, At{SNil{}, prior}, wb)) == prev.kind(wb, String.get(SNil{}, 1n+j)) : U32},
            N.internal_false_ne_true(h))
        case SCon{Chr{+x}, +t}:
          previous(j, t, R.dk.of(wb, x), wb, h)

def previous.index(k: Nat, +s: String, +p: U32, +wb: Bool,
    eq: {U32.to_nat(p) == k : Nat}, h: N.le(k, String.length(s))) ->
    {kind(at(k, At{s, 0}, wb)) == prev.kind(wb, R.str.prev.if(U32.is_eq(p, 0), p, s)) : U32}:
  match k:
    case 0n:
      %Equal.sym(Bool, U32.is_eq(p, 0), Nat.is_eq(U32.to_nat(p), 0n), L.u32_is_eq_nat(p, 0)) :
        {0 == prev.kind(wb, R.str.prev.if(_, p, s)) : U32}
      %Equal.sym(Nat, U32.to_nat(p), 0n, eq) :
        {0 == prev.kind(wb, R.str.prev.if(Nat.is_eq(_, 0n), p, s)) : U32}
      {==}
    case 1n+ +j:
      %Equal.sym(Bool, U32.is_eq(p, 0), Nat.is_eq(U32.to_nat(p), 0n), L.u32_is_eq_nat(p, 0)) :
        {kind(at(1n+j, At{s, 0}, wb)) == prev.kind(wb, R.str.prev.if(_, p, s)) : U32}
      +at0 = Equal.sym(Nat, U32.to_nat(p), 1n+j, eq)
      %at0 : {kind(at(1n+j, At{s, 0}, wb)) == prev.kind(wb, R.str.prev.if(Nat.is_eq(_, 0n), p, s)) : U32}
      sub = L.u32_sub_nat(p, 1, (%at0 : N.le(1n, _); N.zero_le(j)))
      %Equal.sym(Nat, U32.to_nat(U32.sub(p, 1)), Nat.sub(U32.to_nat(p), 1n), sub) :
        {kind(at(1n+j, At{s, 0}, wb)) == prev.kind(wb, String.get(s, _)) : U32}
      %at0 : {kind(at(1n+j, At{s, 0}, wb)) == prev.kind(wb, String.get(s, Nat.sub(_, 1n))) : U32}
      %Equal.sym(Nat, Nat.sub(j, 0n), j, N.sub_zero(j)) :
        {kind(at(1n+j, At{s, 0}, wb)) == prev.kind(wb, String.get(s, _)) : U32}
      previous(j, s, 0, wb, h)

def previous.word(+s: String, +p: U32, +wb: Bool, h: N.le(U32.to_nat(p), String.length(s))) ->
    {kind(at(U32.to_nat(p), At{s, 0}, wb)) == prev.kind(wb, R.str.prev.if(U32.is_eq(p, 0), p, s)) : U32}:
  previous.index(U32.to_nat(p), s, p, wb, {==}, h)

def advance.length(+s: String, +i: U32, fit: N.lt(1n+U32.to_nat(i), L.pow2(32n))) ->
    {Nat.add(String.length(s), U32.to_nat((i + 1 : U32))) == 1n+Nat.add(String.length(s), U32.to_nat(i)) : Nat}:
  %Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+U32.to_nat(i), Packed.add_one_nat(i, fit)) :
    {Nat.add(String.length(s), _) == 1n+Nat.add(String.length(s), U32.to_nat(i)) : Nat}
  N.add_succ(String.length(s), U32.to_nat(i))

def split(+c: Cursor, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) ->
    {Trace.trace(suffix(c), R.dk.key(kind(c), Nil{}), prog, fuel, wb) == resume(c, prog, fuel, wb) : Bool}:
  match c:
    case At{_, _}:
      {==}
