import Base
import ./regex.bend as R
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-cursor-proof.bend as Cursor
import ./dfa-skip-proof.bend as Skip
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def at(k: Nat, +s: String, +kind: U32, +wb: Bool) ->
    {Cursor.at(k, Cursor.At{s, kind}, wb) == Cursor.At{R.str.drop(k, s), Skip.next.kind(k, s, kind, wb)} : Cursor.Cursor}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      match s:
        case SNil{}:
          Cursor.empty(j, kind, wb)
        case SCon{Chr{+x}, +t}:
          at(j, t, R.dk.of(wb, x), wb)

def kind.last(k: Nat, +s: String, +q: U32, +wb: Bool) ->
    {Skip.next.kind(k, s, R.dk.of(wb, q), wb) == R.dk.of(wb, Skip.last(k, s, q)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      match s:
        case SNil{}:
          {==}
        case SCon{Chr{+x}, +t}:
          kind.last(j, t, x, wb)

def kind(k: Nat, +s: String, +q: U32, +prior: U32, +wb: Bool, bound: N.le(k, String.length(s))) ->
    {Skip.next.kind(k, s, prior, wb) ==
      Bool.pick(U32, Bool.not(Nat.is_eq(k, 0n)), R.dk.of(wb, Skip.last(k, s, q)), prior) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      match s:
        case SNil{}:
          Empty.absurd({prior == R.dk.of(wb, q) : U32}, B.false_ne_true()(bound))
        case SCon{Chr{+x}, +t}:
          kind.last(j, t, x, wb)

def natural(+k: Nat, +nn: U32, +limit: Nat, le: N.le(limit, L.pow2(32n)), fit: N.lt(k, limit),
    eq: {nn == Packed.advance(k, 0) : U32}) -> {U32.to_nat(nn) == k : Nat}:
  %Equal.sym(U32, nn, Packed.advance(k, 0), eq) : {U32.to_nat(_) == k : Nat}
  Equal.trans(Nat, U32.to_nat(Packed.advance(k, 0)), Nat.add(k, U32.to_nat(0)), k,
    Packed.advance_nat(k, 0, limit, le,
      (%Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : N.lt(_, limit); fit)), N.add_zero(k))

def moved(+nn: U32, +k: Nat, nat.eq: {U32.to_nat(nn) == k : Nat}) ->
    {U32.is_ne(nn, 0) == Bool.not(Nat.is_eq(k, 0n)) : Bool}:
  %Equal.sym(Bool, U32.is_eq(nn, 0), Nat.is_eq(U32.to_nat(nn), 0n), L.u32_is_eq_nat(nn, 0)) :
    {Bool.not(_) == Bool.not(Nat.is_eq(k, 0n)) : Bool}
  %Equal.sym(Nat, U32.to_nat(nn), k, nat.eq) : {Bool.not(Nat.is_eq(_, 0n)) == Bool.not(Nat.is_eq(k, 0n)) : Bool}
  {==}

def Dest(+pass: R.Pass, +s: String, +prior: U32, +wb: Bool) -> Cursor.Cursor:
  +nn = R.Pass.n(pass)
  Cursor.At{R.str.drop(U32.to_nat(nn), s), Bool.pick(U32, U32.is_ne(nn, 0), R.dk.of(wb, R.Pass.prev(pass)), prior)}

def dest.at(+pass: R.Pass, +s: String, +q: U32, +prior: U32, +wb: Bool, +k: Nat,
    len: N.le(k, String.length(s)), +exact: {U32.to_nat(R.Pass.n(pass)) == k : Nat},
    prev: {R.Pass.prev(pass) == Skip.last(k, s, q) : U32}) ->
    {Cursor.at(k, Cursor.At{s, prior}, wb) == Dest(pass, s, prior, wb) : Cursor.Cursor}:
  +nn = R.Pass.n(pass)
  %Equal.sym(U32, R.Pass.prev(pass), Skip.last(k, s, q), prev) :
    {Cursor.at(k, Cursor.At{s, prior}, wb) ==
      Cursor.At{R.str.drop(U32.to_nat(nn), s), Bool.pick(U32, U32.is_ne(nn, 0), R.dk.of(wb, _), prior)} : Cursor.Cursor}
  %Equal.sym(Bool, U32.is_ne(nn, 0), Bool.not(Nat.is_eq(k, 0n)), moved(nn, k, exact)) :
    {Cursor.at(k, Cursor.At{s, prior}, wb) ==
      Cursor.At{R.str.drop(U32.to_nat(nn), s), Bool.pick(U32, _, R.dk.of(wb, Skip.last(k, s, q)), prior)} : Cursor.Cursor}
  %Equal.sym(Nat, U32.to_nat(nn), k, exact) :
    {Cursor.at(k, Cursor.At{s, prior}, wb) ==
      Cursor.At{R.str.drop(_, s), Bool.pick(U32, Bool.not(Nat.is_eq(k, 0n)), R.dk.of(wb, Skip.last(k, s, q)), prior)} : Cursor.Cursor}
  %kind(k, s, q, prior, wb, len) :
    {Cursor.at(k, Cursor.At{s, prior}, wb) == Cursor.At{R.str.drop(k, s), _} : Cursor.Cursor}
  at(k, s, prior, wb)

def result(+pass: R.Pass, +s: String, +q: U32, +prior: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +limit: Nat, le: N.le(limit, L.pow2(32n)), fit: N.lt(String.length(s), limit),
    scan: Skip.Scan(pass, s, 0, q, prior, prog, fuel, wb)) ->
    {Trace.trace(s, R.dk.key(prior, Nil{}), prog, fuel, wb) == Cursor.resume(Dest(pass, s, prior, wb), prog, fuel, wb) : Bool}:
  (+k, (+bound, (end, (prev, (eq, _))))) = scan
  +exact = natural(k, R.Pass.n(pass), limit, le, N.lt_of_le_of_lt(k, String.length(s), limit, bound, fit), end)
  +start : Cursor.Cursor = Cursor.At{s, prior}
  %dest.at(pass, s, q, prior, wb, k, bound, exact, prev) :
    {Cursor.resume(start, prog, fuel, wb) == Cursor.resume(_, prog, fuel, wb) : Bool}
  %Equal.sym(Cursor.Cursor, Cursor.at(k, start, wb), Cursor.At{R.str.drop(k, s), Skip.next.kind(k, s, prior, wb)}, at(k, s, prior, wb)) :
    {Cursor.resume(start, prog, fuel, wb) == Cursor.resume(_, prog, fuel, wb) : Bool}
  eq

def count.exact(+i: U32, +nn: U32, +k: Nat, +len: Nat, +limit: Nat, le: N.le(limit, L.pow2(32n)),
    fit: N.lt(Nat.add(len, U32.to_nat(i)), limit), bound: N.le(k, len), end: {nn == Packed.advance(k, 0) : U32}) ->
    {U32.to_nat(nn) == k : Nat}:
  +p = U32.to_nat(i)
  +kfit = N.lt_of_le_of_lt(k, Nat.add(len, p), limit, N.le_trans(k, len, Nat.add(len, p), bound, N.le_add_right(len, p)), fit)
  natural(k, nn, limit, le, kfit, end)

def word.advance(+i: U32, +nn: U32, +k: Nat, +len: Nat, +limit: Nat, le: N.le(limit, L.pow2(32n)),
    fit: N.lt(Nat.add(len, U32.to_nat(i)), limit), bound: N.le(k, len), +exact: {U32.to_nat(nn) == k : Nat}) ->
    {U32.to_nat((i + nn : U32)) == Nat.add(U32.to_nat(i), k) : Nat}:
  +p = U32.to_nat(i)
  +sum = Nat.add(p, U32.to_nat(nn))
  sfit : N.lt(sum, limit) = (
    %Equal.sym(Nat, U32.to_nat(nn), k, exact) : N.lt(Nat.add(p, _), limit)
    %N.add_comm(k, p) : N.lt(_, limit)
    N.lt_of_le_of_lt(Nat.add(k, p), Nat.add(len, p), limit, N.add_le_add_right(k, len, p, bound), fit))
  %exact : {U32.to_nat((i + nn : U32)) == Nat.add(p, _) : Nat}
  L.u32_add_nat(i, nn, N.lt_of_lt_of_le(sum, limit, L.pow2(32n), sfit, le))

def relocate(+pass: R.Pass, +s: String, +q: U32, +prior: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +i: U32, +whole: Cursor.Cursor, +limit: Nat, +le: N.le(limit, L.pow2(32n)),
    +fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit),
    suffix: {Cursor.at(U32.to_nat(i), whole, wb) == Cursor.At{s, prior} : Cursor.Cursor},
    scan: Skip.Scan(pass, s, 0, q, prior, prog, fuel, wb)) ->
    {Cursor.at(U32.to_nat((i + R.Pass.n(pass) : U32)), whole, wb) == Dest(pass, s, prior, wb) : Cursor.Cursor}:
  (+k, (+bound, (end, (prev, _)))) = scan
  +nn = R.Pass.n(pass)
  +p = U32.to_nat(i)
  +exact = count.exact(i, nn, k, String.length(s), limit, le, fit, bound, end)
  word = word.advance(i, nn, k, String.length(s), limit, le, fit, bound, exact)
  %Equal.sym(Nat, U32.to_nat((i + nn : U32)), Nat.add(p, k), word) : {Cursor.at(_, whole, wb) == Dest(pass, s, prior, wb) : Cursor.Cursor}
  %Equal.sym(Cursor.Cursor, Cursor.at(Nat.add(p, k), whole, wb), Cursor.at(k, Cursor.at(p, whole, wb), wb), Cursor.compose(p, k, whole, wb)) :
    {_ == Dest(pass, s, prior, wb) : Cursor.Cursor}
  %Equal.sym(Cursor.Cursor, Cursor.at(p, whole, wb), Cursor.At{s, prior}, suffix) :
    {Cursor.at(k, _, wb) == Dest(pass, s, prior, wb) : Cursor.Cursor}
  dest.at(pass, s, q, prior, wb, k, bound, exact, prev)

def drop.length(+k: Nat, +s: String, bound: N.le(k, String.length(s))) ->
    {Nat.add(String.length(R.str.drop(k, s)), k) == String.length(s) : Nat}:
  match k:
    case 0n:
      N.add_zero(String.length(s))
    case 1n+j:
      match s:
        case SNil{}:
          Empty.absurd({Nat.add(0n, 1n+j) == 0n : Nat}, B.false_ne_true()(bound))
        case SCon{h, +t}:
          +len = String.length(R.str.drop(j, t))
          %Equal.sym(Nat, Nat.add(len, 1n+j), 1n+Nat.add(len, j), N.add_succ(len, j)) : {_ == 1n+String.length(t) : Nat}
          Equal.cong(Nat, Nat, n => 1n+n, Nat.add(len, j), String.length(t), drop.length(j, t, bound))

def replay.length(+s: String, +p: U32, +fit: N.lt(String.length(s), L.pow2(32n)), +bound: N.le(U32.to_nat(p), String.length(s))) ->
    {U32.to_nat((U32.from_nat(String.length(s)) - p : U32)) == String.length(R.str.drop(U32.to_nat(p), s)) : Nat}:
  +total = U32.from_nat(String.length(s))
  +n = U32.to_nat(p)
  +len = String.length(s)
  +tail = String.length(R.str.drop(n, s))
  +exact = Equal.sym(Nat, U32.to_nat(total), len, L.u32_to_from_nat(len, fit))
  sub = L.u32_sub_nat(total, p, (%exact : N.le(n, _); bound))
  %Equal.sym(Nat, U32.to_nat((total - p : U32)), Nat.sub(U32.to_nat(total), n), sub) : {_ == tail : Nat}
  %exact : {Nat.sub(_, n) == tail : Nat}
  %drop.length(n, s, bound) : {Nat.sub(_, n) == tail : Nat}
  N.add_sub_cancel(tail, n)

def residual.length(+pass: R.Pass, +s: String, +q: U32, +prior: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +i: U32, +limit: Nat, +le: N.le(limit, L.pow2(32n)), +fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit),
    scan: Skip.Scan(pass, s, 0, q, prior, prog, fuel, wb)) ->
    {Nat.add(String.length(R.str.drop(U32.to_nat(R.Pass.n(pass)), s)), U32.to_nat((i + R.Pass.n(pass) : U32))) ==
      Nat.add(String.length(s), U32.to_nat(i)) : Nat}:
  (+k, (+bound, (end, _))) = scan
  +nn = R.Pass.n(pass)
  +p = U32.to_nat(i)
  +exact = count.exact(i, nn, k, String.length(s), limit, le, fit, bound, end)
  word = word.advance(i, nn, k, String.length(s), limit, le, fit, bound, exact)
  +full = Nat.add(String.length(s), p)
  %Equal.sym(Nat, U32.to_nat((i + nn : U32)), Nat.add(p, k), word) : {Nat.add(String.length(R.str.drop(U32.to_nat(nn), s)), _) == full : Nat}
  %Equal.sym(Nat, U32.to_nat(nn), k, exact) : {Nat.add(String.length(R.str.drop(_, s)), Nat.add(p, k)) == full : Nat}
  +len = String.length(R.str.drop(k, s))
  %Equal.sym(Nat, Nat.add(p, k), Nat.add(k, p), N.add_comm(p, k)) : {Nat.add(len, _) == full : Nat}
  %N.add_assoc(len, k, p) : {_ == full : Nat}
  %Equal.sym(Nat, Nat.add(len, k), String.length(s), drop.length(k, s, bound)) : {Nat.add(_, p) == full : Nat}
  {==}

def residual.fit(+pass: R.Pass, +s: String, +q: U32, +prior: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +i: U32, +limit: Nat, le: N.le(limit, L.pow2(32n)), +fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit),
    scan: Skip.Scan(pass, s, 0, q, prior, prog, fuel, wb)) ->
    N.lt(Nat.add(String.length(R.str.drop(U32.to_nat(R.Pass.n(pass)), s)), U32.to_nat((i + R.Pass.n(pass) : U32))), limit):
  %Equal.sym(Nat, Nat.add(String.length(R.str.drop(U32.to_nat(R.Pass.n(pass)), s)), U32.to_nat((i + R.Pass.n(pass) : U32))),
    Nat.add(String.length(s), U32.to_nat(i)), residual.length(pass, s, q, prior, prog, fuel, wb, i, limit, le, fit, scan)) : N.lt(_, limit)
  fit
