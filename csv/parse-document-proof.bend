import Base
import ./csv.bend as C
import ./cursor-iteration-proof.bend as I
import ./encode-rows-proof.bend as Input
import ./roundtrip-model.bend as M
import ./row-next-proof.bend as Next
import ./row-place-proof.bend as Place
import ./scan-reads-proof.bend as R
import ./scan-row-proof.bend as Row
import ../bytes/append-proof.bend as P
import ../bytes/bytes.bend as Local
import ../bytes/decimal-proof.bend as Dec
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Replay(+rs: List<&2, List<&2, String>>, +acc: List<&2, List<&2, String>>, +f: Nat, +i: U32, +len: U32, +t: T.Tree<U32>) -> Data:
  {I.walk(f, C.next(Next.cursor(len, t, i)), M.bytes(acc)) == Done{M.bytes(List.reverse.go(&2, List<&2, String>, acc, rs))} : I.Output()}

def collect.end(+acc: List<&2, List<&2, String>>, f: Nat) ->
    {I.walk(f, C.End{}, M.bytes(acc)) == Done{List.reverse(&1, List<&1, Bytes.Bytes>, M.bytes(acc))} : I.Output()}:
  match f:
    case 0n: {==}
    case 1n+_: {==}

def reverse(+xs: List<&2, List<&2, String>>, +acc: List<&2, List<&2, String>>) ->
    {List.reverse.go(&1, List<&1, Bytes.Bytes>, M.bytes(xs), M.bytes(acc)) == M.bytes(List.reverse.go(&2, List<&2, String>, xs, acc)) : List<&1, List<&1, Bytes.Bytes>>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}: reverse(rest, x <> acc)

def at.end(+len: U32, +t: T.Tree<U32>, +i: U32, +same: {i == len : U32}) -> {C.next(Next.cursor(len, t, i)) == C.End{} : C.Next}:
  %Equal.sym(U32, i, len, same) : {C.next(Next.cursor(len, t, _)) == C.End{} : C.Next}
  %Equal.sym(Bool, U32.is_lt(len, len), False{}, Equal.trans(Bool, U32.is_lt(len, len), Nat.is_lt(U32.to_nat(len), U32.to_nat(len)), False{},
    L.u32_is_lt_nat(len, len), N.not_lt_of_le(U32.to_nat(len), U32.to_nat(len), N.le_refl(U32.to_nat(len))))) :
    {C.next.if(_, len, T.reify(U32, t), len) == C.End{} : C.Next}
  {==}

def terminal(+acc: List<&2, List<&2, String>>, +f: Nat, +i: U32, +len: U32, +t: T.Tree<U32>, +lim: Nat, +pre: String,
    place: Place.Place(len, t, lim, i, pre, SNil{})) -> Replay(Nil{}, acc, f, i, len, t):
  (+at, +total, _, _) = place
  +n = String.length(pre)
  +end : {U32.to_nat(len) == n : Nat} = (%P.append_nil(pre) : {U32.to_nat(len) == String.length(_) : Nat}; total)
  +same = L.u32_to_nat_inj(i, len, Equal.trans(Nat, U32.to_nat(i), n, U32.to_nat(len), at, Equal.sym(Nat, U32.to_nat(len), n, end)))
  %Equal.sym(C.Next, C.next(Next.cursor(len, t, i)), C.End{}, at.end(len, t, i, same)) :
    {I.walk(f, _, M.bytes(acc)) == Done{M.bytes(List.reverse(&2, List<&2, String>, acc))} : I.Output()}
  %reverse(acc, Nil{}) : {I.walk(f, C.End{}, M.bytes(acc)) == Done{_} : I.Output()}
  collect.end(acc, f)

def no.fuel(+len: U32, +i: U32, +r: List<&2, String>, +rs: List<&2, List<&2, String>>,
    at: {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(M.document(r <> rs))) : Nat}, enough: I.Enough(0n, i, len)) -> Empty:
  +a = U32.to_nat(i)
  +b = U32.to_nat(len)
  +n = String.length(M.document(r <> rs))
  +live = Next.starts(len, i, n, at, Next.active(r, M.document(rs)))
  Dec.false_true(Equal.trans(Bool, False{}, Nat.is_lt(a, b), True{},
    Equal.sym(Bool, Nat.is_lt(a, b), False{}, N.not_lt_of_le(b, a, I.already(i, len, enough))),
    Equal.trans(Bool, Nat.is_lt(a, b), U32.is_lt(i, len), True{}, Equal.sym(Bool, U32.is_lt(i, len), Nat.is_lt(a, b), L.u32_is_lt_nat(i, len)), live)))

def after(+r: List<&2, String>, +rs: List<&2, List<&2, String>>, +acc: List<&2, List<&2, String>>, +p: Nat, +i: U32, +len: U32, +t: T.Tree<U32>, +lim: Nat,
    enough: I.Enough(1n+p, i, len), got: Next.Next(len, t, lim, i, r, M.document(rs)),
    go: @+j: U32 -> @+pre: String -> I.Enough(p, j, len) -> Place.Place(len, t, lim, j, pre, M.document(rs)) -> R.Tape(t, len, j, M.document(rs)) ->
      Replay(rs, r <> acc, p, j, len, t)) -> Replay(r <> rs, acc, 1n+p, i, len, t):
  (+j, +pre, place, tape, read) = got
  +seen : Next.Exact(len, t, i, j, r) = read
  -nx : C.Next = C.Row{M.bytes.row(r), Next.cursor(len, t, j)}
  +progress : N.lt(U32.to_nat(i), U32.to_nat(j)) = (%seen : I.IterStep(i, _); I.progress(i, len, t))
  %Equal.sym(C.Next, C.next(Next.cursor(len, t, i)), nx, seen) :
    {I.walk(1n+p, _, M.bytes(acc)) == Done{M.bytes(List.reverse.go(&2, List<&2, String>, r <> acc, rs))} : I.Output()}
  go(j, pre, I.next.room(p, i, len, j, enough, progress), place, tape)

def stop(+r: List<&2, String>, +rs: List<&2, List<&2, String>>, +acc: List<&2, List<&2, String>>, +i: U32, +len: U32, +t: T.Tree<U32>, +lim: Nat, +pre: String,
    enough: I.Enough(0n, i, len), place: Place.Place(len, t, lim, i, pre, M.document(r <> rs))) -> Replay(r <> rs, acc, 0n, i, len, t):
  (pos, total, _, _) = place
  Empty.absurd(Replay(r <> rs, acc, 0n, i, len, t), no.fuel(len, i, r, rs, Next.remaining(len, i, pre, M.document(r <> rs), pos, total), enough))

def row.next(+r: List<&2, String>, +rs: List<&2, List<&2, String>>, +acc: List<&2, List<&2, String>>, +p: Nat, +i: U32, +len: U32, +t: T.Tree<U32>, +lim: Nat, +pre: String,
    +hu: N.le(lim, L.pow2(32n)), +canon: {Local.canonical(Local.Bytes{len, T.reify(U32, t)}) == True{} : Bool},
    enough: I.Enough(1n+p, i, len), cs: Input.Fields(lim, r), +place: Place.Place(len, t, lim, i, pre, M.document(r <> rs)), tape: R.Tape(t, len, i, M.document(r <> rs)),
    go: @+j: U32 -> @+pre2: String -> I.Enough(p, j, len) -> Place.Place(len, t, lim, j, pre2, M.document(rs)) -> R.Tape(t, len, j, M.document(rs)) ->
      Replay(rs, r <> acc, p, j, len, t)) -> Replay(r <> rs, acc, 1n+p, i, len, t):
  (pos, total, text, bound) = place
  +tail = M.document(rs)
  after(r, rs, acc, p, i, len, t, lim, enough,
    Next.observed(len, t, lim, i, r, tail, canon, hu, bound, Next.remaining(len, i, pre, M.document(r <> rs), pos, total),
      Row.scan(r, tail, pre, len, t, lim, i, hu, cs, (pos, total, text, bound), tape)), go)

def row(+r: List<&2, String>, +rs: List<&2, List<&2, String>>, +acc: List<&2, List<&2, String>>, f: Nat, +i: U32, +len: U32, +t: T.Tree<U32>, +lim: Nat, +pre: String,
    +hu: N.le(lim, L.pow2(32n)), +canon: {Local.canonical(Local.Bytes{len, T.reify(U32, t)}) == True{} : Bool},
    enough: I.Enough(f, i, len), cs: Input.Fields(lim, r), +place: Place.Place(len, t, lim, i, pre, M.document(r <> rs)), tape: R.Tape(t, len, i, M.document(r <> rs)),
    go: @+p: Nat -> @+j: U32 -> @+pre2: String -> I.Enough(p, j, len) -> Place.Place(len, t, lim, j, pre2, M.document(rs)) -> R.Tape(t, len, j, M.document(rs)) ->
      Replay(rs, r <> acc, p, j, len, t)) -> Replay(r <> rs, acc, f, i, len, t):
  match f:
    case 0n: stop(r, rs, acc, i, len, t, lim, pre, enough, place)
    case 1n+ +p: row.next(r, rs, acc, p, i, len, t, lim, pre, hu, canon, enough, cs, place, tape, j => pre2 => room => nextPlace => rest => go(p, j, pre2, room, nextPlace, rest))

def drive(+rs: List<&2, List<&2, String>>, +acc: List<&2, List<&2, String>>, +f: Nat, +i: U32, +len: U32, +t: T.Tree<U32>, +lim: Nat, +pre: String,
    +hu: N.le(lim, L.pow2(32n)), +canon: {Local.canonical(Local.Bytes{len, T.reify(U32, t)}) == True{} : Bool},
    enough: I.Enough(f, i, len), cs: Input.Rows(lim, rs), place: Place.Place(len, t, lim, i, pre, M.document(rs)), tape: R.Tape(t, len, i, M.document(rs))) ->
      Replay(rs, acc, f, i, len, t):
  match rs:
    case Nil{}: terminal(acc, f, i, len, t, lim, pre, place)
    case Con{+r, +rest}:
      (row_cs, rest_cs) = cs
      row(r, rest, acc, f, i, len, t, lim, pre, hu, canon, enough, row_cs, place, tape,
        p => j => nextPre => room => nextPlace => nextTape => drive(rest, r <> acc, p, j, len, t, lim, nextPre, hu, canon, room, rest_cs, nextPlace, nextTape))
