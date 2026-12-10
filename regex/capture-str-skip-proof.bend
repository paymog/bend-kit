import Base
import ./regex.bend as R
import ./capture-dfa-advance-proof.bend as A
import ./capture-dfa-skip-proof.bend as Capture
import ./dfa-byte-skip-proof.bend as B
import ./dfa-skip-proof.bend as Skip
import ./dfa-skip-cursor-proof.bend as Shift
import ./dfa-cursor-proof.bend as Cursor
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def answer(+e: B.Engine, +s: String, +i: U32, +k: U32, +init: List<&2, Maybe<&2, U32>>) -> A.Answer():
  Capture.answer(e, B.Place{s, i, 0, k}, init)

def walked(+s: String, +i: U32, +k: U32, +e: B.Engine, +n: Nat, +init: List<&2, Maybe<&2, U32>>) -> A.Answer():
  answer(e, R.str.drop(n, s), Packed.advance(n, i), Skip.next.kind(n, s, k, B.word.boundaries(e)), init)

def Path(+n: Nat, +s: String, +k: U32, e: B.Engine) -> Data:
  B.Engine{prog, fuel, wb, _, _} = e
  Skip.DeadPrefix(n, s, k, prog, fuel, wb)

def walk(+n: Nat, s: String, +i: U32, +k: U32, +e: B.Engine, +init: List<&2, Maybe<&2, U32>>,
    +tags: Capture.Tags(e), dead: Path(n, s, k, e)) ->
    {answer(e, s, i, k, init) == walked(s, i, k, e, n, init) : A.Answer()}:
  match n s:
    case 0n _:
      {==}
    case 1n+p SNil{}:
      B.Engine{+prog, +fuel, +wb, +m, +sets} = e
      +eng = {B.Engine{prog, fuel, wb, m, sets} : B.Engine}
      Empty.absurd({answer(eng, SNil{}, i, k, init) == walked(SNil{}, i, k, eng, 1n+p, init) : A.Answer()}, dead)
    case 1n+p SCon{Chr{+c}, +t}:
      B.Engine{+prog, +fuel, +wb, +m, +sets} = e
      (head, tail) = dead
      +eng = {B.Engine{prog, fuel, wb, m, sets} : B.Engine}
      +j = (i + 1 : U32)
      +after = R.dk.of(wb, c)
      Equal.trans(A.Answer(), answer(eng, SCon{Chr{c}, t}, i, k, init), answer(eng, t, j, after, init),
        walked(t, j, after, eng, p, init), Capture.dead.step(eng, c, t, i, 0, k, 0, init, tags, head),
        walk(p, t, j, after, eng, init, tags, tail))

def at(e: B.Engine, pos: Cursor.Cursor, +i: U32, +init: List<&2, Maybe<&2, U32>>) -> A.Answer():
  Cursor.At{s, k} = pos
  answer(e, s, i, k, init)

def offset(+pass: R.Pass, +i: U32, +k: Nat, +len: Nat, +limit: Nat, +le: N.le(limit, L.pow2(32n)),
    +fit: N.lt(Nat.add(len, U32.to_nat(i)), limit), +count: N.le(k, len), word: {R.Pass.n(pass) == Packed.advance(k, 0) : U32}) ->
    {Packed.advance(k, i) == (i + R.Pass.n(pass) : U32) : U32}:
  +p = U32.to_nat(i)
  +a = Nat.add(k, p)
  +b = Nat.add(p, k)
  +j = (i + R.Pass.n(pass) : U32)
  +e = Shift.count.exact(i, R.Pass.n(pass), k, len, limit, le, fit, count, word)
  +lhs = Packed.advance_nat(k, i, limit, le, N.lt_of_le_of_lt(a, Nat.add(len, p), limit, N.add_le_add_right(k, len, p, count), fit))
  +rhs = Shift.word.advance(i, R.Pass.n(pass), k, len, limit, le, fit, count, e)
  L.u32_to_nat_inj(Packed.advance(k, i), j,
    Equal.trans(Nat, U32.to_nat(Packed.advance(k, i)), a, U32.to_nat(j), lhs,
      Equal.trans(Nat, a, b, U32.to_nat(j), N.add_comm(k, p), Equal.sym(Nat, U32.to_nat(j), b, rhs))))

def at.move(+e: B.Engine, +old: A.Answer(), +exp: Cursor.Cursor, +got: Cursor.Cursor, +i: U32, +j: U32,
    +init: List<&2, Maybe<&2, U32>>, addr: {i == j : U32}, cursor: {exp == got : Cursor.Cursor},
    saved: {old == at(e, exp, i, init) : A.Answer()}) -> {old == at(e, got, j, init) : A.Answer()}:
  %addr : {old == at(e, got, _, init) : A.Answer()}
  %cursor : {old == at(e, _, i, init) : A.Answer()}
  saved

# Keep the actual offset and previous kind chosen by skip.lead, not only
# a Boolean claim that a match still exists somewhere on the suffix.
def relocate(+pass: R.Pass, +s: String, +q: U32, +i: U32, +k: U32, +e: B.Engine, +init: List<&2, Maybe<&2, U32>>,
    +limit: Nat, +le: N.le(limit, L.pow2(32n)), +fit: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit),
    tags: Capture.Tags(e), scan: Skip.Scan(pass, s, 0, q, k, A.Engine.prog(Capture.engine(e, init)),
      A.Engine.fuel(Capture.engine(e, init)), B.word.boundaries(e))) ->
    {answer(e, s, i, k, init) == at(e, Shift.Dest(pass, s, k, B.word.boundaries(e)), (i + R.Pass.n(pass) : U32), init) : A.Answer()}:
  B.Engine{+prog, +fuel, +wb, +table, +sets} = e
  (+p, (+len, (+count, (last, (_, dead))))) = scan
  +eng = {B.Engine{prog, fuel, wb, table, sets} : B.Engine}
  +here = {Cursor.At{s, k} : Cursor.Cursor}
  +drop = {Cursor.At{R.str.drop(p, s), Skip.next.kind(p, s, k, wb)} : Cursor.Cursor}
  +dest = Shift.Dest(pass, s, k, wb)
  cur : {drop == dest : Cursor.Cursor} =
    Equal.trans(Cursor.Cursor, drop, Cursor.at(p, here, wb), dest,
      Equal.sym(Cursor.Cursor, Cursor.at(p, here, wb), drop, Shift.at(p, s, k, wb)),
      Shift.dest.at(pass, s, q, k, wb, p, len, Shift.count.exact(i, R.Pass.n(pass), p, String.length(s), limit, le, fit, len, count), last))
  at.move(eng, answer(eng, s, i, k, init), drop, dest, Packed.advance(p, i), (i + R.Pass.n(pass) : U32), init,
    offset(pass, i, p, String.length(s), limit, le, fit, len, count), cur, walk(p, s, i, k, eng, init, tags, dead))
