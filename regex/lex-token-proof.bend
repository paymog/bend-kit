import Base
import ./regex.bend as R
import ./capture-code-proof.bend as C
import ./byte-pike-run-proof.bend as Input
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Tokens() -> Data:
  List<&2, R.Tok>

def Size(s: Tokens()) -> Nat:
  List.length(&2, R.Tok, s)

def Safe(+used: Nat, xs: Tokens()) -> Data:
  +Sigma<N.le(Size(xs), used), _ => C.Atoms(xs)>

def State(st: R.Lx, +used: Nat) -> Data:
  match st:
    case R.LFail{}:
      Unit
    case R.LGo{_, xs}:
      Safe(used, xs)
    case R.LDone{xs}:
      Safe(used, xs)

def push(+t: R.Tok, +xs: Tokens(), +used: Nat, atom: C.Atom(t), valid: Safe(used, xs)) -> Safe(1n+used, t <> xs):
  (len, atoms) = valid
  (N.succ_le_succ(Size(xs), used, len), (atom, atoms))

def stay(+xs: Tokens(), +used: Nat, valid: Safe(used, xs)) -> Safe(1n+used, xs):
  (len, atoms) = valid
  (N.le_trans(Size(xs), used, 1n+used, len, N.le_of_lt(used, 1n+used, N.lt_succ_self(used))), atoms)

def point(fold: Bool, +c: U32) -> C.Atom(R.TAtom{R.lit.f(fold, c)}):
  match fold:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def transition(x: R.Lexeme, +xs: Tokens(), +used: Nat, valid: Safe(used, xs)) -> State(R.lex.push(x, xs), 1n+used):
  match x:
    case R.LexEnd{}:
      stay(xs, used, valid)
    case R.LexBad{}:
      Unit{}
    case R.LexPoint{+fold, +c, _}:
      push(R.TAtom{R.lit.f(fold, c)}, xs, used, point(fold, c), valid)
    case R.LexSet{neg, items, _}:
      push(R.TAtom{R.NSet{neg, items}}, xs, used, Unit{}, valid)
    case R.LexAssert{k, _}:
      push(R.TAtom{R.NAssert{k}}, xs, used, Unit{}, valid)
    case R.LexOpen{cap, _}:
      push(R.TOpen{cap}, xs, used, Unit{}, valid)
    case R.LexClose{_}:
      push(R.TClose{}, xs, used, Unit{}, valid)
    case R.LexBar{_}:
      push(R.TBar{}, xs, used, Unit{}, valid)
    case R.LexRep{min, max, greedy, _}:
      push(R.TRep{min, max, greedy}, xs, used, Unit{}, valid)

def reverse.go(xs: Tokens(), +acc: Tokens(), atoms: C.Atoms(xs), tail: C.Atoms(acc)) ->
    C.Atoms(List.reverse.go(&2, R.Tok, xs, acc)):
  match xs:
    case Nil{}:
      tail
    case Con{+h, +t}:
      (one, more) = atoms
      reverse.go(t, h <> acc, more, (one, tail))

def reverse.len(xs: Tokens(), +acc: Tokens()) ->
    {Size(List.reverse.go(&2, R.Tok, xs, acc)) == Nat.add(Size(xs), Size(acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, Size(List.reverse.go(&2, R.Tok, t, h <> acc)), Nat.add(Size(t), 1n+Size(acc)),
        1n+Nat.add(Size(t), Size(acc)), reverse.len(t, h <> acc), N.add_succ(Size(t), Size(acc)))

def reverse(+xs: Tokens(), +used: Nat, ok: Safe(used, xs)) -> Safe(used, List.reverse(&2, R.Tok, xs)):
  (len, atoms) = ok
  +n = Size(xs)
  +r = Size(List.reverse(&2, R.Tok, xs))
  eq = Equal.trans(Nat, r, Nat.add(n, 0n), n, reverse.len(xs, Nil{}), N.add_zero(n))
  ((%Equal.sym(Nat, r, n, eq) : N.le(_, used); len), reverse.go(xs, Nil{}, atoms, Unit{}))

def Bounded(out: Maybe<&2, Tokens()>, +budget: Nat) -> Data:
  match out:
    case None{}:
      Unit
    case Some{xs}:
      Safe(budget, xs)

def finish(+xs: Tokens(), +used: Nat, +f: Nat, safe: Safe(used, xs)) -> Bounded(Some{xs}, Nat.add(1n+f, used)):
  (len, atoms) = safe
  (N.le_trans(Size(xs), used, Nat.add(1n+f, used), len, N.le_add_left(used, 1n+f)), atoms)

# One fuel round adds at most one token. It never makes a token containing a group.
def lex(+f: Nat, +fold: Bool, st: R.Lx, +used: Nat, safe: State(st, used)) -> Bounded(R.lex(f, fold, st), Nat.add(f, used)):
  match f st:
    case 0n _:
      Unit{}
    case 1n+k R.LGo{+s, +xs}:
      +step = R.lex.step(fold, s, xs)
      +a = Nat.add(k, 1n+used)
      +b = Nat.add(1n+k, used)
      +c : Nat = 1n+Nat.add(k, used)
      %Equal.trans(Nat, a, c, b, N.add_succ(k, used), Equal.sym(Nat, b, c, N.succ_add(k, used))) :
        Bounded(R.lex(k, fold, step), _)
      lex(k, fold, step, 1n+used, transition(R.lex.next(fold, s), xs, used, safe))
    case 1n+k R.LDone{+xs}:
      finish(List.reverse(&2, R.Tok, xs), used, k, reverse(xs, used, safe))
    case 1n+k R.LFail{}:
      Unit{}

def pattern(+fold: Bool, +pat: String) -> Bounded(R.lex.pattern(fold, pat), Nat.add(String.length(pat), 2n)):
  +f = Nat.add(String.length(pat), 2n)
  %N.add_zero(f) : Bounded(R.lex.pattern(fold, pat), _)
  lex(f, fold, R.LGo{pat, Nil{}}, 0n, (N.le_refl(0n), Unit{}))

def weaken(out: Maybe<&2, Tokens()>, +small: Nat, +large: Nat, bound: N.le(small, large), safe: Bounded(out, small)) -> Bounded(out, large):
  match out:
    case None{}:
      Unit{}
    case Some{+xs}:
      (n, atoms) = safe
      (N.le_trans(Size(xs), small, large, n, bound), atoms)

def flag(fold: Bool, +pat: String) -> Bounded(R.lex.tokens.with(fold, pat), Nat.add(String.length(pat), 2n)):
  match fold:
    case True{}:
      +tail = String.drop(pat, 4n)
      +a = String.length(tail)
      +b = String.length(pat)
      weaken(R.lex.pattern(True{}, tail), Nat.add(a, 2n), Nat.add(b, 2n),
        N.add_le_add(a, 2n, b, 2n, Input.drop.bound(4n, pat), N.le_refl(2n)), pattern(True{}, tail))
    case False{}:
      pattern(False{}, pat)

def tokens(+pat: String) -> Bounded(R.lex.tokens(pat), Nat.add(String.length(pat), 2n)):
  flag(String.starts_with(pat, "(?i)"), pat)

def capture.use(out: Maybe<&2, Tokens()>, +budget: Nat, +half: Nat, room: N.lt(Nat.add(budget, 1n), half),
    bounded: Bounded(out, budget)) -> C.Bounded(out, half):
  match out:
    case None{}:
      Unit{}
    case Some{+xs}:
      (len, atoms) = bounded
      +a = Nat.add(Size(xs), 1n)
      +b = Nat.add(budget, 1n)
      (N.lt_of_le_of_lt(a, b, half, N.add_le_add(Size(xs), 1n, budget, 1n, len, N.le_refl(1n)), room), atoms)

# A representable pattern bound supplies the compiler's save-slot certificate.
def capture(+pat: String, +half: Nat, room: N.lt(Nat.add(Nat.add(String.length(pat), 2n), 1n), half)) ->
    C.Bounded(R.lex.tokens(pat), half):
  capture.use(R.lex.tokens(pat), Nat.add(String.length(pat), 2n), half, room, tokens(pat))

def compile(+pat: String, +re: R.Regex, +half: Nat, power: {Nat.double(half) == L.pow2(32n) : Nat},
    room: N.lt(Nat.add(Nat.add(String.length(pat), 2n), 1n), half),
    made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) -> C.Code(re):
  %made : C.Compiled(_)
  C.compile.bounded(R.lex.tokens(pat), half, power, capture(pat, half, room))
