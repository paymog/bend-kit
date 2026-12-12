import Base
import ./regex.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

# Absolute addresses do not affect the number of emitted instructions.
def width(n: R.Node) -> Nat:
  match n:
    case R.NEmpty{}:
      0n
    case R.NSet{_, _}:
      1n
    case R.NAssert{_}:
      1n
    case R.NCat{a, b}:
      Nat.add(width(a), width(b))
    case R.NAlt{a, b}:
      1n+Nat.add(width(a), 1n+width(b))
    case R.NPlus{_, a}:
      Nat.add(width(a), 1n)
    case R.NQuest{_, a}:
      1n+width(a)
    case R.NGroup{_, a}:
      1n+Nat.add(width(a), 1n)

def length(xs: List<&2, R.Inst>) -> Nat:
  List.length(&2, R.Inst, xs)

def emit(+n: R.Node, +pc: U32, +rest: List<&2, R.Inst>) -> {length(R.emit(n, pc, rest)) == Nat.add(width(n), length(rest)) : Nat}:
  match n:
    case R.NEmpty{}:
      {==}
    case R.NSet{_, _}:
      {==}
    case R.NAssert{_}:
      {==}
    case R.NCat{+a, +b}:
      +suffix = R.emit(b, (pc + R.size(a) : U32), rest)
      %Equal.sym(Nat, length(R.emit(a, pc, suffix)), Nat.add(width(a), length(suffix)), emit(a, pc, suffix)) :
        {_ == Nat.add(Nat.add(width(a), width(b)), length(rest)) : Nat}
      %Equal.sym(Nat, length(suffix), Nat.add(width(b), length(rest)), emit(b, (pc + R.size(a) : U32), rest)) :
        {Nat.add(width(a), _) == Nat.add(Nat.add(width(a), width(b)), length(rest)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(width(a), width(b)), length(rest)), Nat.add(width(a), Nat.add(width(b), length(rest))),
        N.add_assoc(width(a), width(b), length(rest)))
    case R.NAlt{+a, +b}:
      +left = (pc + 1 : U32)
      +right = (pc + 1 + R.size(a) + 1 : U32)
      +suffix = R.emit(b, right, rest)
      +jump : R.Inst = R.IJmp{(right + R.size(b) : U32)}
      %Equal.sym(Nat, length(R.emit(a, left, jump <> suffix)), Nat.add(width(a), length(jump <> suffix)), emit(a, left, jump <> suffix)) :
        {1n+_ == 1n+Nat.add(Nat.add(width(a), 1n+width(b)), length(rest)) : Nat}
      %Equal.sym(Nat, length(suffix), Nat.add(width(b), length(rest)), emit(b, right, rest)) :
        {1n+Nat.add(width(a), 1n+_) == 1n+Nat.add(Nat.add(width(a), 1n+width(b)), length(rest)) : Nat}
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(width(a), 1n+Nat.add(width(b), length(rest))), Nat.add(Nat.add(width(a), 1n+width(b)), length(rest)),
        Equal.sym(Nat, Nat.add(Nat.add(width(a), 1n+width(b)), length(rest)), Nat.add(width(a), 1n+Nat.add(width(b), length(rest))),
          N.add_assoc(width(a), 1n+width(b), length(rest))))
    case R.NPlus{+g, +a}:
      +out = (pc + 1 + R.size(a) : U32)
      +suffix : List<&2, R.Inst> = R.ISplit{Bool.pick(U32, g, pc, out), Bool.pick(U32, g, out, pc)} <> rest
      %Equal.sym(Nat, length(R.emit(a, pc, suffix)), Nat.add(width(a), length(suffix)), emit(a, pc, suffix)) :
        {_ == Nat.add(Nat.add(width(a), 1n), length(rest)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(width(a), 1n), length(rest)), Nat.add(width(a), 1n+length(rest)), N.add_assoc(width(a), 1n, length(rest)))
    case R.NQuest{_, +a}:
      Equal.cong(Nat, Nat, k => 1n+k, length(R.emit(a, (pc + 1 : U32), rest)), Nat.add(width(a), length(rest)), emit(a, (pc + 1 : U32), rest))
    case R.NGroup{+idx, +a}:
      +suffix : List<&2, R.Inst> = R.ISave{(2 * idx + 1 : U32)} <> rest
      %Equal.sym(Nat, length(R.emit(a, (pc + 1 : U32), suffix)), Nat.add(width(a), length(suffix)), emit(a, (pc + 1 : U32), suffix)) :
        {1n+_ == 1n+Nat.add(Nat.add(width(a), 1n), length(rest)) : Nat}
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(width(a), 1n+length(rest)), Nat.add(Nat.add(width(a), 1n), length(rest)),
        Equal.sym(Nat, Nat.add(Nat.add(width(a), 1n), length(rest)), Nat.add(width(a), 1n+length(rest)), N.add_assoc(width(a), 1n, length(rest))))

def sum(+a: U32, +b: U32, +x: Nat, +y: Nat, +limit: Nat, room: N.lt(limit, L.pow2(32n)),
    +ex: {U32.to_nat(a) == x : Nat}, +ey: {U32.to_nat(b) == y : Nat},
    fit: N.le(Nat.add(x, y), limit)) -> {U32.to_nat((a + b : U32)) == Nat.add(x, y) : Nat}:
  %ex : {U32.to_nat((a + b : U32)) == Nat.add(_, y) : Nat}
  %ey : {U32.to_nat((a + b : U32)) == Nat.add(U32.to_nat(a), _) : Nat}
  L.u32_add_nat(a, b, (
    %Equal.sym(Nat, U32.to_nat(a), x, ex) : N.lt(Nat.add(_, U32.to_nat(b)), L.pow2(32n));
    %Equal.sym(Nat, U32.to_nat(b), y, ey) : N.lt(Nat.add(x, _), L.pow2(32n));
    N.lt_of_le_of_lt(Nat.add(x, y), limit, L.pow2(32n), fit, room)))

def left.fit(+a: Nat, +b: Nat, +limit: Nat, fit: N.le(Nat.add(a, b), limit)) -> N.le(a, limit):
  N.le_trans(a, Nat.add(a, b), limit, N.le_add_right(a, b), fit)

def right.fit(+a: Nat, +b: Nat, +limit: Nat, fit: N.le(Nat.add(a, b), limit)) -> N.le(b, limit):
  N.le_trans(b, Nat.add(a, b), limit, N.le_add_left(b, a), fit)

def relax(+a: Nat, +b: Nat, +limit: Nat, eq: {a == b : Nat}, fit: N.le(b, limit)) -> N.le(a, limit):
  %Equal.sym(Nat, a, b, eq) : N.le(_, limit)
  fit

def add.one(+a: Nat) -> {Nat.add(a, 1n) == 1n+a : Nat}:
  %Equal.sym(Nat, Nat.add(a, 1n), 1n+Nat.add(a, 0n), N.add_succ(a, 0n)) : {_ == 1n+a : Nat}
  Equal.cong(Nat, Nat, p => 1n+p, Nat.add(a, 0n), a, N.add_zero(a))

def alt.width(+a: Nat, +b: Nat) -> {2n+Nat.add(a, b) == 1n+Nat.add(a, 1n+b) : Nat}:
  Equal.cong(Nat, Nat, p => 1n+p, 1n+Nat.add(a, b), Nat.add(a, 1n+b),
    Equal.sym(Nat, Nat.add(a, 1n+b), 1n+Nat.add(a, b), N.add_succ(a, b)))

def group.width(+a: Nat) -> {2n+a == 1n+Nat.add(a, 1n) : Nat}:
  Equal.cong(Nat, Nat, p => 1n+p, 1n+a, Nat.add(a, 1n), Equal.sym(Nat, Nat.add(a, 1n), 1n+a, add.one(a)))

def size(+n: R.Node, +limit: Nat, +room: N.lt(limit, L.pow2(32n)), fit: N.le(width(n), limit)) -> {U32.to_nat(R.size(n)) == width(n) : Nat}:
  match n:
    case R.NEmpty{}:
      {==}
    case R.NSet{_, _}:
      {==}
    case R.NAssert{_}:
      {==}
    case R.NCat{+a, +b}:
      +fw = fit
      sum(R.size(a), R.size(b), width(a), width(b), limit, room,
        size(a, limit, room, left.fit(width(a), width(b), limit, fw)),
        size(b, limit, room, right.fit(width(a), width(b), limit, fw)), fw)
    case R.NAlt{+a, +b}:
      +x = width(a)
      +y = width(b)
      +fw = relax(2n+Nat.add(x, y), 1n+Nat.add(x, 1n+y), limit, alt.width(x, y), fit)
      +fl = left.fit(2n+x, y, limit, fw)
      +sa = size(a, limit, room, right.fit(2n, x, limit, fl))
      +sb = size(b, limit, room, right.fit(2n+x, y, limit, fw))
      Equal.trans(Nat, U32.to_nat((2 + R.size(a) + R.size(b) : U32)), 2n+Nat.add(x, y), 1n+Nat.add(x, 1n+y),
        sum((2 + R.size(a) : U32), R.size(b), 2n+x, y, limit, room, sum(2, R.size(a), 2n, x, limit, room, {==}, sa, fl), sb, fw), alt.width(x, y))
    case R.NPlus{_, +a}:
      +x = width(a)
      +fw = relax(1n+x, Nat.add(x, 1n), limit, Equal.sym(Nat, Nat.add(x, 1n), 1n+x, add.one(x)), fit)
      Equal.trans(Nat, U32.to_nat((1 + R.size(a) : U32)), 1n+x, Nat.add(x, 1n),
        sum(1, R.size(a), 1n, x, limit, room, {==}, size(a, limit, room, right.fit(1n, x, limit, fw)), fw),
        Equal.sym(Nat, Nat.add(x, 1n), 1n+x, add.one(x)))
    case R.NQuest{_, +a}:
      +fw = fit
      sum(1, R.size(a), 1n, width(a), limit, room, {==}, size(a, limit, room, right.fit(1n, width(a), limit, fw)), fw)
    case R.NGroup{_, +a}:
      +x = width(a)
      +fw = relax(2n+x, 1n+Nat.add(x, 1n), limit, group.width(x), fit)
      Equal.trans(Nat, U32.to_nat((2 + R.size(a) : U32)), 2n+x, 1n+Nat.add(x, 1n),
        sum(2, R.size(a), 2n, x, limit, room, {==}, size(a, limit, room, right.fit(2n, x, limit, fw)), fw), group.width(x))
