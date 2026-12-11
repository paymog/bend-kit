import Base
import ./regex.bend as R
import ./dfa-plain-trace-proof.bend as Plain
import ./trie-from-proof.bend as Trie
import ./emit-width-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Each instruction either stops or points to another instruction in the program.
def At(+limit: Nat, +i: U32) -> Data:
  N.lt(U32.to_nat(i), limit)

def Edges(i: R.Inst, +pos: Nat, +limit: Nat) -> Data:
  match i:
    case R.IMatch{}:
      Unit
    case R.IJmp{x}:
      At(limit, x)
    case R.ISplit{x, y}:
      +Sigma<At(limit, x), _ => At(limit, y)>
    case R.ISet{_, _}:
      N.lt(1n+pos, limit)
    case R.ISave{_}:
      N.lt(1n+pos, limit)
    case R.IAssert{_}:
      N.lt(1n+pos, limit)

def Program(xs: List<&2, R.Inst>, +pos: Nat, +limit: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{i, tail}:
      +Sigma<Edges(i, pos, limit), _ => Program(tail, 1n+pos, limit)>

def below(+i: U32, +p: Nat, +limit: Nat, exact: {U32.to_nat(i) == p : Nat}, live: N.lt(p, limit)) -> At(limit, i):
  %Equal.sym(Nat, U32.to_nat(i), p, exact) : N.lt(_, limit)
  live

def left.live(+a: Nat, +b: Nat, +limit: Nat, live: N.lt(Nat.add(a, b), limit)) -> N.lt(a, limit):
  N.lt_of_le_of_lt(a, Nat.add(a, b), limit, N.le_add_right(a, b), live)

def add.bounded(+a: U32, +p: Nat, +node: R.Node, +limit: Nat, exact: {U32.to_nat(a) == p : Nat},
    live: N.lt(Nat.add(p, W.width(node)), limit), +cap: N.lt(limit, L.pow2(32n))) ->
    {U32.to_nat((a + R.size(node) : U32)) == Nat.add(p, W.width(node)) : Nat}:
  +w = W.width(node)
  +fit = N.le_of_lt(Nat.add(p, w), limit, live)
  W.sum(a, R.size(node), p, w, limit, cap, exact, W.size(node, limit, cap, W.right.fit(p, w, limit, fit)), fit)

def inc.bounded(+pc: U32, +pos: Nat, +limit: Nat, exact: {U32.to_nat(pc) == pos : Nat},
    live: N.lt(1n+pos, limit), cap: N.lt(limit, L.pow2(32n))) -> {U32.to_nat((pc + 1 : U32)) == 1n+pos : Nat}:
  +w = W.add.one(pos)
  Equal.trans(Nat, U32.to_nat((pc + 1 : U32)), Nat.add(pos, 1n), 1n+pos,
    W.sum(pc, 1, pos, 1n, limit, cap, exact, {==}, W.relax(Nat.add(pos, 1n), 1n+pos, limit, w, N.le_of_lt(1n+pos, limit, live))), w)

def inc.exact(+pc: U32, +pos: Nat, +limit: Nat, exact: {U32.to_nat(pc) == pos : Nat},
    live: N.lt(1n+pos, limit), cap: N.le(limit, 32n)) -> {U32.to_nat((pc + 1 : U32)) == 1n+pos : Nat}:
  inc.bounded(pc, pos, limit, exact, live, N.lt_of_le_of_lt(limit, 32n, L.pow2(32n), cap, {==}))

def first.succ(+p: Nat, +w: Nat) -> {Nat.add(p, 1n+w) == Nat.add(1n+p, w) : Nat}:
  N.add_succ(p, w)

def after.mid(+p: Nat, +a: Nat, +b: Nat) -> {Nat.add(p, Nat.add(a, 1n+b)) == Nat.add(1n+Nat.add(p, a), b) : Nat}:
  Equal.trans(Nat, Nat.add(p, Nat.add(a, 1n+b)), Nat.add(Nat.add(p, a), 1n+b), Nat.add(1n+Nat.add(p, a), b),
    Equal.sym(Nat, Nat.add(Nat.add(p, a), 1n+b), Nat.add(p, Nat.add(a, 1n+b)), N.add_assoc(p, a, 1n+b)),
    first.succ(Nat.add(p, a), b))

def plus.end(+p: Nat, +a: Nat) -> {Nat.add(p, Nat.add(a, 1n)) == 1n+Nat.add(p, a) : Nat}:
  Equal.trans(Nat, Nat.add(p, Nat.add(a, 1n)), Nat.add(Nat.add(p, a), 1n), 1n+Nat.add(p, a),
    Equal.sym(Nat, Nat.add(Nat.add(p, a), 1n), Nat.add(p, Nat.add(a, 1n)), N.add_assoc(p, a, 1n)), W.add.one(Nat.add(p, a)))

def live.shift(+a: Nat, +b: Nat, +limit: Nat, eq: {a == b : Nat}, v: N.lt(a, limit)) -> N.lt(b, limit):
  %eq : N.lt(_, limit)
  v

def rest.shift(+r: List<&2, R.Inst>, +a: Nat, +b: Nat, +limit: Nat, eq: {a == b : Nat}, proof: Program(r, a, limit)) -> Program(r, b, limit):
  %eq : Program(r, _, limit)
  proof

def split.live(g: Bool, +a: U32, +b: U32, +limit: Nat, x: At(limit, a), y: At(limit, b)) ->
    +Sigma<At(limit, Bool.pick(U32, g, a, b)), _ => At(limit, Bool.pick(U32, g, b, a))>:
  match g:
    case True{}:
      (x, y)
    case False{}:
      (y, x)

def emit.bounded(+n: R.Node, +pc: U32, +pos: Nat, +rest: List<&2, R.Inst>, +limit: Nat,
    +exact: {U32.to_nat(pc) == pos : Nat}, +live: N.lt(Nat.add(pos, W.width(n)), limit), +cap: N.lt(limit, L.pow2(32n)),
    tail: Program(rest, Nat.add(pos, W.width(n)), limit)) -> Program(R.emit(n, pc, rest), pos, limit):
  match n:
    case R.NEmpty{}:
      rest.shift(rest, Nat.add(pos, 0n), pos, limit, N.add_zero(pos), tail)
    case R.NSet{_, _}:
      +e = W.add.one(pos)
      (live.shift(Nat.add(pos, 1n), 1n+pos, limit, e, live), rest.shift(rest, Nat.add(pos, 1n), 1n+pos, limit, e, tail))
    case R.NAssert{_}:
      +e = W.add.one(pos)
      (live.shift(Nat.add(pos, 1n), 1n+pos, limit, e, live), rest.shift(rest, Nat.add(pos, 1n), 1n+pos, limit, e, tail))
    case R.NCat{+a, +b}:
      +cut = Nat.add(pos, W.width(a))
      +end = Nat.add(cut, W.width(b))
      +e = Equal.sym(Nat, end, Nat.add(pos, Nat.add(W.width(a), W.width(b))), N.add_assoc(pos, W.width(a), W.width(b)))
      +okay = live.shift(Nat.add(pos, Nat.add(W.width(a), W.width(b))), end, limit, e, live)
      +left = left.live(cut, W.width(b), limit, okay)
      +next = (pc + R.size(a) : U32)
      emit.bounded(a, pc, pos, R.emit(b, next, rest), limit, exact, left, cap,
        emit.bounded(b, next, cut, rest, limit, add.bounded(pc, pos, a, limit, exact, left, cap), okay, cap,
          rest.shift(rest, Nat.add(pos, Nat.add(W.width(a), W.width(b))), end, limit, e, tail)))
    case R.NAlt{+a, +b}:
      +p : Nat = 1n+pos
      +x = W.width(a)
      +y = W.width(b)
      +j = Nat.add(p, x)
      +q : Nat = 1n+j
      +end = Nat.add(q, y)
      +e = Equal.trans(Nat, Nat.add(pos, 1n+Nat.add(x, 1n+y)), Nat.add(p, Nat.add(x, 1n+y)), end,
        first.succ(pos, Nat.add(x, 1n+y)), after.mid(p, x, y))
      +endok = live.shift(Nat.add(pos, 1n+Nat.add(x, 1n+y)), end, limit, e, live)
      +rightok = left.live(q, y, limit, endok)
      +midok = N.lt_trans(j, q, limit, N.lt_succ_self(j), rightok)
      +leftok = left.live(p, x, limit, midok)
      +lpc = (pc + 1 : U32)
      +mpc = (lpc + R.size(a) : U32)
      +rpc = (mpc + 1 : U32)
      +out = (rpc + R.size(b) : U32)
      +le = inc.bounded(pc, pos, limit, exact, leftok, cap)
      +me = add.bounded(lpc, p, a, limit, le, midok, cap)
      +re = inc.bounded(mpc, j, limit, me, rightok, cap)
      +oe = add.bounded(rpc, q, b, limit, re, endok, cap)
      +rightcode = R.emit(b, rpc, rest)
      +suffix : List<&2, R.Inst> = R.IJmp{out} <> rightcode
      ((below(lpc, p, limit, le, leftok), below(rpc, q, limit, re, rightok)),
       emit.bounded(a, lpc, p, suffix, limit, le, midok, cap,
         (below(out, end, limit, oe, endok),
          emit.bounded(b, rpc, q, rest, limit, re, endok, cap, rest.shift(rest, Nat.add(pos, 1n+Nat.add(x, 1n+y)), end, limit, e, tail)))))
    case R.NPlus{+g, +a}:
      +w = W.width(a)
      +j = Nat.add(pos, w)
      +end : Nat = 1n+j
      +e = plus.end(pos, w)
      +endok = live.shift(Nat.add(pos, Nat.add(w, 1n)), end, limit, e, live)
      +midok = N.lt_trans(j, end, limit, N.lt_succ_self(j), endok)
      +pcok = left.live(pos, w, limit, midok)
      +nextok = N.lt_of_le_of_lt(1n+pos, end, limit, N.succ_le_succ(pos, j, N.le_add_right(pos, w)), endok)
      +next = (pc + 1 : U32)
      +out = (next + R.size(a) : U32)
      +oe = add.bounded(next, 1n+pos, a, limit, inc.bounded(pc, pos, limit, exact, nextok, cap), endok, cap)
      +suffix : List<&2, R.Inst> = R.ISplit{Bool.pick(U32, g, pc, out), Bool.pick(U32, g, out, pc)} <> rest
      emit.bounded(a, pc, pos, suffix, limit, exact, midok, cap,
        (split.live(g, pc, out, limit, below(pc, pos, limit, exact, pcok), below(out, end, limit, oe, endok)),
         rest.shift(rest, Nat.add(pos, Nat.add(w, 1n)), end, limit, e, tail)))
    case R.NQuest{+g, +a}:
      +p : Nat = 1n+pos
      +w = W.width(a)
      +end = Nat.add(p, w)
      +e = first.succ(pos, w)
      +endok = live.shift(Nat.add(pos, 1n+w), end, limit, e, live)
      +nextok = left.live(p, w, limit, endok)
      +next = (pc + 1 : U32)
      +out = (next + R.size(a) : U32)
      +ne = inc.bounded(pc, pos, limit, exact, nextok, cap)
      +oe = add.bounded(next, p, a, limit, ne, endok, cap)
      (split.live(g, next, out, limit, below(next, p, limit, ne, nextok), below(out, end, limit, oe, endok)),
       emit.bounded(a, next, p, rest, limit, ne, endok, cap, rest.shift(rest, Nat.add(pos, 1n+w), end, limit, e, tail)))
    case R.NGroup{+ix, +a}:
      +p : Nat = 1n+pos
      +w = W.width(a)
      +j = Nat.add(p, w)
      +end : Nat = 1n+j
      +e = Equal.trans(Nat, Nat.add(pos, 1n+Nat.add(w, 1n)), Nat.add(p, Nat.add(w, 1n)), end,
        first.succ(pos, Nat.add(w, 1n)), plus.end(p, w))
      +endok = live.shift(Nat.add(pos, 1n+Nat.add(w, 1n)), end, limit, e, live)
      +midok = N.lt_trans(j, end, limit, N.lt_succ_self(j), endok)
      +nextok = left.live(p, w, limit, midok)
      +next = (pc + 1 : U32)
      +suffix : List<&2, R.Inst> = R.ISave{(2 * ix + 1 : U32)} <> rest
      (nextok, emit.bounded(a, next, p, suffix, limit, inc.bounded(pc, pos, limit, exact, nextok, cap), midok, cap,
        (endok, rest.shift(rest, Nat.add(pos, 1n+Nat.add(w, 1n)), end, limit, e, tail))))

def emit(+n: R.Node, +pc: U32, +pos: Nat, +rest: List<&2, R.Inst>, +limit: Nat,
    exact: {U32.to_nat(pc) == pos : Nat}, live: N.lt(Nat.add(pos, W.width(n)), limit), cap: N.le(limit, 32n),
    tail: Program(rest, Nat.add(pos, W.width(n)), limit)) -> Program(R.emit(n, pc, rest), pos, limit):
  emit.bounded(n, pc, pos, rest, limit, exact, live, N.lt_of_le_of_lt(limit, 32n, L.pow2(32n), cap, {==}), tail)

def length.sum(+w: Nat) -> {1n+Nat.add(w, 2n) == 3n+w : Nat}:
  %Equal.sym(Nat, Nat.add(w, 2n), 1n+Nat.add(w, 1n), N.add_succ(w, 1n)) : {1n+_ == 3n+w : Nat}
  Equal.cong(Nat, Nat, p => 2n+p, Nat.add(w, 1n), 1n+w, W.add.one(w))

def built.bounded(+n: R.Node, fit: N.lt(W.length(Plain.insts(n)), L.pow2(32n))) -> Program(Plain.insts(n), 0n, W.length(Plain.insts(n))):
  +w = W.width(n)
  +suffix : List<&2, R.Inst> = [R.ISave{1}, R.IMatch{}]
  +limit : Nat = 3n+w
  +actual = Equal.trans(Nat, W.length(Plain.insts(n)), 1n+Nat.add(w, 2n), limit,
    Equal.cong(Nat, Nat, k => 1n+k, W.length(R.emit(n, 1, suffix)), Nat.add(w, 2n), W.emit(n, 1, suffix)), length.sum(w))
  +cap : N.lt(limit, L.pow2(32n)) = (%actual : N.lt(_, L.pow2(32n)); fit)
  +endok = N.lt_succ_self(2n+w)
  +midok = N.lt_trans(1n+w, 2n+w, limit, N.lt_succ_self(1n+w), endok)
  +seedok = N.lt_of_le_of_lt(1n, 1n+w, limit, N.succ_le_succ(0n, w, N.zero_le(w)), midok)
  %Equal.sym(Nat, W.length(Plain.insts(n)), limit, actual) : Program(Plain.insts(n), 0n, _)
  (seedok, emit.bounded(n, 1, 1n, suffix, limit, {==}, midok, cap, (endok, (Unit{}, Unit{}))))

def built(+n: R.Node, fit: N.le(W.length(Plain.insts(n)), 32n)) -> Program(Plain.insts(n), 0n, W.length(Plain.insts(n))):
  built.bounded(n, N.lt_of_le_of_lt(W.length(Plain.insts(n)), 32n, L.pow2(32n), fit, {==}))

def Lookup(i: Maybe<&2, R.Inst>, +p: Nat, +limit: Nat) -> Data:
  match i:
    case None{}:
      Unit
    case Some{op}:
      Edges(op, p, limit)

def listed(+xs: List<&2, R.Inst>, +i: Nat, +p: Nat, +limit: Nat, proof: Program(xs, p, limit)) ->
    Lookup(List.get(&2, R.Inst, xs, i), Nat.add(p, i), limit):
  match xs i:
    case Nil{} _:
      Unit{}
    case Con{+op, _} 0n:
      (head, _) = proof
      %Equal.sym(Nat, Nat.add(p, 0n), p, N.add_zero(p)) : Edges(op, _, limit)
      head
    case Con{_, +tail} 1n+ +j:
      (_, rest) = proof
      %Equal.sym(Nat, Nat.add(p, 1n+j), Nat.add(1n+p, j), first.succ(p, j)) : Lookup(List.get(&2, R.Inst, tail, j), _, limit)
      listed(tail, j, 1n+p, limit, rest)

def trie.bounded(+xs: List<&2, R.Inst>, +q: U32, +limit: Nat, +fit: N.le(W.length(xs), limit), +high: N.le(limit, U32.to_nat(4294967295)),
    inside: At(W.length(xs), q), proof: Program(xs, 0n, W.length(xs))) ->
    Lookup(R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), q), U32.to_nat(q), W.length(xs)):
  %Equal.sym(Maybe<&2, R.Inst>, R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), q),
    List.get(&2, R.Inst, xs, U32.to_nat(q)), Trie.from(R.Inst, xs, q, limit, high, fit,
      N.lt_of_lt_of_le(U32.to_nat(q), W.length(xs), limit, inside, fit))) :
    Lookup(_, U32.to_nat(q), W.length(xs))
  listed(xs, U32.to_nat(q), 0n, W.length(xs), proof)

def trie(+xs: List<&2, R.Inst>, +q: U32, fit: N.le(W.length(xs), 32n), inside: At(W.length(xs), q), proof: Program(xs, 0n, W.length(xs))) ->
    Lookup(R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), q), U32.to_nat(q), W.length(xs)):
  trie.bounded(xs, q, 32n, fit, {==}, inside, proof)
