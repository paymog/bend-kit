import Base
import ./regex.bend as R
import ./emit-width-proof.bend as W
import ./trie-from-proof.bend as Trie
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def drop(xs: List<&2, R.Inst>, n: Nat) -> List<&2, R.Inst>:
  List.drop(&2, R.Inst, xs, n)

def zero(xs: List<&2, R.Inst>) -> {drop(xs, 0n) == xs : List<&2, R.Inst>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def drops(xs: List<&2, R.Inst>, +a: Nat, +b: Nat) -> {drop(xs, Nat.add(a, b)) == drop(drop(xs, a), b) : List<&2, R.Inst>}:
  match xs a:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, t} 1n+k:
      drops(t, k, b)

def head(xs: List<&2, R.Inst>, p: Nat) -> {List.get(&2, R.Inst, xs, p) == List.get(&2, R.Inst, drop(xs, p), 0n) : Maybe<&2, R.Inst>}:
  match xs p:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, t} 1n+k:
      head(t, k)

def both(+xs: List<&2, R.Inst>, +ys: List<&2, R.Inst>, +out: List<&2, R.Inst>, +a: Nat, +b: Nat,
    x: {drop(xs, a) == ys : List<&2, R.Inst>}, y: {drop(ys, b) == out : List<&2, R.Inst>}) ->
    {drop(xs, Nat.add(a, b)) == out : List<&2, R.Inst>}:
  %Equal.sym(List<&2, R.Inst>, drop(xs, Nat.add(a, b)), drop(drop(xs, a), b), drops(xs, a, b)) : {_ == out : List<&2, R.Inst>}
  %Equal.sym(List<&2, R.Inst>, drop(xs, a), ys, x) : {drop(_, b) == out : List<&2, R.Inst>}
  y

# Skipping an emitted node's structural width lands on its exact continuation.
def seek(+n: R.Node, +pc: U32, +out: List<&2, R.Inst>) -> {drop(R.emit(n, pc, out), W.width(n)) == out : List<&2, R.Inst>}:
  match n:
    case R.NEmpty{}:
      zero(out)
    case R.NSet{_, _}:
      zero(out)
    case R.NAssert{_}:
      zero(out)
    case R.NCat{+a, +b}:
      +p = (pc + R.size(a) : U32)
      +ys = R.emit(b, p, out)
      both(R.emit(a, pc, ys), ys, out, W.width(a), W.width(b), seek(a, pc, ys), seek(b, p, out))
    case R.NAlt{+a, +b}:
      +l = (pc + 1 : U32)
      +r = (l + R.size(a) + 1 : U32)
      +ys = R.emit(b, r, out)
      +mid = {R.IJmp{(r + R.size(b) : U32)} <> ys : List<&2, R.Inst>}
      both(R.emit(a, l, mid), mid, out, W.width(a), 1n+W.width(b), seek(a, l, mid), seek(b, r, out))
    case R.NPlus{+g, +a}:
      +p = (pc + 1 + R.size(a) : U32)
      +mid = {R.ISplit{Bool.pick(U32, g, pc, p), Bool.pick(U32, g, p, pc)} <> out : List<&2, R.Inst>}
      both(R.emit(a, pc, mid), mid, out, W.width(a), 1n, seek(a, pc, mid), zero(out))
    case R.NQuest{_, +a}:
      seek(a, (pc + 1 : U32), out)
    case R.NGroup{+i, +a}:
      +p = (pc + 1 : U32)
      +mid = {R.ISave{(2 * i + 1 : U32)} <> out : List<&2, R.Inst>}
      both(R.emit(a, p, mid), mid, out, W.width(a), 1n, seek(a, p, mid), zero(out))

def Suffix(+whole: List<&2, R.Inst>, +pc: U32, suffix: List<&2, R.Inst>) -> Data:
  {drop(whole, U32.to_nat(pc)) == suffix : List<&2, R.Inst>}

def step(+whole: List<&2, R.Inst>, +pc: U32, +k: Nat, +dest: U32, +suffix: List<&2, R.Inst>, +tail: List<&2, R.Inst>,
    addr: {U32.to_nat(dest) == Nat.add(U32.to_nat(pc), k) : Nat}, at: Suffix(whole, pc, suffix),
    later: {drop(suffix, k) == tail : List<&2, R.Inst>}) -> Suffix(whole, dest, tail):
  %Equal.sym(Nat, U32.to_nat(dest), Nat.add(U32.to_nat(pc), k), addr) : {drop(whole, _) == tail : List<&2, R.Inst>}
  both(whole, suffix, tail, U32.to_nat(pc), k, at, later)

def leave(+whole: List<&2, R.Inst>, +pc: U32, +n: R.Node, +tail: List<&2, R.Inst>, +limit: Nat,
    +room: N.lt(limit, L.pow2(32n)), +fit: N.le(Nat.add(U32.to_nat(pc), W.width(n)), limit),
    at: Suffix(whole, pc, R.emit(n, pc, tail))) -> Suffix(whole, (pc + R.size(n) : U32), tail):
  +w = W.width(n)
  step(whole, pc, w, (pc + R.size(n) : U32), R.emit(n, pc, tail), tail,
    W.sum(pc, R.size(n), U32.to_nat(pc), w, limit, room, {==}, W.size(n, limit, room, W.right.fit(U32.to_nat(pc), w, limit, fit)), fit),
    at, seek(n, pc, tail))

def advance(+whole: List<&2, R.Inst>, +pc: U32, +i: R.Inst, +tail: List<&2, R.Inst>, +limit: Nat,
    high: N.le(limit, U32.to_nat(4294967295)), inside: N.lt(U32.to_nat(pc), limit), at: Suffix(whole, pc, i <> tail)) ->
    Suffix(whole, (pc + 1 : U32), tail):
  step(whole, pc, 1n, (pc + 1 : U32), i <> tail, tail,
    Equal.trans(Nat, U32.to_nat((pc + 1 : U32)), 1n+U32.to_nat(pc), Nat.add(U32.to_nat(pc), 1n),
      Trie.next(pc, limit, inside, high), Equal.sym(Nat, Nat.add(U32.to_nat(pc), 1n), 1n+U32.to_nat(pc), W.add.one(U32.to_nat(pc)))),
    at, zero(tail))

def fetch(+whole: List<&2, R.Inst>, +pc: U32, +i: R.Inst, +tail: List<&2, R.Inst>, +limit: Nat,
    high: N.le(limit, U32.to_nat(4294967295)), program: N.le(W.length(whole), limit),
    inside: N.lt(U32.to_nat(pc), limit), at: Suffix(whole, pc, i <> tail)) ->
    {R.trie.at(R.Inst, R.trie.from(R.Inst, whole, 0, R.TTip{}), pc) == Some{i} : Maybe<&2, R.Inst>}:
  %Equal.sym(Maybe<&2, R.Inst>, R.trie.at(R.Inst, R.trie.from(R.Inst, whole, 0, R.TTip{}), pc),
    List.get(&2, R.Inst, whole, U32.to_nat(pc)), Trie.from(R.Inst, whole, pc, limit, high, program, inside)) :
    {_ == Some{i} : Maybe<&2, R.Inst>}
  %Equal.sym(Maybe<&2, R.Inst>, List.get(&2, R.Inst, whole, U32.to_nat(pc)),
    List.get(&2, R.Inst, drop(whole, U32.to_nat(pc)), 0n), head(whole, U32.to_nat(pc))) :
    {_ == Some{i} : Maybe<&2, R.Inst>}
  %Equal.sym(List<&2, R.Inst>, drop(whole, U32.to_nat(pc)), i <> tail, at) :
    {List.get(&2, R.Inst, _, 0n) == Some{i} : Maybe<&2, R.Inst>}
  {==}
