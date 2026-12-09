import Base
import ./regex.bend as R
import ../encoding/utf8-arithmetic-proof.bend as U
import bend-mathlib@0.8.0.0/bool.bend as B

def set.hits(c: Maybe<&2, Char>, +neg: Bool, items: List<&2, R.Item>) -> Bool:
  match c:
    case None{}:
      False{}
    case Some{Chr{+x}}:
      Bool.xor(neg, R.items.has(items, x))

def starts.at(xs: List<&2, R.Inst>, c: Maybe<&2, Char>) -> Bool:
  match c:
    case None{}:
      False{}
    case Some{Chr{+x}}:
      R.starts(xs, x)

# Every covered PC either stays inside the cover or cannot pass this char.
def In(+pc: U32, pcs: List<&2, U32>) -> Data:
  {List.contains(~U32, ~U32.is_eq, pcs, pc) == True{} : Bool}

def Row(inst: Maybe<&2, R.Inst>, +pc: U32, +pcs: List<&2, U32>, +c: Maybe<&2, Char>) -> Data:
  match inst:
    case None{}:
      Unit
    case Some{R.IJmp{x}}:
      In(x, pcs)
    case Some{R.ISplit{x, y}}:
      +Sigma<In(x, pcs), _ => In(y, pcs)>
    case Some{R.ISave{_}}:
      In((pc + 1 : U32), pcs)
    case Some{R.IAssert{_}}:
      In((pc + 1 : U32), pcs)
    case Some{R.ISet{neg, items}}:
      {set.hits(c, neg, items) == False{} : Bool}
    case Some{R.IMatch{}}:
      Empty

def Rows(xs: List<&2, U32>, +pcs: List<&2, U32>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+pc, t}:
      +Sigma<Row(R.trie.at(R.Inst, prog, pc), pc, pcs, c), _ => Rows(t, pcs, prog, c)>

def row.head(hit: Bool, +pc: U32, +h: U32, +t: List<&2, U32>, +pcs: List<&2, U32>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>,
    exact: {U32.is_eq(h, pc) == hit : Bool}, member: {List.any.if(u => List.contains(~U32, ~U32.is_eq, t, pc), hit) == True{} : Bool},
    proof: Row(R.trie.at(R.Inst, prog, h), h, pcs, c), rest: In(pc, t) -> Row(R.trie.at(R.Inst, prog, pc), pc, pcs, c)) ->
    Row(R.trie.at(R.Inst, prog, pc), pc, pcs, c):
  match hit:
    case True{}:
      %U.eq.word(h, pc, exact) : Row(R.trie.at(R.Inst, prog, _), _, pcs, c)
      proof
    case False{}:
      rest(member)

def row(xs: List<&2, U32>, +pcs: List<&2, U32>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +pc: U32, member: In(pc, xs), rows: Rows(xs, pcs, prog, c)) ->
    Row(R.trie.at(R.Inst, prog, pc), pc, pcs, c):
  match xs:
    case Nil{}:
      Empty.absurd(Row(R.trie.at(R.Inst, prog, pc), pc, pcs, c), B.false_ne_true()(member))
    case Con{+h, +t}:
      (head, tail) = rows
      row.head(U32.is_eq(h, pc), pc, h, t, pcs, prog, c, {==}, member, head, m => row(t, pcs, prog, c, pc, m, tail))

def Threads(xs: List<&2, R.Th>, +pcs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{R.Th{pc, _}, t}:
      +Sigma<In(pc, pcs), _ => Threads(t, pcs)>

def pending(st: R.Cl, +pcs: List<&2, U32>) -> Data:
  R.Cl{todo, _, out} = st
  +Sigma<Threads(todo, pcs), _ => Threads(out, pcs)>

def reverse(xs: List<&2, R.Th>, +acc: List<&2, R.Th>, +pcs: List<&2, U32>, proof: Threads(xs, pcs), done: Threads(acc, pcs)) ->
    Threads(List.reverse.go(&2, R.Th, xs, acc), pcs):
  match xs:
    case Nil{}:
      done
    case Con{+h, t}:
      R.Th{+pc, +caps} = h
      (head, tail) = proof
      reverse(t, R.Th{pc, caps} <> acc, pcs, tail, (head, done))

def assert(ok: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    +pcs: List<&2, U32>, proof: In((pc + 1 : U32), pcs), waiting: Threads(todo, pcs), done: Threads(out, pcs)) ->
    pending(R.close.assert(ok, pc, caps, todo, seen, out), pcs):
  match ok:
    case False{}:
      (waiting, done)
    case True{}:
      ((proof, waiting), done)

def close.inst(inst: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>, +pcs: List<&2, U32>, member: In(pc, pcs), proof: Row(inst, pc, pcs, c),
    waiting: Threads(todo, pcs), done: Threads(out, pcs)) ->
    pending(R.close.inst(inst, pc, caps, todo, seen, out, pos, prev, c), pcs):
  match inst:
    case None{}:
      (waiting, done)
    case Some{R.IJmp{_}}:
      ((proof, waiting), done)
    case Some{R.ISplit{_, _}}:
      (a, b) = proof
      ((a, (b, waiting)), done)
    case Some{R.ISave{_}}:
      ((proof, waiting), done)
    case Some{R.IAssert{k}}:
      assert(R.assert.ok(k, prev, c), pc, caps, todo, seen, out, pcs, proof, waiting, done)
    case Some{R.ISet{_, _}}:
      (waiting, (member, done))
    case Some{R.IMatch{}}:
      match proof:

def close.seen(hit: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>, +pcs: List<&2, U32>, +member: In(pc, pcs),
    rows: Rows(pcs, pcs, prog, c), waiting: Threads(todo, pcs), done: Threads(out, pcs)) ->
    pending(R.close.seen(hit, prog, pc, caps, todo, seen, out, pos, prev, c), pcs):
  match hit:
    case True{}:
      (waiting, done)
    case False{}:
      close.inst(R.trie.at(R.Inst, prog, pc), pc, caps, todo, R.trie.set(Unit, seen, pc, Unit{}), out, pos, prev, c, pcs,
        member, row(pcs, pcs, prog, c, pc, member, rows), waiting, done)

def close(f: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>, +st: R.Cl, +pcs: List<&2, U32>,
    +rows: Rows(pcs, pcs, prog, c), ok: pending(st, pcs)) -> Threads(R.close(f, prog, pos, prev, c, st), pcs):
  match f:
    case 0n:
      R.Cl{_, _, +out} = st
      (_, done) = ok
      reverse(out, Nil{}, pcs, done, Unit{})
    case 1n+g:
      match st:
        case R.Cl{Nil{}, _, +out}:
          (_, done) = ok
          reverse(out, Nil{}, pcs, done, Unit{})
        case R.Cl{Con{R.Th{+pc, +caps}, +todo}, +seen, +out}:
          ((member, waiting), done) = ok
          +hit = Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, pc))
          +next = R.close.seen(hit, prog, pc, caps, todo, seen, out, pos, prev, c)
          close(g, prog, pos, prev, c, next, pcs, rows, close.seen(hit, pc, caps, todo, seen, out, prog, pos, prev, c, pcs, member, rows, waiting, done))

def scan.set(c: Maybe<&2, Char>, +neg: Bool, +items: List<&2, R.Item>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>,
    proof: {set.hits(c, neg, items) == False{} : Bool}) ->
    {R.scan.char(c, neg, items, pc, caps, Nil{}, None{}) == R.Sc{Nil{}, None{}, False{}} : R.Sc}:
  match c:
    case None{}:
      {==}
    case Some{Chr{+x}}:
      %Equal.sym(Bool, Bool.xor(neg, R.items.has(items, x)), False{}, proof) :
        {R.scan.set(_, pc, caps, Nil{}, None{}) == R.Sc{Nil{}, None{}, False{}} : R.Sc}
      {==}

def scan.inst(inst: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +c: Maybe<&2, Char>, +any: Bool, +pcs: List<&2, U32>,
    proof: Row(inst, pc, pcs, c)) ->
    {R.scan.inst(inst, c, any, pc, caps, Nil{}, None{}) == R.Sc{Nil{}, None{}, False{}} : R.Sc}:
  match inst:
    case None{}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.IAssert{_}}:
      {==}
    case Some{R.ISet{+neg, +items}}:
      scan.set(c, neg, items, pc, caps, proof)
    case Some{R.IMatch{}}:
      match proof:

def scan(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +any: Bool, +pcs: List<&2, U32>,
    +rows: Rows(pcs, pcs, prog, c), covered: Threads(xs, pcs)) ->
    {R.scan(xs, prog, c, any, R.Sc{Nil{}, None{}, False{}}) == R.Sc{Nil{}, None{}, False{}} : R.Sc}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+pc, +caps}, +t}:
      (head, tail) = covered
      +inst = R.trie.at(R.Inst, prog, pc)
      %Equal.sym(R.Sc, R.scan.inst(inst, c, any, pc, caps, Nil{}, None{}), R.Sc{Nil{}, None{}, False{}},
        scan.inst(inst, pc, caps, c, any, pcs, row(pcs, pcs, prog, c, pc, head, rows))) :
        {R.scan(t, prog, c, any, _) == R.Sc{Nil{}, None{}, False{}} : R.Sc}
      scan(t, prog, c, any, pcs, rows, tail)

# A closed cover rooted at pc zero is independent of traversal order, visited
# representation, assertion context and how much epsilon-closure fuel is left.
def seed(+prog: R.Trie<R.Inst>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>, +any: Bool,
    +init: List<&2, Maybe<&2, U32>>, +pcs: List<&2, U32>, root: In(0, pcs), +rows: Rows(pcs, pcs, prog, c)) ->
    {R.scan(R.close(fuel, prog, pos, prev, c, R.Cl{[R.Th{0, init}], R.TTip{}, Nil{}}), prog, c, any, R.Sc{Nil{}, None{}, False{}}) ==
      R.Sc{Nil{}, None{}, False{}} : R.Sc}:
  +st : R.Cl = R.Cl{[R.Th{0, init}], R.TTip{}, Nil{}}
  +ths = R.close(fuel, prog, pos, prev, c, st)
  scan(ths, prog, c, any, pcs, rows, close(fuel, prog, pos, prev, c, st, pcs, rows, ((root, Unit{}), Unit{})))
