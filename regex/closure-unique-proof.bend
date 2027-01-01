import Base
import ./regex.bend as R
import ./capture-first-proof.bend as First
import ./closure-budget-proof.bend as Mark
import ./closure-graph-proof.bend as G
import ./trie-lookup-proof.bend as Trie
import ../bytes/decimal-proof.bend as Decimal
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/bool.bend as B

def found(+t: R.Trie<Unit>, +here: Bool, +left: Bool, +n: U32) -> Data:
  {Maybe.is_some(&2, Unit, R.trie.get(Unit, t, here, left, n)) == True{} : Bool}

def after.node(putHere: Bool, putLeft: Bool, getHere: Bool, getLeft: Bool, +f: Nat,
    +v: Maybe<&2, Unit>, +lo: R.Trie<Unit>, +hi: R.Trie<Unit>, +wn: U32, +rn: U32,
    keepLo: found(lo, Trie.here(U32.shr(rn)), Trie.left(U32.shr(rn)), U32.shr(rn)) ->
      found(R.trie.put(Unit, f, lo, Trie.here(U32.shr(wn)), Trie.left(U32.shr(wn)), U32.shr(wn), Unit{}), Trie.here(U32.shr(rn)), Trie.left(U32.shr(rn)), U32.shr(rn)),
    keepHi: found(hi, Trie.here(U32.shr(rn)), Trie.left(U32.shr(rn)), U32.shr(rn)) ->
      found(R.trie.put(Unit, f, hi, Trie.here(U32.shr(wn)), Trie.left(U32.shr(wn)), U32.shr(wn), Unit{}), Trie.here(U32.shr(rn)), Trie.left(U32.shr(rn)), U32.shr(rn)),
    has: found(R.TNode{v, lo, hi}, getHere, getLeft, rn)) ->
    found(R.trie.put(Unit, 1n+f, R.TNode{v, lo, hi}, putHere, putLeft, wn, Unit{}), getHere, getLeft, rn):
  match putHere putLeft getHere getLeft:
    case True{} _ True{} _:
      {==}
    case True{} _ False{} True{}:
      has
    case True{} _ False{} False{}:
      has
    case False{} True{} True{} _:
      has
    case False{} False{} True{} _:
      has
    case False{} True{} False{} True{}:
      keepLo(has)
    case False{} True{} False{} False{}:
      has
    case False{} False{} False{} True{}:
      has
    case False{} False{} False{} False{}:
      keepHi(has)

# Adding a visited PC never clears a mark, even at the excluded top key.
def kept(f: Nat, +t: R.Trie<Unit>, +wh: Bool, +wl: Bool, +wn: U32, +rh: Bool, +rl: Bool, +rn: U32,
    has: found(t, rh, rl, rn)) -> found(R.trie.put(Unit, f, t, wh, wl, wn, Unit{}), rh, rl, rn):
  match f t:
    case 0n _:
      has
    case 1n+rest R.TTip{}:
      Empty.absurd(found(R.trie.put(Unit, 1n+rest, R.TTip{}, wh, wl, wn, Unit{}), rh, rl, rn), B.false_ne_true()(has))
    case 1n+ +rest R.TNode{+v, +lo, +hi}:
      +w = U32.shr(wn)
      +r = U32.shr(rn)
      after.node(wh, wl, rh, rl, rest, v, lo, hi, wn, rn,
        a => kept(rest, lo, Trie.here(w), Trie.left(w), w, Trie.here(r), Trie.left(r), r, a),
        a => kept(rest, hi, Trie.here(w), Trie.left(w), w, Trie.here(r), Trie.left(r), r, a), has)

def mark.kept(+seen: R.Trie<Unit>, +p: U32, +q: U32, has: {Mark.marked(seen, q) == True{} : Bool}) ->
    {Mark.marked(R.trie.set(Unit, seen, p, Unit{}), q) == True{} : Bool}:
  +w = (p + 1 : U32)
  +r = (q + 1 : U32)
  kept(32n, seen, Trie.here(w), Trie.left(w), w, Trie.here(r), Trie.left(r), r, has)

def Marked(xs: List<&2, U32>, +seen: R.Trie<Unit>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{q, t}:
      +Sigma<{Mark.marked(seen, q) == True{} : Bool}, _ => Marked(t, seen)>

def Distinct(xs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{p, t}:
      +Sigma<{List.contains(~U32, ~U32.is_eq, t, p) == False{} : Bool}, _ => Distinct(t)>

def Ready(st: G.Walk) -> Data:
  G.Walk{_, seen, out} = st
  +Sigma<Marked(out, seen), _ => Distinct(out)>

def marked.kept(xs: List<&2, U32>, +seen: R.Trie<Unit>, +p: U32, proof: Marked(xs, seen)) ->
    Marked(xs, R.trie.set(Unit, seen, p, Unit{})):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+q, t}:
      (h, tail) = proof
      (mark.kept(seen, p, q, h), marked.kept(t, seen, p, tail))

def absent.head(same: Bool, +p: U32, +q: U32, +t: List<&2, U32>, +seen: R.Trie<Unit>, eq: {U32.is_eq(q, p) == same : Bool},
    head: {Mark.marked(seen, q) == True{} : Bool}, no: {Mark.marked(seen, p) == False{} : Bool}, tail: {List.contains(~U32, ~U32.is_eq, t, p) == False{} : Bool}) ->
    {List.any.if(_ => List.contains(~U32, ~U32.is_eq, t, p), same) == False{} : Bool}:
  match same:
    case False{}:
      tail
    case True{}:
      +wrong = Equal.trans(Bool, True{}, Mark.marked(seen, p), False{},
        Equal.sym(Bool, Mark.marked(seen, p), True{}, (%Word.eq.word(q, p, eq) : {Mark.marked(seen, _) == True{} : Bool}; head)), no)
      wrong

def absent(xs: List<&2, U32>, +seen: R.Trie<Unit>, +p: U32, +no: {Mark.marked(seen, p) == False{} : Bool}, marked: Marked(xs, seen)) ->
    {List.contains(~U32, ~U32.is_eq, xs, p) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+q, +t}:
      (head, tail) = marked
      absent.head(U32.is_eq(q, p), p, q, t, seen, {==}, head, no, absent(t, seen, p, no, tail))

def terminal.key(+prog: R.Trie<R.Inst>, +p: U32, yes: {G.terminal(R.trie.at(R.Inst, prog, p)) == True{} : Bool}, top: {p == 4294967295 : U32}) -> Empty:
  +foundTop : {G.terminal(R.trie.at(R.Inst, prog, 4294967295)) == True{} : Bool} =
    (%top : {G.terminal(R.trie.at(R.Inst, prog, _)) == True{} : Bool}; yes)
  B.false_ne_true()((%First.zero.key(R.Inst, prog) : {G.terminal(_) == True{} : Bool}; foundTop))

def marked.new(+p: U32, +seen: R.Trie<Unit>, key: Trie.BelowTop(p)) ->
    {Mark.marked(R.trie.set(Unit, seen, p, Unit{}), p) == True{} : Bool}:
  +witness = Trie.make.key(p, key)
  %Equal.sym(Maybe<&2, Unit>, R.trie.at(Unit, R.trie.set(Unit, seen, p, Unit{}), p),
    Bool.pick(Maybe<&2, Unit>, U32.is_eq(p, p), Some{Unit{}}, R.trie.at(Unit, seen, p)), Trie.lookup.certified(Unit, seen, p, p, Unit{}, witness, witness)) :
    {Maybe.is_some(&2, Unit, _) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(p, p), True{}, Decimal.eq_refl(p)) :
    {Maybe.is_some(&2, Unit, Bool.pick(Maybe<&2, Unit>, _, Some{Unit{}}, R.trie.at(Unit, seen, p))) == True{} : Bool}
  {==}

def expand(emit: Bool, +p: U32, +prog: R.Trie<R.Inst>, +seen: R.Trie<Unit>, +out: List<&2, U32>,
    yes: {G.terminal(R.trie.at(R.Inst, prog, p)) == emit : Bool}, fresh: {Mark.marked(seen, p) == False{} : Bool},
    +marked: Marked(out, seen), uniq: Distinct(out)) ->
    Ready(G.Walk{Nil{}, R.trie.set(Unit, seen, p, Unit{}), G.emit(emit, p, out)}):
  match emit:
    case False{}:
      (marked.kept(out, seen, p, marked), uniq)
    case True{}:
      ((marked.new(p, seen, terminal.key(prog, p, yes)), marked.kept(out, seen, p, marked)), (absent(out, seen, p, fresh, marked), uniq))

def visit(hit: Bool, g: G.Graph, +p: U32, +todo: List<&2, U32>, +seen: R.Trie<Unit>, +out: List<&2, U32>, test: {Mark.marked(seen, p) == hit : Bool},
    proof: Ready(G.Walk{p <> todo, seen, out})) -> Ready(G.visit(hit, g, p, todo, seen, out)):
  match hit g:
    case True{} _:
      proof
    case False{} G.Graph{+prog, _, _}:
      (marks, uniq) = proof
      expand(G.terminal(R.trie.at(R.Inst, prog, p)), p, prog, seen, out, {==}, test, marks, uniq)

def walk(fuel: Nat, +g: G.Graph, st: G.Walk, ready: Ready(st)) -> Ready(G.run(fuel, g, st)):
  match fuel st:
    case 0n _:
      ready
    case 1n+_ G.Walk{Nil{}, _, _}:
      ready
    case 1n+ +f G.Walk{Con{+p, +t}, +seen, +out}:
      +hit = Mark.marked(seen, p)
      walk(f, g, G.visit(hit, g, p, t, seen, out), visit(hit, g, p, t, seen, out, {==}, ready))

def distinct(st: G.Walk, cert: Ready(st)) -> Distinct(G.raw(st)):
  G.Walk{_, _, _} = st
  (_, proof) = cert
  proof

def fresh(+f: Nat, +g: G.Graph, +todo: List<&2, U32>) ->
    Distinct(G.raw(G.run(f, g, G.Walk{todo, R.TTip{}, Nil{}}))):
  +st = {G.Walk{todo, R.TTip{}, Nil{}} : G.Walk}
  distinct(G.run(f, g, st), walk(f, g, st, (Unit{}, Unit{})))
