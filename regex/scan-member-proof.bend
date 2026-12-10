import Base
import ./regex.bend as R
import ./closure-observe-proof.bend as O
import ./scan-successor-proof.bend as Size
import ./closure-reach-proof.bend as In
import ./dfa-first-proof.bend as Ref
import ./dfa-lead-closure-proof.bend as Cover
import bend-mathlib@0.8.0.0/bool.bend as B

def member(+pc: U32, xs: List<&2, R.Th>) -> Bool:
  List.contains(~U32, ~U32.is_eq, R.vm.pcs(xs), pc)

def present.cons.if(+eq: Bool, +pc: U32, +tail: List<&2, R.Th>) ->
    {List.any.if(_ => member(pc, tail), eq) == (eq || member(pc, tail)) : Bool}:
  match eq:
    case True{}:
      {==}
    case False{}:
      {==}

def present.cons(+pc: U32, +h: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>) ->
    {member(pc, R.Th{h, caps} <> tail) == (U32.is_eq(h, pc) || member(pc, tail)) : Bool}:
  present.cons.if(U32.is_eq(h, pc), pc, tail)

def takes(inst: Maybe<&2, R.Inst>, +pc: U32, +c: U32, +q: U32) -> Bool:
  match inst:
    case Some{R.ISet{neg, set}}:
      Bool.xor(neg, R.items.has(set, c)) && U32.is_eq((pc + 1 : U32), q)
    case _:
      False{}

def advances(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +q: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{R.Th{+pc, _}, tail}:
      takes(R.trie.at(R.Inst, prog, pc), pc, c, q) || advances(tail, prog, c, q)

def result(+xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +q: U32, +next: List<&2, R.Th>) -> Bool:
  Bool.not(O.observed(R.vm.pcs(xs), prog, O.Accept{})) && (member(q, next) || advances(xs, prog, c, q))

def stopped(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +old: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {R.scan(xs, prog, Some{Chr{c}}, True{}, R.Sc{old, best, True{}}) == R.Sc{old, best, True{}} : R.Sc}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, tail}:
      stopped(tail, prog, c, old, best)

def push(hit: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +q: U32, +next: List<&2, R.Th>) ->
    {member(q, Size.items(R.scan.set(hit, pc, caps, next, None{}))) == ((hit && U32.is_eq((pc + 1 : U32), q)) || member(q, next)) : Bool}:
  match hit:
    case True{}:
      present.cons(q, (pc + 1 : U32), caps, next)
    case False{}:
      {==}

def pushed(hit: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +next: List<&2, R.Th>) -> List<&2, R.Th>:
  Size.items(R.scan.set(hit, pc, caps, next, None{}))

def pushing(hit: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +next: List<&2, R.Th>) ->
    {R.scan.set(hit, pc, caps, next, None{}) == R.Sc{pushed(hit, pc, caps, next), None{}, False{}} : R.Sc}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def reorder(a: Bool, +b: Bool, +c: Bool) -> {((b || a) || c) == (a || (b || c)) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def set.round(+hit: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +q: U32,
    +next: List<&2, R.Th>, agree: {member(q, Size.items(R.scan(tail, prog, Some{Chr{c}}, True{}, R.Sc{pushed(hit, pc, caps, next), None{}, False{}}))) ==
      result(tail, prog, c, q, pushed(hit, pc, caps, next)) : Bool}) ->
    {member(q, Size.items(R.scan(tail, prog, Some{Chr{c}}, True{}, R.scan.set(hit, pc, caps, next, None{})))) ==
      (Bool.not(O.observed(R.vm.pcs(tail), prog, O.Accept{})) && (member(q, next) || ((hit && U32.is_eq((pc + 1 : U32), q)) || advances(tail, prog, c, q)))) : Bool}:
  +mid = pushed(hit, pc, caps, next)
  +none = Bool.not(O.observed(R.vm.pcs(tail), prog, O.Accept{}))
  +b = (hit && U32.is_eq((pc + 1 : U32), q))
  +a = member(q, next)
  +d = advances(tail, prog, c, q)
  %Equal.sym(R.Sc, R.scan.set(hit, pc, caps, next, None{}), R.Sc{mid, None{}, False{}}, pushing(hit, pc, caps, next)) :
    {member(q, Size.items(R.scan(tail, prog, Some{Chr{c}}, True{}, _))) == (none && (a || (b || d))) : Bool}
  %Equal.sym(Bool, member(q, Size.items(R.scan(tail, prog, Some{Chr{c}}, True{}, R.Sc{mid, None{}, False{}}))),
    result(tail, prog, c, q, mid), agree) : {_ == (none && (a || (b || d))) : Bool}
  %Equal.sym(Bool, member(q, mid), (b || a), push(hit, pc, caps, q, next)) : {(none && (_ || d)) == (none && (a || (b || d))) : Bool}
  Equal.cong(Bool, Bool, r => none && r, ((b || a) || d), (a || (b || d)), reorder(a, b, d))

# In Boolean mode, a match clears the scan. Otherwise every passing set contributes its successor.
def scan.head(op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>, +prog: R.Trie<R.Inst>,
    +c: U32, +q: U32, +next: List<&2, R.Th>,
    recurse: @r:List<&2, R.Th> -> {member(q, Size.items(R.scan(tail, prog, Some{Chr{c}}, True{}, R.Sc{r, None{}, False{}}))) == result(tail, prog, c, q, r) : Bool}) ->
    {member(q, Size.items(R.scan(tail, prog, Some{Chr{c}}, True{}, R.scan.inst(op, Some{Chr{c}}, True{}, pc, caps, next, None{})))) ==
      (Bool.not(O.probe.inst(O.Accept{}, op, pc) || O.observed(R.vm.pcs(tail), prog, O.Accept{})) &&
        (member(q, next) || (takes(op, pc, c, q) || advances(tail, prog, c, q)))) : Bool}:
  match op:
    case Some{R.IMatch{}}:
      %Equal.sym(R.Sc, R.scan(tail, prog, Some{Chr{c}}, True{}, R.Sc{Nil{}, Some{caps}, True{}}), R.Sc{Nil{}, Some{caps}, True{}},
        stopped(tail, prog, c, Nil{}, Some{caps})) : {member(q, Size.items(_)) == False{} : Bool}
      {==}
    case Some{R.ISet{+neg, +set}}:
      +hit = Bool.xor(neg, R.items.has(set, c))
      set.round(hit, pc, caps, tail, prog, c, q, next, recurse(pushed(hit, pc, caps, next)))
    case Some{R.IJmp{_}}:
      recurse(next)
    case Some{R.ISplit{_, _}}:
      recurse(next)
    case Some{R.ISave{_}}:
      recurse(next)
    case Some{R.IAssert{_}}:
      recurse(next)
    case None{}:
      recurse(next)

def scan(ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +q: U32, +next: List<&2, R.Th>) ->
    {member(q, Size.items(R.scan(ready, prog, Some{Chr{c}}, True{}, R.Sc{next, None{}, False{}}))) == result(ready, prog, c, q, next) : Bool}:
  match ready:
    case Nil{}:
      Equal.sym(Bool, (member(q, next) || False{}), member(q, next), O.right.false(member(q, next)))
    case Con{R.Th{+pc, +caps}, +tail}:
      scan.head(R.trie.at(R.Inst, prog, pc), pc, caps, tail, prog, c, q, next, rest => scan(tail, prog, c, q, rest))

def Witness(+ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +q: U32) -> Data:
  +Sigma<U32, pc => +Sigma<Cover.In(pc, R.vm.pcs(ready)), _ => {takes(R.trie.at(R.Inst, prog, pc), pc, c, q) == True{} : Bool}>>

def lift(+pc: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +q: U32,
    w: Witness(tail, prog, c, q)) -> Witness(R.Th{pc, caps} <> tail, prog, c, q):
  (+other, (in_tail, yes)) = w
  (other, (In.skip(pc, other, R.vm.pcs(tail), in_tail), yes))

def choose(hit: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +tail: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +q: U32,
    exact: {takes(R.trie.at(R.Inst, prog, pc), pc, c, q) == hit : Bool}, yes: {(hit || advances(tail, prog, c, q)) == True{} : Bool},
    next: {advances(tail, prog, c, q) == True{} : Bool} -> Witness(tail, prog, c, q)) -> Witness(R.Th{pc, caps} <> tail, prog, c, q):
  match hit:
    case True{}:
      (pc, (Ref.ref.head(pc, R.vm.pcs(tail)), exact))
    case False{}:
      lift(pc, caps, tail, prog, c, q, next(yes))

def witness(ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +q: U32, yes: {advances(ready, prog, c, q) == True{} : Bool}) ->
    Witness(ready, prog, c, q):
  match ready:
    case Nil{}:
      Empty.absurd(Witness(Nil{}, prog, c, q), B.false_ne_true()(yes))
    case Con{R.Th{+pc, caps}, +tail}:
      choose(takes(R.trie.at(R.Inst, prog, pc), pc, c, q), pc, caps, tail, prog, c, q, {==}, yes, rest => witness(tail, prog, c, q, rest))

def show.head(+pc: U32, +tail: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +q: U32, +other: U32,
    side: {pc == other : U32} | Cover.In(other, R.vm.pcs(tail)), yes: {takes(R.trie.at(R.Inst, prog, other), other, c, q) == True{} : Bool},
    next: Cover.In(other, R.vm.pcs(tail)) -> {advances(tail, prog, c, q) == True{} : Bool}) ->
    {(takes(R.trie.at(R.Inst, prog, pc), pc, c, q) || advances(tail, prog, c, q)) == True{} : Bool}:
  match side:
    case Inl{eq}:
      O.first.true(takes(R.trie.at(R.Inst, prog, pc), pc, c, q), advances(tail, prog, c, q),
        (%Equal.sym(U32, pc, other, eq) : {takes(R.trie.at(R.Inst, prog, _), _, c, q) == True{} : Bool}; yes))
    case Inr{in_tail}:
      O.later.true(takes(R.trie.at(R.Inst, prog, pc), pc, c, q), advances(tail, prog, c, q), next(in_tail))

def show(ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +q: U32, +pc: U32,
    in_ready: Cover.In(pc, R.vm.pcs(ready)), +yes: {takes(R.trie.at(R.Inst, prog, pc), pc, c, q) == True{} : Bool}) ->
    {advances(ready, prog, c, q) == True{} : Bool}:
  match ready:
    case Nil{}:
      in_ready
    case Con{R.Th{+head, _}, +tail}:
      show.head(head, tail, prog, c, q, pc, In.split(U32.is_eq(head, pc), head, pc, R.vm.pcs(tail), {==}, in_ready), yes,
        rest => show(tail, prog, c, q, pc, rest, yes))

def show.witness(+ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +q: U32, w: Witness(ready, prog, c, q)) ->
    {advances(ready, prog, c, q) == True{} : Bool}:
  (+pc, (in_ready, yes)) = w
  show(ready, prog, c, q, pc, in_ready, yes)

def Passed(inst: Maybe<&2, R.Inst>, +pc: U32, +c: U32, +q: U32) -> Data:
  match inst:
    case Some{R.ISet{neg, set}}:
      +Sigma<{Bool.xor(neg, R.items.has(set, c)) == True{} : Bool}, _ => {U32.is_eq((pc + 1 : U32), q) == True{} : Bool}>
    case _:
      Empty

def and.true(a: Bool, +b: Bool, yes: {(a && b) == True{} : Bool}) -> +Sigma<{a == True{} : Bool}, _ => {b == True{} : Bool}>:
  match a:
    case True{}:
      ({==}, yes)
    case False{}:
      Empty.absurd(+Sigma<{False{} == True{} : Bool}, _ => {b == True{} : Bool}>, B.false_ne_true()(yes))

def passed(inst: Maybe<&2, R.Inst>, +pc: U32, +c: U32, +q: U32, yes: {takes(inst, pc, c, q) == True{} : Bool}) ->
    Passed(inst, pc, c, q):
  match inst:
    case Some{R.ISet{neg, set}}:
      and.true(Bool.xor(neg, R.items.has(set, c)), U32.is_eq((pc + 1 : U32), q), yes)
    case Some{R.IJmp{_}}:
      B.false_ne_true()(yes)
    case Some{R.ISplit{_, _}}:
      B.false_ne_true()(yes)
    case Some{R.ISave{_}}:
      B.false_ne_true()(yes)
    case Some{R.IAssert{_}}:
      B.false_ne_true()(yes)
    case Some{R.IMatch{}}:
      B.false_ne_true()(yes)
    case None{}:
      B.false_ne_true()(yes)

def present(+ready: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: U32, +q: U32,
    miss: {O.observed(R.vm.pcs(ready), prog, O.Accept{}) == False{} : Bool}) ->
    {member(q, Size.items(R.scan(ready, prog, Some{Chr{c}}, True{}, R.Sc{Nil{}, None{}, False{}}))) == advances(ready, prog, c, q) : Bool}:
  +f = O.observed(R.vm.pcs(ready), prog, O.Accept{})
  +res = advances(ready, prog, c, q)
  +out = member(q, Size.items(R.scan(ready, prog, Some{Chr{c}}, True{}, R.Sc{Nil{}, None{}, False{}})))
  Equal.trans(Bool, out, result(ready, prog, c, q, Nil{}), res, scan(ready, prog, c, q, Nil{}),
    (%Equal.sym(Bool, f, False{}, miss) : {(Bool.not(_) && res) == res : Bool}; {==}))
