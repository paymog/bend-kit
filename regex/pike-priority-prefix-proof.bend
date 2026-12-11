import Base
import ./regex.bend as R
import ./closure-drain-proof.bend as Drain

def attach(st: R.Cl, tail: List<&2, R.Th>) -> R.Cl:
  R.Cl{work, seen, out} = st
  R.Cl{List.append(&2, R.Th, work, tail), seen, out}

def emitted(st: R.Cl) -> List<&2, R.Th>:
  R.Cl{_, _, out} = st
  out

def carry.assert(ok: Bool, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +tail: List<&2, R.Th>,
    +seen: R.Trie<Unit>, +out: List<&2, R.Th>) ->
    {R.close.assert(ok, p, caps, List.append(&2, R.Th, todo, tail), seen, out) ==
      attach(R.close.assert(ok, p, caps, todo, seen, out), tail) : R.Cl}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

def carry(op: Maybe<&2, R.Inst>, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +tail: List<&2, R.Th>,
    +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {R.close.inst(op, p, caps, List.append(&2, R.Th, todo, tail), seen, out, pos, prev, next) ==
      attach(R.close.inst(op, p, caps, todo, seen, out, pos, prev, next), tail) : R.Cl}:
  match op:
    case None{}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.IAssert{k}}:
      carry.assert(R.assert.ok(k, prev, next), p, caps, todo, tail, seen, out)
    case Some{R.ISet{_, _}}:
      {==}
    case Some{R.IMatch{}}:
      {==}

def carry.seen(hit: Bool, +prog: R.Trie<R.Inst>, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +tail: List<&2, R.Th>,
    +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {R.close.seen(hit, prog, p, caps, List.append(&2, R.Th, todo, tail), seen, out, pos, prev, next) ==
      attach(R.close.seen(hit, prog, p, caps, todo, seen, out, pos, prev, next), tail) : R.Cl}:
  match hit:
    case True{}:
      {==}
    case False{}:
      carry(R.trie.at(R.Inst, prog, p), p, caps, todo, tail, R.trie.set(Unit, seen, p, Unit{}), out, pos, prev, next)

def append.assoc(a: List<&2, R.Th>, +b: List<&2, R.Th>, +c: List<&2, R.Th>) ->
    {List.append(&2, R.Th, a, List.append(&2, R.Th, b, c)) == List.append(&2, R.Th, List.append(&2, R.Th, a, b), c) : List<&2, R.Th>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, ys => h <> ys, List.append(&2, R.Th, t, List.append(&2, R.Th, b, c)),
        List.append(&2, R.Th, List.append(&2, R.Th, t, b), c), append.assoc(t, b, c))

def Added(+st: R.Cl, +out: List<&2, R.Th>) -> Data:
  +Sigma<List<&2, R.Th>, added => {emitted(st) == List.append(&2, R.Th, added, out) : List<&2, R.Th>}>

def emit.assert(ok: Bool, +p: U32, caps: List<&2, Maybe<&2, U32>>, todo: List<&2, R.Th>, seen: R.Trie<Unit>, +out: List<&2, R.Th>) ->
    Added(R.close.assert(ok, p, caps, todo, seen, out), out):
  match ok:
    case True{}:
      (Nil{}, {==})
    case False{}:
      (Nil{}, {==})

def emit.inst(op: Maybe<&2, R.Inst>, +p: U32, +caps: List<&2, Maybe<&2, U32>>, todo: List<&2, R.Th>,
    seen: R.Trie<Unit>, +out: List<&2, R.Th>, pos: U32, prev: Maybe<&2, Char>, next: Maybe<&2, Char>) ->
    Added(R.close.inst(op, p, caps, todo, seen, out, pos, prev, next), out):
  match op:
    case None{}:
      (Nil{}, {==})
    case Some{R.IJmp{_}}:
      (Nil{}, {==})
    case Some{R.ISplit{_, _}}:
      (Nil{}, {==})
    case Some{R.ISave{_}}:
      (Nil{}, {==})
    case Some{R.IAssert{k}}:
      emit.assert(R.assert.ok(k, prev, next), p, caps, todo, seen, out)
    case Some{R.ISet{_, _}}:
      ([R.Th{p, caps}], {==})
    case Some{R.IMatch{}}:
      ([R.Th{p, caps}], {==})

def emit.seen(hit: Bool, prog: R.Trie<R.Inst>, +p: U32, caps: List<&2, Maybe<&2, U32>>, todo: List<&2, R.Th>,
    seen: R.Trie<Unit>, +out: List<&2, R.Th>, pos: U32, prev: Maybe<&2, Char>, next: Maybe<&2, Char>) ->
    Added(R.close.seen(hit, prog, p, caps, todo, seen, out, pos, prev, next), out):
  match hit:
    case True{}:
      (Nil{}, {==})
    case False{}:
      emit.inst(R.trie.at(R.Inst, prog, p), p, caps, todo, R.trie.set(Unit, seen, p, Unit{}), out, pos, prev, next)

def emit.step(h: R.Th, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +prog: R.Trie<R.Inst>,
    +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    Added(R.close.step(h, todo, seen, out, prog, pos, prev, next), out):
  R.Th{+p, caps} = h
  emit.seen(Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, p)), prog, p, caps, todo, seen, out, pos, prev, next)

def stack.step(h: R.Th, +todo: List<&2, R.Th>, +tail: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +prog: R.Trie<R.Inst>,
    +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {R.close.step(h, List.append(&2, R.Th, todo, tail), seen, out, prog, pos, prev, next) ==
      attach(R.close.step(h, todo, seen, out, prog, pos, prev, next), tail) : R.Cl}:
  R.Th{+p, caps} = h
  carry.seen(Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, p)), prog, p, caps, todo, tail, seen, out, pos, prev, next)

def extend(+st: R.Cl, +after: R.Cl, +out: List<&2, R.Th>, step: Added(st, out), rest: Added(after, emitted(st))) -> Added(after, out):
  (+a, ea) = step
  (+b, eb) = rest
  (List.append(&2, R.Th, b, a),
    %Equal.sym(List<&2, R.Th>, emitted(after), List.append(&2, R.Th, b, emitted(st)), eb) : {_ == List.append(&2, R.Th, List.append(&2, R.Th, b, a), out) : List<&2, R.Th>};
    %Equal.sym(List<&2, R.Th>, emitted(st), List.append(&2, R.Th, a, out), ea) : {List.append(&2, R.Th, b, _) == List.append(&2, R.Th, List.append(&2, R.Th, b, a), out) : List<&2, R.Th>};
    append.assoc(b, a, out))

def finish.push(f: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +st: R.Cl) ->
    Added(Drain.finish(f, prog, pos, prev, next, st), emitted(st)):
  match f st:
    case 0n R.Cl{_, _, _}:
      (Nil{}, {==})
    case 1n+ +g R.Cl{Nil{}, +seen, +out}:
      (Nil{}, {==})
    case 1n+ +g R.Cl{Con{+h, +todo}, +seen, +out}:
      +changed = R.close.step(h, todo, seen, out, prog, pos, prev, next)
      extend(changed, Drain.finish(g, prog, pos, prev, next, changed), out,
        emit.step(h, todo, seen, out, prog, pos, prev, next), finish.push(g, prog, pos, prev, next, changed))

# Closure finishes one seed's entire epsilon subtree before starting the next.
def prefix(f: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +st: R.Cl, +tail: List<&2, R.Th>) ->
    Added(Drain.finish(f, prog, pos, prev, next, attach(st, tail)), emitted(Drain.finish(f, prog, pos, prev, next, st))):
  match f st:
    case 0n R.Cl{_, _, _}:
      (Nil{}, {==})
    case 1n+ +g R.Cl{Nil{}, +seen, +out}:
      finish.push(1n+g, prog, pos, prev, next, R.Cl{tail, seen, out})
    case 1n+ +g R.Cl{Con{+h, +todo}, +seen, +out}:
      %Equal.sym(R.Cl, R.close.step(h, List.append(&2, R.Th, todo, tail), seen, out, prog, pos, prev, next),
        attach(R.close.step(h, todo, seen, out, prog, pos, prev, next), tail), stack.step(h, todo, tail, seen, out, prog, pos, prev, next)) :
        Added(Drain.finish(g, prog, pos, prev, next, _), emitted(Drain.finish(g, prog, pos, prev, next,
          R.close.step(h, todo, seen, out, prog, pos, prev, next))))
      prefix(g, prog, pos, prev, next, R.close.step(h, todo, seen, out, prog, pos, prev, next), tail)

def reverse.append(xs: List<&2, R.Th>, +ys: List<&2, R.Th>, +acc: List<&2, R.Th>) ->
    {List.reverse.go(&2, R.Th, List.append(&2, R.Th, xs, ys), acc) ==
      List.reverse.go(&2, R.Th, ys, List.reverse.go(&2, R.Th, xs, acc)) : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      reverse.append(t, ys, h <> acc)

def reverse.acc(xs: List<&2, R.Th>, +acc: List<&2, R.Th>, +tail: List<&2, R.Th>) ->
    {List.reverse.go(&2, R.Th, xs, List.append(&2, R.Th, acc, tail)) ==
      List.append(&2, R.Th, List.reverse.go(&2, R.Th, xs, acc), tail) : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      reverse.acc(t, h <> acc, tail)

def output(st: R.Cl) -> {List.reverse(&2, R.Th, emitted(st)) == Drain.output(st) : List<&2, R.Th>}:
  R.Cl{_, _, _} = st
  {==}

def reverse.out(+f: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +st: R.Cl) ->
    {List.reverse(&2, R.Th, emitted(Drain.finish(f, prog, pos, prev, next, st))) == R.close(f, prog, pos, prev, next, st) : List<&2, R.Th>}:
  +done = Drain.finish(f, prog, pos, prev, next, st)
  Equal.trans(List<&2, R.Th>, List.reverse(&2, R.Th, emitted(done)), Drain.output(done), R.close(f, prog, pos, prev, next, st),
    output(done), Drain.finish.out(f, prog, pos, prev, next, st))

def finish.ordered(+f: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +st: R.Cl, +base: R.Cl, change: Added(Drain.finish(f, prog, pos, prev, next, st), emitted(Drain.finish(f, prog, pos, prev, next, base)))) ->
    +Sigma<List<&2, R.Th>, suffix => {R.close(f, prog, pos, prev, next, st) ==
      List.append(&2, R.Th, R.close(f, prog, pos, prev, next, base), suffix) : List<&2, R.Th>}>:
  (+rev, eq) = change
  +e = emitted(Drain.finish(f, prog, pos, prev, next, st))
  +b = emitted(Drain.finish(f, prog, pos, prev, next, base))
  +append = List.append(&2, R.Th, rev, b)
  (List.reverse(&2, R.Th, rev),
    %reverse.out(f, prog, pos, prev, next, st) : {_ == List.append(&2, R.Th, R.close(f, prog, pos, prev, next, base), List.reverse(&2, R.Th, rev)) : List<&2, R.Th>};
    %reverse.out(f, prog, pos, prev, next, base) : {List.reverse(&2, R.Th, e) == List.append(&2, R.Th, _, List.reverse(&2, R.Th, rev)) : List<&2, R.Th>};
    Equal.trans(List<&2, R.Th>, List.reverse(&2, R.Th, e), List.reverse(&2, R.Th, append),
      List.append(&2, R.Th, List.reverse(&2, R.Th, b), List.reverse(&2, R.Th, rev)),
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, xs => List.reverse(&2, R.Th, xs), e, append, eq),
      Equal.trans(List<&2, R.Th>, List.reverse(&2, R.Th, append), List.reverse.go(&2, R.Th, b, List.reverse(&2, R.Th, rev)),
        List.append(&2, R.Th, List.reverse(&2, R.Th, b), List.reverse(&2, R.Th, rev)), reverse.append(rev, b, Nil{}),
        reverse.acc(b, Nil{}, List.reverse(&2, R.Th, rev)))))

def close.prefix(+f: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +xs: List<&2, R.Th>, +tail: List<&2, R.Th>) ->
    +Sigma<List<&2, R.Th>, suffix => {R.close(f, prog, pos, prev, next, R.Cl{List.append(&2, R.Th, xs, tail), R.TTip{}, Nil{}}) ==
      List.append(&2, R.Th, R.close(f, prog, pos, prev, next, R.Cl{xs, R.TTip{}, Nil{}}), suffix) : List<&2, R.Th>}>:
  +st : R.Cl = R.Cl{xs, R.TTip{}, Nil{}}
  finish.ordered(f, prog, pos, prev, next, attach(st, tail), st, prefix(f, prog, pos, prev, next, st, tail))
