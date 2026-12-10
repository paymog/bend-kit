import Base
import ./regex.bend as R
import ./capture-spin-proof.bend as Spin
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-idle-proof.bend as Idle
import ./byte-position-proof.bend as Position
import ./byte-skip-cursor-proof.bend as Cursor
import ./dfa-byte-loop-proof.bend as Loop
import ./utf8-aligned-proof.bend as Align
import ./dfa-byte-search-proof.bend as Search
import ./utf8-cursor-proof.bend as Decode
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-arithmetic-proof.bend as Word
import ../encoding/utf8-spec.bend as S
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def env(+src: Input.Source, +tab: T.Tree<R.Tr>, +id: U32, +cap: U32) -> Spin.Env:
  Spin.Env{Idle.tree(Input.source.whole(src)), tab, Input.source.len(src), id, cap}

def Ready(+src: Input.Source, +s: String, +p: U32, +i: U32) -> Type:
  Input.At(Input.source.whole(src), s, p, i) &
    Align.Ready(Input.source.whole(src), s, T.reify(U32, Idle.tree(Input.source.whole(src))), Input.source.len(src), p, i)

def Interior(+tab: T.Tree<R.Tr>, +id: U32, +cap: U32, +c: U32, +tail: String) -> Data:
  +Sigma<Spin.CellHit(tab, id, cap, c), _ => {String.is_empty(tail) == False{} : Bool}>

def Crossed(n: Nat, s: String, +tab: T.Tree<R.Tr>, +id: U32, +cap: U32) -> Data:
  match n s:
    case 0n _:
      Unit
    case 1n+_ SNil{}:
      Empty
    case 1n+f SCon{Chr{+c}, +tail}:
      +Sigma<Interior(tab, id, cap, c, tail), _ => Crossed(f, tail, tab, id, cap)>

def AlignedPrefix(+n: Nat, +src: Input.Source, +s: String, +p: U32, +i: U32, +tab: T.Tree<R.Tr>, +id: U32, +cap: U32) -> Type:
  Crossed(n, s, tab, id, cap) & Ready(src, String.drop(s, n), Packed.advance(n, p), Packed.advance(n, i))

def succ.le.plus3(+n: Nat) -> N.le(1n+n, Nat.add(n, 3n)):
  %N.add_comm(3n, n) : N.le(1n+n, _)
  N.succ_le_succ(n, 2n+n, (%N.add_comm(n, 2n) : N.le(n, _); N.le_add_right(n, 2n)))

def len.small(+len: U32, +n: Nat, +limit: Nat, size: {U32.to_nat(len) == n : Nat},
    bytes: N.lt(Nat.add(n, 3n), limit)) -> N.lt(1n+U32.to_nat(len), limit):
  %Equal.sym(Nat, U32.to_nat(len), n, size) : N.lt(1n+_, limit)
  N.lt_of_le_of_lt(1n+n, Nat.add(n, 3n), limit, succ.le.plus3(n), bytes)

def len.step(+len: U32, +limit: Nat, fit: N.le(limit, L.pow2(32n)), small: N.lt(1n+U32.to_nat(len), limit)) ->
    {U32.to_nat((len + 1 : U32)) == 1n+U32.to_nat(len) : Nat}:
  Packed.add_one_nat(len, N.lt_of_lt_of_le(1n+U32.to_nat(len), limit, L.pow2(32n), small, fit))

def len.succ(src: Input.Source, bounds: Input.Bound(src)) ->
    {U32.to_nat((Input.source.len(src) + 1 : U32)) == 1n+U32.to_nat(Input.source.len(src)) : Nat}:
  Input.Source{+whole, +len, +limit} = src
  (fit, (bytes, (_, (size, _)))) = bounds
  len.step(len, limit, fit, len.small(len, String.length(S.encode(whole)), limit, size, bytes))

def end.absurd(+src: Input.Source, +p: U32, +i: U32, +bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), SNil{}, p, i),
    more: {U32.is_lt((i + 1 : U32), Input.source.len(src)) == True{} : Bool}) -> Empty:
  +len = Input.source.len(src)
  eq = Position.end(src, p, i, bounds, at)
  strict0 = Word.lt.nat((i + 1 : U32), len, more)
  +bad : N.lt(U32.to_nat((len + 1 : U32)), U32.to_nat(len)) =
    (%Equal.sym(U32, len, i, eq) : N.lt(U32.to_nat((_ + 1 : U32)), U32.to_nat(len)); strict0)
  +k = U32.to_nat(len)
  +strict : N.lt(1n+k, k) = (%len.succ(src, bounds) : N.lt(_, k); bad)
  N.lt_irrefl(k)(N.lt_trans(k, 1n+k, k, N.lt_succ_self(k), strict))

def at.next(src: Input.Source, +c: U32, +s: String, +p: U32, +i: U32, bounds: Input.Bound(src),
    at: Input.At(Input.source.whole(src), SCon{Chr{c}, s}, p, i), width: {R.u8w(c) == 1 : U32}) ->
    Input.At(Input.source.whole(src), s, (p + 1 : U32), (i + 1 : U32)):
  Input.Source{+whole, _, +limit} = src
  (fit, (bytes, (code, _))) = bounds
  %width : Input.At(whole, s, (p + 1 : U32), (i + _ : U32))
  Input.at.idle(whole, s, (p + 1 : U32), (i + R.u8w(c) : U32), c,
    Input.advance(whole, c, s, p, i, limit, fit, bytes, code, at))

def hit.ascii(+tab: T.Tree<R.Tr>, +id: U32, +cap: U32, +c: U32, +b: U32, same: {c == b : U32}, hit: Spin.CellHit(tab, id, cap, b)) ->
    Spin.CellHit(tab, id, cap, c):
  %Equal.sym(U32, c, b, same) : Spin.CellHit(tab, id, cap, _)
  hit

def nonterminal(+src: Input.Source, s: String, +p: U32, +i: U32, bounds: Input.Bound(src),
    at: Input.At(Input.source.whole(src), s, p, i), more: {U32.is_lt(i, Input.source.len(src)) == True{} : Bool}) ->
    {String.is_empty(s) == False{} : Bool}:
  match s:
    case SNil{}:
      +test = U32.is_lt(i, Input.source.len(src))
      Empty.absurd({True{} == False{} : Bool},
        B.false_ne_true()(Equal.trans(Bool, False{}, test, True{}, Equal.sym(Bool, test, False{}, Loop.eof.flag(src, p, i, bounds, at)), more)))
    case SCon{_, _}:
      {==}

def next(+src: Input.Source, +c: U32, +s: String, +p: U32, +i: U32, +tab: T.Tree<R.Tr>, +id: U32, +cap: U32,
    +bounds: Input.Bound(src), ready: Ready(src, SCon{Chr{c}, s}, p, i), yes: Spin.Yes(env(src, tab, id, cap), i)) ->
    Interior(tab, id, cap, c, s) & Ready(src, s, (p + 1 : U32), (i + 1 : U32)):
  (+at, (+d, (read, (_, (+w, (here, (_, (+d2, (read2, (head2, rest)))))))))) = ready
  (more, (+ascii, (row, cell))) = yes
  +whole = Input.source.whole(src)
  +len = Input.source.len(src)
  +tree = Idle.tree(whole)
  +b = Packed.peek(tree, i)
  +lhs = {R.Dc{c, w} : R.Dc}
  +rhs = {R.Dc{b, 1} : R.Dc}
  +eq = Equal.trans(R.Dc, lhs, d, rhs, Equal.sym(R.Dc, d, lhs, here), Cursor.arrival(tree, len, i, d, rhs, read,
    Decode.ascii(tree, len, i, b, ascii, Loop.next.flag(src, c, s, p, i, bounds, at), {==})))
  +same = Equal.cong(R.Dc, U32, R.dc.c, lhs, rhs, eq)
  +wc = Equal.cong(R.Dc, U32, R.dc.w, lhs, rhs, eq)
  +width : {R.u8w(c) == 1 : U32} =
    (%Equal.sym(U32, c, b, same) : {R.u8w(_) == 1 : U32}; Search.ascii.width(b, ascii))
  +at2 = at.next(src, c, s, p, i, bounds, at, width)
  ((hit.ascii(tab, id, cap, c, b, same, (ascii, (row, cell))),
    nonterminal(src, s, (p + 1 : U32), (i + 1 : U32), bounds, at2, more)),
    (at2, (%wc : Align.Ready(whole, s, T.reify(U32, tree), len, (p + 1 : U32), (i + _ : U32));
        (d2, (read2, (head2, rest))))))

def at.end(+n: Nat, +src: Input.Source, +p: U32, +i: U32, +tab: T.Tree<R.Tr>, +id: U32, +cap: U32,
    bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), SNil{}, p, i), yes: Spin.Yes(env(src, tab, id, cap), i)) ->
    AlignedPrefix(1n+n, src, SNil{}, p, i, tab, id, cap):
  (more, _) = yes
  Empty.absurd(AlignedPrefix(1n+n, src, SNil{}, p, i, tab, id, cap), end.absurd(src, p, i, bounds, at, more))

def prepend(+n: Nat, +src: Input.Source, +s: String, +c: U32, +p: U32, +i: U32, +tab: T.Tree<R.Tr>, +id: U32, +cap: U32,
    head: Interior(tab, id, cap, c, s), tail: AlignedPrefix(n, src, s, (p + 1 : U32), (i + 1 : U32), tab, id, cap)) ->
    AlignedPrefix(1n+n, src, SCon{Chr{c}, s}, p, i, tab, id, cap):
  (entries, out) = tail
  ((head, entries), out)

def continue(+n: Nat, +src: Input.Source, +s: String, +c: U32, +p: U32, +i: U32, +tab: T.Tree<R.Tr>, +id: U32, +cap: U32,
    step: Interior(tab, id, cap, c, s) & Ready(src, s, (p + 1 : U32), (i + 1 : U32)),
    tail: Ready(src, s, (p + 1 : U32), (i + 1 : U32)) -> AlignedPrefix(n, src, s, (p + 1 : U32), (i + 1 : U32), tab, id, cap)) ->
    AlignedPrefix(1n+n, src, SCon{Chr{c}, s}, p, i, tab, id, cap):
  (entry, moved) = step
  prepend(n, src, s, c, p, i, tab, id, cap, entry, tail(moved))

def prefix(+n: Nat, +src: Input.Source, +s: String, +p: U32, +i: U32, +tab: T.Tree<R.Tr>, +id: U32, +cap: U32,
    +bounds: Input.Bound(src), ready: Ready(src, s, p, i), passes: Spin.Prefix(n, env(src, tab, id, cap), i)) ->
    AlignedPrefix(n, src, s, p, i, tab, id, cap):
  match n s:
    case 0n SNil{}:
      (Unit{}, ready)
    case 0n SCon{_, _}:
      (Unit{}, ready)
    case 1n+f SNil{}:
      (at, _) = ready
      (one, _) = passes
      at.end(f, src, p, i, tab, id, cap, bounds, at, Spin.consumed(env(src, tab, id, cap), i, one))
    case 1n+ +f SCon{Chr{+c}, +tail}:
      (one, later) = passes
      continue(f, src, tail, c, p, i, tab, id, cap, next(src, c, tail, p, i, tab, id, cap, bounds, ready, Spin.consumed(env(src, tab, id, cap), i, one)),
        moved => prefix(f, src, tail, (p + 1 : U32), (i + 1 : U32), tab, id, cap, bounds, moved, later))

def qa(+src: Input.Source, +tab: T.Tree<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +id: U32, +i: U32,
    d: R.Dc, st: R.Qst) -> R.Qa:
  R.Qa{T.reify(U32, Idle.tree(Input.source.whole(src))), T.reify(R.Tr, tab), keys, n, id, i, d, st, False{}}

def not.false(b: Bool, no: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, B.true_ne_false()(no))
    case True{}:
      {==}

def decoded(moved: Bool, +src: Input.Source, +tab: T.Tree<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +id: U32,
    +i: U32, +j: U32, +d: R.Dc, +next: R.Dc, -st: R.Qst, +exact: {U32.is_ne(j, i) == moved : Bool},
    old: Input.Read(src, i, d), read: Input.Read(src, j, next)) ->
    {R.qa.spin.at(Spin.finish(env(src, tab, id, 0), j), i, Input.source.len(src), keys, n, id, d, st) ==
      qa(src, tab, keys, n, id, j, next, st) : R.Qa}:
  match moved src:
    case True{} Input.Source{+whole, +len, +limit}:
      +src = {Input.Source{whole, len, limit} : Input.Source}
      +t = Idle.tree(whole)
      -a = T.reify(U32, t)
      -tr = T.reify(R.Tr, tab)
      %Equal.sym(Bool, U32.is_ne(j, i), True{}, exact) :
        {R.qa.spin.dec(_, a, tr, len, keys, n, id, j, d, st) == qa(src, tab, keys, n, id, j, next, st) : R.Qa}
      %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, j), (a, next), read) :
        {R.qa.spin.read(_, tr, keys, n, id, j, st) == qa(src, tab, keys, n, id, j, next, st) : R.Qa}
      {==}
    case False{} Input.Source{+whole, +len, +limit}:
      +src = {Input.Source{whole, len, limit} : Input.Source}
      +t = Idle.tree(whole)
      -a = T.reify(U32, t)
      -tr = T.reify(R.Tr, tab)
      +same = Word.eq.word(j, i, not.false(U32.is_eq(j, i), exact))
      %Equal.sym(Bool, U32.is_ne(j, i), False{}, exact) :
        {R.qa.spin.dec(_, a, tr, len, keys, n, id, j, d, st) == qa(src, tab, keys, n, id, j, next, st) : R.Qa}
      old2 : Input.Read(src, j, d) = (%Equal.sym(U32, j, i, same) : Input.Read(src, _, d); old)
      %Cursor.arrival(t, len, j, d, next, old2, read) :
        {qa(src, tab, keys, n, id, j, d, st) == qa(src, tab, keys, n, id, j, _, st) : R.Qa}
      {==}

def Found(+fuel: Nat, +src: Input.Source, +s: String, +p: U32, +i: U32, +tab: T.Tree<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +id: U32, +cap: U32, -st: R.Qst, -r: R.Qa) -> Type:
  &walked:Nat -> N.le(walked, fuel) & Crossed(walked, s, tab, id, cap) &
    (&d:R.Dc -> Input.At(Input.source.whole(src), String.drop(s, walked), Packed.advance(walked, p), Packed.advance(walked, i)) &
      Input.Read(src, Packed.advance(walked, i), d) & Input.Aligned(src, String.drop(s, walked), Packed.advance(walked, p), Packed.advance(walked, i), d) &
      {r == qa(src, tab, keys, n, id, Packed.advance(walked, i), d, st) : R.Qa})

def finish(+fuel: Nat, +steps: Nat, +src: Input.Source, +s: String, +p: U32, +i: U32, +tab: T.Tree<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +id: U32, +cap: U32, +d: R.Dc, -st: R.Qst, old: Input.Read(src, i, d), enough: N.le(steps, fuel),
    arrived: AlignedPrefix(steps, src, s, p, i, tab, id, cap)) ->
    Found(fuel, src, s, p, i, tab, keys, n, id, cap, st, R.qa.spin.at(Spin.finish(env(src, tab, id, cap), Packed.advance(steps, i)), i, Input.source.len(src), keys, n, id, d, st)):
  Input.Source{+whole, +len, +limit} = src
  (entries, (at, (+d2, (+read, (_, relation))))) = arrived
  +j = Packed.advance(steps, i)
  (steps, (enough, (entries, (d2, (at, (read, (relation, decoded(U32.is_ne(j, i), Input.Source{whole, len, limit}, tab, keys, n, id, i, j, d, d2, st, {==}, old, read))))))))

def driven(+fuel: Nat, +src: Input.Source, +s: String, +p: U32, +i: U32, +tab: T.Tree<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +id: U32, +cap: U32, +d: R.Dc, -st: R.Qst, bounds: Input.Bound(src),
    old: Input.Read(src, i, d), ready: Ready(src, s, p, i), -out: R.Spin, passage: Spin.Passage(fuel, env(src, tab, id, cap), i, out)) ->
    Found(fuel, src, s, p, i, tab, keys, n, id, cap, st, R.qa.spin.at(out, i, Input.source.len(src), keys, n, id, d, st)):
  (+steps, (enough, (passed, got))) = passage
  %Equal.sym(R.Spin, out, Spin.finish(env(src, tab, id, cap), Packed.advance(steps, i)), got) :
    Found(fuel, src, s, p, i, tab, keys, n, id, cap, st, R.qa.spin.at(_, i, Input.source.len(src), keys, n, id, d, st))
  finish(fuel, steps, src, s, p, i, tab, keys, n, id, cap, d, st, old, enough, prefix(steps, src, s, p, i, tab, id, cap, bounds, ready, passed))

# The shipped spin returns a decoded scalar boundary, retaining the state,
# table, and buffer. Each skipped cell names one actual ASCII scalar.
def initial(+fuel: Nat, +src: Input.Source, +s: String, +p: U32, +i: U32, +tab: T.Tree<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +id: U32, +cap: U32, +d: R.Dc, -st: R.Qst, bounds: Input.Bound(src), old: Input.Read(src, i, d), ready: Ready(src, s, p, i)) ->
    Found(fuel, src, s, p, i, tab, keys, n, id, cap, st,
      R.qa.spin.if(True{}, T.reify(U32, Idle.tree(Input.source.whole(src))), T.reify(R.Tr, tab), keys, n, id, i, d, st, fuel, Input.source.len(src), cap)):
  +e = env(src, tab, id, cap)
  driven(fuel, src, s, p, i, tab, keys, n, id, cap, d, st, bounds, old, ready, Spin.run(fuel, e, Spin.read(e, i)), Spin.initial(fuel, e, i))
