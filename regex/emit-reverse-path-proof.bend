import Base
import ./regex.bend as R
import ./ast-match-model.bend as D
import ./emit-accepting-path-proof.bend as E
import ./pike-path-forward-proof.bend as F
import ./pike-ast-fragment-proof.bend as A
import ./pike-ast-invert-proof.bend as Cap
import ./pike-ast-quest-proof.bend as Quest
import ./pike-ast-alt-proof.bend as Alt
import ./pike-ast-plus-proof.bend as Plus
import ./byte-reverse-compile-proof.bend as Reverse
import ./ast-reverse-compose-proof.bend as C
import ./emit-width-proof.bend as W
import ./emit-window-proof.bend as Win
import ./trie-from-proof.bend as Trie
import ./utf8-run-proof.bend as Words
import ../bytes/append-proof.bend as S
import ../bytes/canonical-model.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

def Pure(n: R.Node) -> Data:
  match n:
    case R.NAssert{_}:
      Empty
    case R.NGroup{_, _}:
      Empty
    case R.NCat{a, b}:
      +Sigma<Pure(a), _ => Pure(b)>
    case R.NAlt{a, b}:
      +Sigma<Pure(a), _ => Pure(b)>
    case R.NQuest{_, a}:
      Pure(a)
    case R.NPlus{_, a}:
      Pure(a)
    case R.NSet{_, _}:
      Unit
    case R.NEmpty{}:
      Unit

def pure(n: R.Node, +ok: {R.reverse.ok(n) == True{} : Bool}) -> Pure(R.reverse.node(n)):
  match n:
    case R.NAssert{_}:
      BoolProof.false_ne_true()(ok)
    case R.NGroup{_, a}:
      pure(a, ok)
    case R.NCat{+a, +b}:
      (pure(b, B.and_right(R.reverse.ok(a), R.reverse.ok(b), ok)), pure(a, B.and_left(R.reverse.ok(a), R.reverse.ok(b), ok)))
    case R.NAlt{+a, +b}:
      (pure(a, B.and_left(R.reverse.ok(a), R.reverse.ok(b), ok)), pure(b, B.and_right(R.reverse.ok(a), R.reverse.ok(b), ok)))
    case R.NQuest{_, a}:
      pure(a, ok)
    case R.NPlus{_, a}:
      pure(a, ok)
    case R.NSet{_, _}:
      Unit{}
    case R.NEmpty{}:
      Unit{}

def quiet(+prog: R.Trie<R.Inst>, +p: U32, +q: U32, +s: String, eq: {SNil{} == s : String}, at: {p == q : U32}) -> E.Match(prog, p, q, s):
  (Nil{}, (eq, at))

def silent.after(+prog: R.Trie<R.Inst>, +p: U32, +mid: U32, +q: U32, +s: String,
    text: E.Match(prog, p, mid, s), edge: E.Match(prog, mid, q, SNil{})) -> E.Match(prog, p, q, s):
  %S.append_nil(s) : E.Match(prog, p, q, _)
  E.concat(prog, p, mid, q, s, SNil{}, text, edge)

def set(+neg: Bool, +items: List<&2, R.Item>, +whole: List<&2, R.Inst>, +tail: List<&2, R.Inst>, +p: U32, +s: String, +limit: Nat,
    +cap: Cap.Capacity<limit>, size: N.le(W.length(whole), limit), room: A.Room(R.NSet{neg, items}, p, limit),
    at: Win.Suffix(whole, p, R.ISet{neg, items} <> tail), +prev: Maybe<&2, Char>, +after: String, proof: D.Accepts(1n, R.NSet{neg, items}, s, prev, after)) ->
    E.Match(A.prog(whole), p, A.exit(R.NSet{neg, items}, p), s):
  (+c, (eq, holds)) = proof
  +ins : R.Inst = R.ISet{neg, items}
  +n : R.Node = R.NSet{neg, items}
  %Equal.sym(String, s, SCon{Chr{c}, SNil{}}, eq) : E.Match(A.prog(whole), p, A.exit(n, p), _)
  E.take(A.prog(whole), p, c, neg, items, Win.fetch(whole, p, ins, tail, limit, Cap.bound(limit, cap), size, A.reached(n, p, limit, room), at), holds)

def cat(+a: R.Node, +b: R.Node, +whole: List<&2, R.Inst>, +tail: List<&2, R.Inst>, +p: U32, +s: String, +x: String, +y: String, +limit: Nat,
    +cap: Cap.Capacity<limit>, +at: Win.Suffix(whole, p, R.emit(R.NCat{a, b}, p, tail)), cuts: A.CatCuts(a, b, p, limit), eq: {s == x ++ y : String},
    left: A.Room(a, p, limit) -> Win.Suffix(whole, p, R.emit(a, p, R.emit(b, A.exit(a, p), tail))) -> E.Match(A.prog(whole), p, A.exit(a, p), x),
    right: A.Room(b, A.exit(a, p), limit) -> Win.Suffix(whole, A.exit(a, p), R.emit(b, A.exit(a, p), tail)) ->
      E.Match(A.prog(whole), A.exit(a, p), A.exit(b, A.exit(a, p)), y)) -> E.Match(A.prog(whole), p, A.exit(R.NCat{a, b}, p), s):
  (+la, (lb, end)) = cuts
  +mid = A.exit(a, p)
  +word = Trie.room(limit, Cap.bound(limit, cap))
  +fits = N.le_of_lt(Nat.add(U32.to_nat(p), W.width(a)), limit, la)
  +sat = Win.leave(whole, p, a, R.emit(b, mid, tail), limit, word, fits, at)
  %Equal.sym(String, s, x ++ y, eq) : E.Match(A.prog(whole), p, A.exit(R.NCat{a, b}, p), _)
  %Equal.sym(U32, A.exit(R.NCat{a, b}, p), A.exit(b, mid), end) : E.Match(A.prog(whole), p, _, x ++ y)
  E.concat(A.prog(whole), p, mid, A.exit(b, mid), x, y, left(la, at), right(lb, sat))

def split(g: Bool, pick: Bool, +prog: R.Trie<R.Inst>, +p: U32, +x: U32, +y: U32,
    at: {R.trie.at(R.Inst, prog, p) == Some{R.ISplit{Bool.pick(U32, g, x, y), Bool.pick(U32, g, y, x)}} : Maybe<&2, R.Inst>}) ->
    E.Match(prog, p, Bool.pick(U32, pick, x, y), SNil{}):
  match g pick:
    case True{} True{}:
      E.split(prog, p, x, y, F.Primary{}, x, at, {==})
    case True{} False{}:
      E.split(prog, p, x, y, F.Secondary{}, y, at, {==})
    case False{} True{}:
      E.split(prog, p, y, x, F.Secondary{}, x, at, {==})
    case False{} False{}:
      E.split(prog, p, y, x, F.Primary{}, y, at, {==})

def select(want: Bool, +g: Bool, +prog: R.Trie<R.Inst>, +p: U32, +l: U32, +q: U32, +s: String,
    here: {R.trie.at(R.Inst, prog, p) == Some{R.ISplit{Bool.pick(U32, g, l, q), Bool.pick(U32, g, q, l)}} : Maybe<&2, R.Inst>},
    proof: Bool.pick(Data, want, E.Match(prog, l, q, s), {s == SNil{} : String})) -> E.Match(prog, p, q, s):
  match want:
    case False{}:
      %Equal.sym(String, s, SNil{}, proof) : E.Match(prog, p, q, _)
      split(g, False{}, prog, p, l, q, here)
    case True{}:
      E.concat(prog, p, l, q, SNil{}, s, split(g, True{}, prog, p, l, q, here), proof)

def apply.flag(flag: Bool, Y: Data, N: Data, X: Data, Z: Data, x: X, z: Z, f: Bool.pick(Type, flag, X -> Z -> Y, N)) -> Bool.pick(Data, flag, Y, N):
  match flag:
    case True{}:
      f(x, z)
    case False{}:
      f

def apply.either(flag: Bool, Y: Data, N: Data, X: Data, Z: Data, A: Data, B: Data,
    x: X, z: Z, a: A, b: B, f: Bool.pick(Type, flag, X -> Z -> Y, A -> B -> N)) ->
    Bool.pick(Data, flag, Y, N):
  match flag:
    case True{}:
      f(x, z)
    case False{}:
      f(a, b)

def quest(+g: Bool, +a: R.Node, +whole: List<&2, R.Inst>, +tail: List<&2, R.Inst>, +p: U32, +s: String, +limit: Nat,
    +cap: Cap.Capacity<limit>, +size: N.le(W.length(whole), limit), +at: Win.Suffix(whole, p, R.emit(R.NQuest{g, a}, p, tail)),
    cuts: Quest.Cuts(a, g, p, limit), +want: Bool, proof: Bool.pick(Type, want,
      A.Room(a, Quest.next(p), limit) -> Win.Suffix(whole, Quest.next(p), R.emit(a, Quest.next(p), tail)) ->
        E.Match(A.prog(whole), Quest.next(p), Quest.out(a, p), s), {s == SNil{} : String})) ->
    E.Match(A.prog(whole), p, A.exit(R.NQuest{g, a}, p), s):
  (+small, (room, end)) = cuts
  +q = Quest.out(a, p)
  +l = Quest.next(p)
  +prog = A.prog(whole)
  +ins : R.Inst = R.ISplit{Bool.pick(U32, g, l, q), Bool.pick(U32, g, q, l)}
  +suffix = R.emit(a, l, tail)
  +high = Cap.bound(limit, cap)
  +here = Win.fetch(whole, p, ins, suffix, limit, high, size, small, at)
  %Equal.sym(U32, A.exit(R.NQuest{g, a}, p), q, end) : E.Match(prog, p, _, s)
  select(want, g, prog, p, l, q, s, here, apply.flag(want, E.Match(prog, l, q, s), {s == SNil{} : String},
    A.Room(a, l, limit), Win.Suffix(whole, l, suffix), room, Win.advance(whole, p, ins, suffix, limit, high, small, at), proof))

def choose.alt(left: Bool, +prog: R.Trie<R.Inst>, +p: U32, +l: U32, +j: U32, +r: U32, +q: U32, +s: String,
    here: {R.trie.at(R.Inst, prog, p) == Some{R.ISplit{l, r}} : Maybe<&2, R.Inst>},
    jump: {R.trie.at(R.Inst, prog, j) == Some{R.IJmp{q}} : Maybe<&2, R.Inst>},
    proof: Bool.pick(Data, left, E.Match(prog, l, j, s), E.Match(prog, r, q, s))) -> E.Match(prog, p, q, s):
  match left:
    case True{}:
      silent.after(prog, p, j, q, s,
        E.concat(prog, p, l, j, SNil{}, s, E.split(prog, p, l, r, F.Primary{}, l, here, {==}), proof),
        E.jump(prog, j, q, jump))
    case False{}:
      E.concat(prog, p, r, q, SNil{}, s, E.split(prog, p, l, r, F.Secondary{}, r, here, {==}), proof)

def alt(+a: R.Node, +b: R.Node, +whole: List<&2, R.Inst>, +tail: List<&2, R.Inst>, +p: U32, +s: String, +limit: Nat,
    +cap: Cap.Capacity<limit>, +size: N.le(W.length(whole), limit), +at: Win.Suffix(whole, p, R.emit(R.NAlt{a, b}, p, tail)),
    cuts: Alt.Cuts(a, b, p, limit), +left: Bool, proof: Bool.pick(Type, left,
      A.Room(a, Alt.lpc(p), limit) -> Win.Suffix(whole, Alt.lpc(p), R.emit(a, Alt.lpc(p), Alt.left.tail(a, b, p, tail))) ->
        E.Match(A.prog(whole), Alt.lpc(p), Alt.jpc(a, p), s),
      A.Room(b, Alt.rpc(a, p), limit) -> Win.Suffix(whole, Alt.rpc(a, p), R.emit(b, Alt.rpc(a, p), tail)) ->
        E.Match(A.prog(whole), Alt.rpc(a, p), Alt.out(a, b, p), s))) -> E.Match(A.prog(whole), p, A.exit(R.NAlt{a, b}, p), s):
  (+small, (+live_l, (+live_j, (live_r, end)))) = cuts
  +l = Alt.lpc(p)
  +j = Alt.jpc(a, p)
  +r = Alt.rpc(a, p)
  +q = Alt.out(a, b, p)
  +ins : R.Inst = R.ISplit{l, r}
  +jump : R.Inst = R.IJmp{q}
  +rt = R.emit(b, r, tail)
  +lt = Alt.left.tail(a, b, p, tail)
  +ls = R.emit(a, l, lt)
  +prog = A.prog(whole)
  +at_l = Win.advance(whole, p, ins, ls, limit, Cap.bound(limit, cap), small, at)
  +at_j = Win.leave(whole, l, a, lt, limit, Trie.room(limit, Cap.bound(limit, cap)),
    N.le_of_lt(Nat.add(U32.to_nat(l), W.width(a)), limit, live_l), at_l)
  +here = Win.fetch(whole, p, ins, ls, limit, Cap.bound(limit, cap), size, small, at)
  %Equal.sym(U32, A.exit(R.NAlt{a, b}, p), q, end) : E.Match(prog, p, _, s)
  choose.alt(left, prog, p, l, j, r, q, s, here, Win.fetch(whole, j, jump, rt, limit, Cap.bound(limit, cap), size, live_j, at_j),
    apply.either(left, E.Match(prog, l, j, s), E.Match(prog, r, q, s),
      A.Room(a, l, limit), Win.Suffix(whole, l, ls), A.Room(b, r, limit), Win.Suffix(whole, r, rt),
      live_l, at_l, live_r, Win.advance(whole, j, jump, rt, limit, Cap.bound(limit, cap), live_j, at_j), proof))

def choose.plus(more: Bool, +g: Bool, +prog: R.Trie<R.Inst>, +p: U32, +m: U32, +q: U32, +dest: U32, +x: String, +y: String,
    end: {dest == q : U32},
    here: {R.trie.at(R.Inst, prog, m) == Some{R.ISplit{Bool.pick(U32, g, p, q), Bool.pick(U32, g, q, p)}} : Maybe<&2, R.Inst>},
    first: E.Match(prog, p, m, x), rest: Bool.pick(Data, more, E.Match(prog, p, dest, y), {y == SNil{} : String})) ->
    E.Match(prog, p, q, x ++ y):
  match more:
    case False{}:
      %Equal.sym(String, y, SNil{}, rest) : E.Match(prog, p, q, x ++ _)
      %Equal.sym(String, x ++ SNil{}, x, S.append_nil(x)) : E.Match(prog, p, q, _)
      silent.after(prog, p, m, q, x, first, split(g, False{}, prog, m, p, q, here))
    case True{}:
      last : E.Match(prog, p, q, y) = (%end : E.Match(prog, p, _, y); rest)
      E.concat(prog, p, p, q, x, y, silent.after(prog, p, m, p, x, first, split(g, True{}, prog, m, p, q, here)), last)

def plus(+g: Bool, +a: R.Node, +whole: List<&2, R.Inst>, +tail: List<&2, R.Inst>, +p: U32, +s: String, +x: String, +y: String, +limit: Nat,
    +cap: Cap.Capacity<limit>, size: N.le(W.length(whole), limit), +at: Win.Suffix(whole, p, R.emit(R.NPlus{g, a}, p, tail)),
    +room: A.Room(R.NPlus{g, a}, p, limit), cuts: Plus.Cuts(a, g, p, limit), eq: {s == x ++ y : String},
    child: A.Room(a, p, limit) -> Win.Suffix(whole, p, R.emit(a, p, Plus.tail.with(a, g, p, tail))) ->
      E.Match(A.prog(whole), p, A.exit(a, p), x),
    +more: Bool, rest: Bool.pick(Type, more,
      A.Room(R.NPlus{g, a}, p, limit) -> Win.Suffix(whole, p, R.emit(R.NPlus{g, a}, p, tail)) ->
        E.Match(A.prog(whole), p, A.exit(R.NPlus{g, a}, p), y), {y == SNil{} : String})) ->
    E.Match(A.prog(whole), p, A.exit(R.NPlus{g, a}, p), s):
  (+live, +end) = cuts
  +m = A.exit(a, p)
  +q = Plus.out(a, p)
  +dest = A.exit(R.NPlus{g, a}, p)
  +prog = A.prog(whole)
  +ins : R.Inst = R.ISplit{Bool.pick(U32, g, p, q), Bool.pick(U32, g, q, p)}
  +word = Trie.room(limit, Cap.bound(limit, cap))
  +mn = A.exit.nat(a, p, limit, word, live)
  +small : N.lt(U32.to_nat(m), limit) = (%Equal.sym(Nat, U32.to_nat(m), Nat.add(U32.to_nat(p), W.width(a)), mn) : N.lt(_, limit); live)
  +at_m = Win.leave(whole, p, a, Plus.tail.with(a, g, p, tail), limit, word,
    N.le_of_lt(Nat.add(U32.to_nat(p), W.width(a)), limit, live), at)
  +here = Win.fetch(whole, m, ins, tail, limit, Cap.bound(limit, cap), size, small, at_m)
  first = child(live, at)
  %Equal.sym(String, s, x ++ y, eq) : E.Match(prog, p, dest, _)
  %Equal.sym(U32, dest, q, end) : E.Match(prog, p, _, x ++ y)
  choose.plus(more, g, prog, p, m, q, dest, x, y, end, here, first,
    apply.flag(more, E.Match(prog, p, dest, y), {y == SNil{} : String},
      A.Room(R.NPlus{g, a}, p, limit), Win.Suffix(whole, p, R.emit(R.NPlus{g, a}, p, tail)), room, at, rest))

def accept(fuel: Nat, +n: R.Node, +s: String, +prev: Maybe<&2, Char>, +after: String, +whole: List<&2, R.Inst>,
    +tail: List<&2, R.Inst>, +p: U32, +limit: Nat, +cap: Cap.Capacity<limit>, +size: N.le(W.length(whole), limit),
    +room: A.Room(n, p, limit), +at: Win.Suffix(whole, p, R.emit(n, p, tail)), +pure: Pure(n), proof: D.Accepts(fuel, n, s, prev, after)) ->
    E.Match(A.prog(whole), p, A.exit(n, p), s):
  match fuel n:
    case 0n _:
      Empty.absurd(E.Match(A.prog(whole), p, A.exit(n, p), s), proof)
    case 1n+_ R.NEmpty{}:
      quiet(A.prog(whole), p, A.exit(R.NEmpty{}, p), s, Equal.sym(String, s, SNil{}, proof), Equal.sym(U32, (p + 0 : U32), p, Words.add.zero(p)))
    case 1n+_ R.NSet{neg, items}:
      set(neg, items, whole, tail, p, s, limit, cap, size, room, at, prev, after, proof)
    case 1n+_ R.NAssert{k}:
      Empty.absurd(E.Match(A.prog(whole), p, A.exit(R.NAssert{k}, p), s), pure)
    case 1n+_ R.NGroup{g, a}:
      Empty.absurd(E.Match(A.prog(whole), p, A.exit(R.NGroup{g, a}, p), s), pure)
    case 1n+ +f R.NCat{+a, +b}:
      (+pa, +pb) = pure
      (+x, (+y, (eq, (left, right)))) = proof
      +m = A.exit(a, p)
      cat(a, b, whole, tail, p, s, x, y, limit, cap, at, A.cat.cuts(a, b, p, limit, Trie.room(limit, Cap.bound(limit, cap)), room), eq,
        lroom => lat => accept(f, a, x, prev, y ++ after, whole, R.emit(b, m, tail), p, limit, cap, size, lroom, lat, pa, left),
        rroom => rat => accept(f, b, y, D.prior(x, prev), after, whole, tail, m, limit, cap, size, rroom, rat, pb, right))
    case 1n+ +f R.NAlt{+a, +b}:
      (+pa, +pb) = pure
      (left, child) = proof
      match left:
        case True{}:
          +cuts = Alt.cuts(a, b, p, limit, Cap.bound(limit, cap), room)
          alt(a, b, whole, tail, p, s, limit, cap, size, at, cuts, True{},
            live => here => accept(f, a, s, prev, after, whole, Alt.left.tail(a, b, p, tail), Alt.lpc(p), limit, cap, size, live, here, pa, child))
        case False{}:
          +cuts = Alt.cuts(a, b, p, limit, Cap.bound(limit, cap), room)
          alt(a, b, whole, tail, p, s, limit, cap, size, at, cuts, False{},
            live => here => accept(f, b, s, prev, after, whole, tail, Alt.rpc(a, p), limit, cap, size, live, here, pb, child))
    case 1n+ +f R.NQuest{+g, +a}:
      (take, child) = proof
      match take:
        case False{}:
          +cuts = Quest.cuts(a, g, p, limit, Cap.bound(limit, cap), room)
          quest(g, a, whole, tail, p, s, limit, cap, size, at, cuts, False{}, child)
        case True{}:
          +cuts = Quest.cuts(a, g, p, limit, Cap.bound(limit, cap), room)
          quest(g, a, whole, tail, p, s, limit, cap, size, at, cuts, True{},
            live => here => accept(f, a, s, prev, after, whole, tail, Quest.next(p), limit, cap, size, live, here, pure, child))
    case 1n+ +f R.NPlus{+g, +a}:
      (+x, (+y, (eq, (first, (more, rest))))) = proof
      match more:
        case False{}:
          +cuts = Plus.cuts(a, g, p, limit, Cap.bound(limit, cap), room)
          plus(g, a, whole, tail, p, s, x, y, limit, cap, size, at, room, cuts, eq,
            live => here => accept(f, a, x, prev, y ++ after, whole, Plus.tail.with(a, g, p, tail), p, limit, cap, size, live, here, pure, first),
            False{}, rest)
        case True{}:
          +cuts = Plus.cuts(a, g, p, limit, Cap.bound(limit, cap), room)
          plus(g, a, whole, tail, p, s, x, y, limit, cap, size, at, room, cuts, eq,
            live => here => accept(f, a, x, prev, y ++ after, whole, Plus.tail.with(a, g, p, tail), p, limit, cap, size, live, here, pure, first),
            True{}, live => here => accept(f, R.NPlus{g, a}, y, D.prior(x, prev), after, whole, tail, p, limit, cap, size, live, here, pure, rest))

def Output(+n: R.Node, +s: String) -> Data:
  +xs = Reverse.code(n)
  +pr = A.prog(xs)
  +q = A.exit(R.reverse.node(n), 0)
  +Sigma<E.Match(pr, 0, q, s), _ => {R.trie.at(R.Inst, pr, q) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}>

def code.room(+n: R.Node, +limit: Nat, fit: N.le(W.length(Reverse.code(n)), limit)) -> A.Room(R.reverse.node(n), 0, limit):
  +w = W.width(R.reverse.node(n))
  N.lt_of_le_of_lt(w, w, limit, N.le_refl(w), N.lt_of_succ_le(w, limit,
    (%Reverse.length(n) : N.le(_, limit); fit)))

def code(+n: R.Node, +s: String, +limit: Nat, +cap: Cap.Capacity<limit>, +fit: N.le(W.length(Reverse.code(n)), limit),
    plain: {R.reverse.ok(n) == True{} : Bool}, certified: C.Any(R.reverse.node(n), s, None{}, SNil{})) -> Output(n, s):
  (+fuel, proof) = certified
  +r = R.reverse.node(n)
  +xs = Reverse.code(n)
  +q = A.exit(r, 0)
  +width = W.width(r)
  +room = code.room(n, limit, fit)
  +at : Win.Suffix(xs, 0, xs) = Win.zero(xs)
  +word = Trie.room(limit, Cap.bound(limit, cap))
  +nat = A.exit.nat(r, 0, limit, word, room)
  +qlive : N.lt(U32.to_nat(q), limit) = (%Equal.sym(Nat, U32.to_nat(q), width, nat) : N.lt(_, limit); room)
  +tail = Win.leave(xs, 0, r, [R.IMatch{}], limit, word, N.le_of_lt(width, limit, room), at)
  (accept(fuel, r, s, None{}, SNil{}, xs, [R.IMatch{}], 0, limit, cap, fit, room, at, pure(n, plain), proof),
    Win.fetch(xs, q, R.IMatch{}, Nil{}, limit, Cap.bound(limit, cap), fit, qlive, tail))
