import Base
import ./regex.bend as R
import ./byte-prior-proof.bend as Prior
import ./byte-skip-cursor-proof.bend as ByteCursor
import ./byte-pike-skip-proof.bend as BytePike
import ./capture-proof.bend as Cap
import ./dfa-skip-proof.bend as Skip
import ./pike-skip-proof.bend as Pike
import ./utf8-aligned-proof.bend as Align
import ./utf8-input-proof.bend as Input
import ./utf8-run-proof.bend as Run
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as Word
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

# At a noninitial boundary the prefix names both coordinates and the
# preceding scalar, independently of the Pike state.
def prefix(+h: String, +q: U32) -> String:
  h ++ SCon{Chr{q}, SNil{}}

def Position(+whole: String, +s: String, +p: U32, +i: U32, +q: U32) -> Data:
  +Sigma<String, h => +Sigma<{whole == prefix(h, q) ++ s : String}, _ =>
    +Sigma<{U32.to_nat(p) == String.length(prefix(h, q)) : Nat}, _ => {i == Align.byte.pos(prefix(h, q)) : U32}>>>

def step(+whole: String, +pre: String, +c: U32, +tail: String, +p: U32, +i: U32, +limit: Nat,
    +fit: N.le(limit, L.pow2(32n)), +bytes: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    +code: N.lt(String.length(whole), limit), split: {whole == pre ++ SCon{Chr{c}, tail} : String},
    place: {U32.to_nat(p) == String.length(pre) : Nat}, byte: {i == Align.byte.pos(pre) : U32}) ->
    Position(whole, tail, (p + 1 : U32), (i + R.u8w(c) : U32), c):
  +pre2 = prefix(pre, c)
  +split2 = Align.prefix.next(pre, c, tail, whole, split)
  +cb : N.lt(String.length(pre2 ++ tail), limit) = (%split2 : N.lt(String.length(_), limit); code)
  +bp : {(i + R.u8w(c) : U32) == Align.byte.pos(pre2) : U32} = (
    %Equal.sym(U32, i, Align.byte.pos(pre), byte) : {(_ + R.u8w(c) : U32) == Align.byte.pos(pre2) : U32}
    Input.offset.next(pre, c, limit, fit, Align.bound.prefix(whole, pre2, tail, limit, split2, bytes)))
  (pre, (split2, (Align.code.step(p, pre, c, limit, L.pow2(32n), {==}, fit, place, Input.bound.prefix(pre2, tail, limit, cb)), bp)))

def missed.width(ascii: Bool, +c: U32, +m: R.Asc, test: {U32.is_lt(c, 128) == ascii : Bool},
    miss: {R.asc.has(c, m) == False{} : Bool}) -> {R.u8w(c) == 1 : U32}:
  match ascii:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(c, 128), True{}, test) :
        {Bool.pick(U32, _, 1, Bool.pick(U32, U32.is_lt(c, 2048), 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4))) == 1 : U32}
      {==}
    case False{}:
      +wide : {True{} == False{} : Bool} = (
        %Word.not.lt.le(c, 128, test) :
          {(_ || U32.is_ne((U32.shrn(R.asc.word((c >> 5n : U32), m), U32.to_nat((c .&. 31 : U32))) .&. 1 : U32), 0)) == False{} : Bool}
        miss)
      Empty.absurd({R.u8w(c) == 1 : U32}, B.true_ne_false()(wide))

def relocate(+n: Nat, +whole: String, +s: String, +p: U32, +i: U32, +q: U32, +m: R.Asc, +limit: Nat,
    +fit: N.le(limit, L.pow2(32n)), +bytes: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    +code: N.lt(String.length(whole), limit), crossed: ByteCursor.Rejected(n, s, m), at: Position(whole, s, p, i, q)) ->
    Position(whole, String.drop(s, n), Packed.advance(n, p), Packed.advance(n, i), Skip.last(n, s, q)):
  match n s:
    case 0n SNil{}:
      at
    case 0n SCon{_, _}:
      at
    case 1n+f SNil{}:
      Empty.absurd(Position(whole, SNil{}, Packed.advance(1n+f, p), Packed.advance(1n+f, i), Skip.last(1n+f, SNil{}, q)), crossed)
    case 1n+ +f SCon{Chr{+c}, +tail}:
      (miss, rest) = crossed
      (+h, (split, (place, byte))) = at
      next = step(whole, prefix(h, q), c, tail, p, i, limit, fit, bytes, code, split, place, byte)
      one : Position(whole, tail, (p + 1 : U32), (i + 1 : U32), c) = (
        %missed.width(U32.is_lt(c, 128), c, m, {==}, miss) : Position(whole, tail, (p + 1 : U32), (i + _ : U32), c)
        next)
      relocate(f, whole, tail, (p + 1 : U32), (i + 1 : U32), c, m, limit, fit, bytes, code, rest, one)

def tree(+s: String) -> Tree.Tree<U32>:
  Packed.from_string(S.encode(s))

def seeded(+whole: String, +s: String, +p: U32, +q: U32, +prog: R.Trie<R.Inst>, +fuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) -> R.Vm:
  Cap.vm.state(Cap.Utf8Offsets{whole}, Pike.seeded(start, prog, fuel, p, Some{Chr{q}}, String.get(s, 0n), init))

def seed.at(+whole: String, +s: String, +p: U32, +i: U32, +q: U32, +d: R.Dc, +limit: Nat,
    fit: N.le(limit, L.pow2(32n)), bytes: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    head: {R.Dc.char(d) == String.get(s, 0n) : Maybe<&2, Char>}, at: Position(whole, s, p, i, q)) ->
    {R.rb.seed((Tree.reify(U32, tree(whole)), d), i, prog, fuel, Cap.offsets(whole, init), start) ==
      R.Rb{Tree.reify(U32, tree(whole)), i, d, seeded(whole, s, p, q, prog, fuel, init, start)} : R.Rb}:
  (+h, (+split, (place, byte))) = at
  +pre = prefix(h, q)
  +k = Align.byte.pos(pre)
  -a = Tree.reify(U32, tree(whole))
  +bi = Cap.offsets(whole, init)
  +pr = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +pv = {Some{Chr{q}} : Maybe<&2, Char>}
  +sc = {R.Sc{Nil{}, None{}, False{}} : R.Sc}
  +coord = Input.offset.at(whole, pre, s, p, split, place)
  %Equal.sym(U32, i, k, byte) :
    {R.rb.seed((a, d), _, prog, fuel, bi, start) == R.Rb{a, _, d, seeded(whole, s, p, q, prog, fuel, init, start)} : R.Rb}
  %Equal.sym(R.Rb, R.rb.seed((a, d), k, prog, fuel, bi, start), R.Rb{a, k, d, R.run.close(sc, prog, fuel, bi, start, k, pv, R.Dc.char(d))},
      Prior.seed.encoded(h, q, s, whole, limit, fit, bytes, split, d, prog, fuel, bi, start)) :
    {_ == R.Rb{a, k, d, seeded(whole, s, p, q, prog, fuel, init, start)} : R.Rb}
  %Equal.sym(Maybe<&2, Char>, R.Dc.char(d), String.get(s, 0n), head) :
    {R.Rb{a, k, d, R.run.close(sc, prog, fuel, bi, start, k, pv, _)} == R.Rb{a, k, d, seeded(whole, s, p, q, prog, fuel, init, start)} : R.Rb}
  %coord :
    {R.Rb{a, k, d, R.run.close(sc, prog, fuel, bi, start, _, pv, String.get(s, 0n))} == R.Rb{a, k, d, seeded(whole, s, p, q, prog, fuel, init, start)} : R.Rb}
  Equal.cong(R.Vm, R.Rb, x => R.Rb{a, k, d, x},
    R.run.close(sc, prog, fuel, bi, start, Cap.offset(whole, p), pv, String.get(s, 0n)), seeded(whole, s, p, q, prog, fuel, init, start),
    Equal.sym(R.Vm, seeded(whole, s, p, q, prog, fuel, init, start), R.run.close(sc, prog, fuel, bi, start, Cap.offset(whole, p), pv, String.get(s, 0n)),
      Cap.run.close(pr, sc, prog, fuel, init, start, p, 0, pv, String.get(s, 0n))))

def Arrived(+whole: String, +s: String, +len: U32, +p: U32, +i: U32, +q: U32, +e: Pike.Engine,
    +start: Maybe<&2, List<&2, R.Inst>>, -r: R.Rb) -> Type:
  Pike.Engine{+prog, +fuel, +init, _} = e
  -a = Tree.reify(U32, tree(whole))
  (&n: Nat -> &d: R.Dc ->
    Position(whole, String.drop(s, n), Packed.advance(n, p), Packed.advance(n, i), Skip.last(n, s, q)) &
    {R.dec(a, len, Packed.advance(n, i)) == (a, d) : Array<U32> & R.Dc} &
    Run.Cursor(whole, String.drop(s, n), a, len, Packed.advance(n, p), Packed.advance(n, i), d) &
    {Pike.plain.at(s, p, q, e) == Pike.plain.at(String.drop(s, n), Packed.advance(n, p), Skip.last(n, s, q), e) : BytePike.Answer()} &
    {r == R.Rb{a, Packed.advance(n, i), d, seeded(whole, String.drop(s, n), Packed.advance(n, p), Skip.last(n, s, q), prog, fuel, init, start)} : R.Rb})

def arrival(+whole: String, +s: String, +len: U32, +p: U32, +i: U32, +q: U32, +m: R.Asc, +sets: List<&2, R.Inst>,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    +start: Maybe<&2, List<&2, R.Inst>>, +limit: Nat, +fit: N.le(limit, L.pow2(32n)),
    +bytes: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit), code: N.lt(String.length(whole), limit),
    at: Position(whole, s, p, i, q), safe: Pike.SafeScan(s, m, sets, p, q, Pike.Engine{prog, fuel, init, any}), -r: Array<U32> & U32,
    relocated: ByteCursor.Relocated(whole, s, tree(whole), len, p, i, m, r)) ->
    Arrived(whole, s, len, p, i, q, Pike.Engine{prog, fuel, init, any}, start, R.rb.skip(r, len, prog, fuel, Cap.offsets(whole, init), start)):
  (+n, ((+crossed, ready), result)) = relocated
  (+d, (+read, (head, cursor))) = ready
  +pos = Packed.advance(n, p)
  +k = Packed.advance(n, i)
  +last = Skip.last(n, s, q)
  +tail = String.drop(s, n)
  -a = Tree.reify(U32, tree(whole))
  +bi = Cap.offsets(whole, init)
  +dst = relocate(n, whole, s, p, i, q, m, limit, fit, bytes, code, crossed, at)
  eq : {R.rb.skip(r, len, prog, fuel, bi, start) == R.Rb{a, k, d, seeded(whole, tail, pos, last, prog, fuel, init, start)} : R.Rb} = (
    %Equal.sym(Array<U32> & U32, r, (a, k), result) :
      {R.rb.skip(_, len, prog, fuel, bi, start) == R.Rb{a, k, d, seeded(whole, tail, pos, last, prog, fuel, init, start)} : R.Rb}
    %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, k), (a, d), read) :
      {R.rb.seed(_, k, prog, fuel, bi, start) == R.Rb{a, k, d, seeded(whole, tail, pos, last, prog, fuel, init, start)} : R.Rb}
    seed.at(whole, tail, pos, k, last, d, limit, fit, bytes, prog, fuel, init, start, head, dst))
  (n, (d, (dst, (read, (cursor, (BytePike.advance(n, s, m, sets, p, q, Pike.Engine{prog, fuel, init, any}, crossed, safe), eq))))))

# The real idle branch re-enters Pike at the corresponding scalar boundary
# with mapped captures and unchanged canonical search answer.
def idle(+whole: String, +s: String, +len: U32, +p: U32, +i: U32, +q: U32, +m: R.Asc, +sets: List<&2, R.Inst>,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +any: Bool,
    +start: Maybe<&2, List<&2, R.Inst>>, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bytes: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit), code: N.lt(String.length(whole), limit),
    at: Position(whole, s, p, i, q), safe: Pike.SafeScan(s, m, sets, p, q, Pike.Engine{prog, fuel, init, any}),
    within: N.le(U32.to_nat(i), U32.to_nat(len)), ready: Align.Ready(whole, s, Tree.reify(U32, tree(whole)), len, p, i)) ->
    Arrived(whole, s, len, p, i, q, Pike.Engine{prog, fuel, init, any}, start,
      R.rb.idle(Some{m}, Tree.reify(U32, tree(whole)), len, i, q, prog, fuel, Cap.offsets(whole, init), start, any)):
  +t = tree(whole)
  arrival(whole, s, len, p, i, q, m, sets, prog, fuel, init, any, start, limit, fit, bytes, code, at, safe,
    R.skip.from(Tree.reify(U32, t), len, i, m), ByteCursor.relocate(whole, s, t, len, p, i, m, within, ready))
