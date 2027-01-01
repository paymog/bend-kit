import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-skip-proof.bend as BytePike
import ./byte-position-proof.bend as Position
import ./capture-proof.bend as Cap
import ./pike-skip-proof.bend as Pike
import ./utf8-aligned-proof.bend as Align
import ../encoding/utf8-spec.bend as S
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def rounds(+len: U32, +i: U32) -> Nat:
  Nat.add(U32.to_nat((len - i : U32)), 2n)

def remaining(+len: U32, +i: U32, +tail: Nat, +counted: {U32.to_nat(len) == Nat.add(U32.to_nat(i), tail) : Nat}) ->
    {U32.to_nat((len - i : U32)) == tail : Nat}:
  +n = U32.to_nat(i)
  within : N.le(n, U32.to_nat(len)) = (
    %Equal.sym(Nat, U32.to_nat(len), Nat.add(n, tail), counted) : N.le(n, _)
    N.le_add_right(n, tail))
  %Equal.sym(Nat, U32.to_nat((len - i : U32)), Nat.sub(U32.to_nat(len), n), L.u32_sub_nat(len, i, within)) : {_ == tail : Nat}
  %Equal.sym(Nat, U32.to_nat(len), Nat.add(n, tail), counted) : {Nat.sub(_, n) == tail : Nat}
  N.add_sub_cancel_left(n, tail)

def enough(+len: U32, +i: U32, +s: String, exact: {U32.to_nat((len - i : U32)) == String.length(S.encode(s)) : Nat}) ->
    N.le(1n+String.length(s), rounds(len, i)):
  +chars = String.length(s)
  +octets = String.length(S.encode(s))
  %Equal.sym(Nat, U32.to_nat((len - i : U32)), octets, exact) : N.le(1n+chars, Nat.add(_, 2n))
  %Equal.sym(Nat, Nat.add(octets, 2n), 1n+Nat.add(octets, 1n), N.add_succ(octets, 1n)) : N.le(1n+chars, _)
  N.le_trans(chars, octets, Nat.add(octets, 1n), Align.length.lower(s), N.le_add_right(octets, 1n))

def ready(src: Input.Source, +s: String, +p: U32, +i: U32, bounds: Input.Bound(src), valid: S.scalars(s),
    at: Input.At(Input.source.whole(src), s, p, i)) ->
    Align.Ready(Input.source.whole(src), s, T.reify(U32, Idle.tree(Input.source.whole(src))), Input.source.len(src), p, i):
  Input.Source{+whole, +len, +limit} = src
  (fit, (bytes, (code, (_, packed)))) = bounds
  (+pre, (split, (coord, byte))) = at
  Align.ready(s, whole, pre, Idle.tree(whole), len, p, i, limit, fit, bytes, code, packed, split, coord, byte, valid)

def run(src: Input.Source, +i: U32, r: Pike.Runner) -> Input.Answer():
  Input.Source{+whole, +len, _} = src
  Pike.Runner{Pike.Engine{prog, fuel, init, any}, start, _, asc} = r
  R.exec.bytes.go.if(False{}, len, i, T.reify(U32, Idle.tree(whole)), prog, fuel, Cap.offsets(whole, init), start, asc, any, 0n)

def model(+s: String, +p: U32, +c: U32, r: Pike.Runner) -> BytePike.Answer():
  Pike.Runner{Pike.Engine{+prog, +fuel, +init, +any}, +start, +lead, +asc} = r
  +r0 = {Pike.Runner{Pike.Engine{prog, fuel, init, any}, start, lead, asc} : Pike.Runner}
  Pike.ref(s, r0, p, Pike.seeded(None{}, prog, fuel, p, Some{Chr{c}}, String.get(s, 0n), init))

def replay(+src: Input.Source, +s: String, +p: U32, +i: U32, +c: U32, r: Pike.Runner,
    bounds: Input.Bound(src), valid: S.scalars(s), +at: Idle.Position(Input.source.whole(src), s, p, i, c),
    budget: N.le(1n+String.length(s), rounds(Input.source.len(src), i)),
    decoded: Align.Ready(Input.source.whole(src), s, T.reify(U32, Idle.tree(Input.source.whole(src))), Input.source.len(src), p, i),
    go: Input.Goal(rounds(Input.source.len(src), i), src, r), seed: Pike.SeedOK(r, p, Some{Chr{c}}, String.get(s, 0n))) ->
    {run(src, i, r) == Input.output(Input.source.whole(src), model(s, p, c, r)) : Input.Answer()}:
  Input.Source{+whole, +len, +limit} = src
  Pike.Runner{Pike.Engine{+prog, +fuel, +init, +any}, +start, +lead, +asc} = r
  (+fit, (+bytes, _)) = bounds
  (+d, (+read, (head, cursor))) = decoded
  -a = T.reify(U32, Idle.tree(whole))
  +r0 = {Pike.Runner{Pike.Engine{prog, fuel, init, any}, start, lead, asc} : Pike.Runner}
  +f = rounds(len, i)
  +seeded = Pike.seeded(start, prog, fuel, p, Some{Chr{c}}, String.get(s, 0n), init)
  +ref = Pike.seeded(None{}, prog, fuel, p, Some{Chr{c}}, String.get(s, 0n), init)
  +bi = Cap.offsets(whole, init)
  +anchor = Input.at.idle(whole, s, p, i, c, at)
  %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, i), (a, d), read) :
    {R.runb(f, R.rb.seed(_, i, prog, fuel, bi, start), len, prog, fuel, bi, start, asc, any) ==
      Input.output(whole, model(s, p, c, r0)) : Input.Answer()}
  %Equal.sym(R.Rb, R.rb.seed((a, d), i, prog, fuel, bi, start), R.Rb{a, i, d, Idle.seeded(whole, s, p, c, prog, fuel, init, start)},
      Idle.seed.at(whole, s, p, i, c, d, limit, fit, bytes, prog, fuel, init, start, head, at)) :
    {R.runb(f, _, len, prog, fuel, bi, start, asc, any) == Input.output(whole, model(s, p, c, r0)) : Input.Answer()}
  go(s, p, i, d, seeded, ref, budget, valid, anchor, read, cursor, seed)

# Replay uses the original packed buffer and absolute byte captures, even
# when the DFA saved a boundary after a non-ASCII preceding scalar.
def after(+src: Input.Source, +s: String, +p: U32, +i: U32, +c: U32, +pat: String, +re: R.Regex,
    +init: List<&2, Maybe<&2, U32>>, +any: Bool, +bounds: Input.Bound(src), +valid: S.scalars(s),
    +at: Idle.Position(Input.source.whole(src), s, p, i, c), +compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}) ->
    {run(src, i, Pike.runner(re, init, any)) == Input.output(Input.source.whole(src), model(s, p, c, Pike.runner(re, init, any))) : Input.Answer()}:
  +r = Pike.runner(re, init, any)
  +len = Input.source.len(src)
  +anchor = Input.at.idle(Input.source.whole(src), s, p, i, c, at)
  budget = enough(len, i, s, remaining(len, i, String.length(S.encode(s)), Position.counted(src, s, p, i, bounds, anchor)))
  replay(src, s, p, i, c, r, bounds, valid, at, budget,
    ready(src, s, p, i, bounds, valid, anchor),
    Input.compiled.loop(rounds(Input.source.len(src), i), src, pat, re, init, any, bounds, compiled),
    Pike.seed.for(pat, re, p, Some{Chr{c}}, String.get(s, 0n), init, any, compiled))
