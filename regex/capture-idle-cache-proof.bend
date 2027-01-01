import Base
import ./regex.bend as R
import ./capture-buffer-proof.bend as Buffer
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-buffer-proof.bend as Cold
import ./capture-cold-round-proof.bend as Round
import ./capture-entry-proof.bend as Entry
import ./capture-first-proof.bend as First
import ./capture-frontier-proof.bend as Frontier
import ./capture-reset-proof.bend as Reset
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Width(start: Maybe<&2, List<&2, R.Inst>>, +st: R.Vm) -> Type:
  match start:
    case None{}:
      Unit
    case Some{sets}:
      First.StartWidth(sets, st)

def Active(start: Maybe<&2, List<&2, R.Inst>>, q: R.Qst) -> Type:
  match start:
    case None{}:
      Unit
    case Some{sets}:
      First.Reserved(q, sets)

def active(start: Maybe<&2, List<&2, R.Inst>>, +st: R.Vm, -ar: R.Ar, -q: R.Qst, +min: Nat,
    width: Width(start, st), loaded: Entry.loaded(st, ar, q, min)) -> Active(start, q):
  match start:
    case None{}:
      Unit{}
    case Some{sets}:
      First.reserve(st, ar, q, sets, min, width, loaded)

def plain(start: Maybe<&2, List<&2, R.Inst>>, +st: R.Vm) -> Active(start, R.QPlain{st}):
  match start:
    case None{}:
      Unit{}
    case Some{_}:
      Unit{}

def lifted(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, -ar: R.Ar, -q: R.Qst,
    +start: Maybe<&2, List<&2, R.Inst>>, +hist: Cache.History, +env: Cache.Machine, +min: Nat, width: Width(start, R.Vm{xs, best}),
    reserve: Capacity.Reserves(hist, env, min), loaded: Entry.loaded(R.Vm{xs, best}, ar, q, min)) ->
    Round.ready(ar, q, R.Vm{xs, best}, min, hist, env) & Active(start, q):
  (+status, (+d, (+a, (+b, (+n, (+same, (+hd, (+live, (+size, (+os, (+ss, lower))))))))))) = loaded
  +prior : N.le(min, L.pow2(d)) = lower
  +st = {R.Vm{xs, best} : R.Vm}
  keep : Capacity.Reserves(hist, env, Cold.capacity(ar)) =
    (%Equal.sym(R.Ar, ar, Buffer.loaded(a, b, n, U32.shln(1, d), st), same) : Capacity.Reserves(hist, env, Cold.capacity(_));
      %Equal.sym(Nat, U32.to_nat(U32.shln(1, d)), L.pow2(d), Reset.cap.nat(d, hd)) : Capacity.Reserves(hist, env, _);
      Capacity.widen(hist, env, min, L.pow2(d), prior, reserve))
  (((status, (d, (a, (b, (n, (same, (hd, (live, (size, (os, (ss, prior))))))))))), keep),
    active(start, st, ar, q, min, width, (status, (d, (a, (b, (n, (same, (hd, (live, (size, (os, (ss, prior)))))))))))))

def restored(st: R.Vm, -ar: R.Ar, -q: R.Qst, +start: Maybe<&2, List<&2, R.Inst>>, +hist: Cache.History, +env: Cache.Machine, +min: Nat,
    width: Width(start, st), reserve: Capacity.Reserves(hist, env, min), loaded: Entry.loaded(st, ar, q, min)) ->
    Round.ready(ar, q, st, min, hist, env) & Active(start, q):
  R.Vm{xs, best} = st
  lifted(xs, best, ar, q, start, hist, env, min, width, reserve, loaded)

def cached(flag: Bool, +st: R.Vm, -old: R.Ar, -q: R.Qst, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +s: Cache.Snapshot, +hist: Cache.History, +env: Cache.Machine, +min: Nat, width: Width(start, st),
    reserve: Capacity.Reserves(hist, env, min), loaded: Entry.From(flag, st, old, q, init, min)) ->
    Round.Continue(flag, old, q, st, init, min, Cache.Grew{hist, s}, env) & Active(start, q):
  match flag:
    case True{}:
      restored(st, R.ar.reset(st, old, init), q, start, Cache.Grew{hist, s}, env, min, width, reserve, loaded)
    case False{}:
      +exact : {q == R.QPlain{st} : R.Qst} = loaded
      (exact, (%Equal.sym(R.Qst, q, R.QPlain{st}, exact) : Active(start, _); plain(start, st)))

def FirstSet(start: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat) -> Data:
  match start:
    case None{}:
      Unit
    case Some{sets}:
      {R.first(fuel, False{}, prog, R.Fs{[0], Nil{}, Nil{}}) == Some{sets} : Maybe<&2, List<&2, R.Inst>>}

def idle.width(start: Maybe<&2, List<&2, R.Inst>>, asc: Maybe<&2, R.Asc>, a: Array<U32>, +len: U32, +j: U32, +c: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +any: Bool, first: FirstSet(start, prog, fuel)) ->
    Width(start, Frontier.state(R.rb.idle(asc, a, len, j, c, prog, fuel, init, start, any))):
  match start:
    case None{}:
      Unit{}
    case Some{sets}:
      First.idle(asc, a, len, j, c, prog, fuel, init, sets, any, first)

def first.self(got: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat,
    exact: {R.first(fuel, False{}, prog, R.Fs{[0], Nil{}, Nil{}}) == got : Maybe<&2, List<&2, R.Inst>>}) ->
    FirstSet(got, prog, fuel):
  match got:
    case None{}:
      Unit{}
    case Some{_}:
      exact

def CompiledFirst(re: Maybe<&2, R.Regex>) -> Data:
  match re:
    case None{}:
      Unit
    case Some{R.Regex{prog, fuel, _, start, _, _, _, _, _, _, _, _, _}}:
      FirstSet(start, prog, fuel)

def build.first(+node: R.Node, +n: U32) -> CompiledFirst(Some{R.build(node, n)}):
  +insts = {R.ISave{0} <> R.emit(node, 1, [R.ISave{1}, R.IMatch{}]) : List<&2, R.Inst>}
  +fuel = Nat.add(Nat.mul(3n, List.length(&2, R.Inst, insts)), 2n)
  +prog = R.trie.from(R.Inst, insts, 0, R.TTip{})
  first.self(R.first(fuel, False{}, prog, R.Fs{[0], Nil{}, Nil{}}), prog, fuel, {==})

def finish.first(st: R.Ps) -> CompiledFirst(R.compile.fin(st)):
  match st:
    case R.PsFail{}:
      Unit{}
    case R.Ps{n, _, stack, alts, cur}:
      match stack:
        case Nil{}:
          build.first(R.alt.go(alts, R.seq(cur)), n)
        case Con{_, _}:
          Unit{}

def parse.first(ts: Maybe<&2, List<&2, R.Tok>>) -> CompiledFirst(R.compile.parse(ts)):
  match ts:
    case None{}:
      Unit{}
    case Some{t}:
      finish.first(R.parse(t, R.Ps{1, False{}, Nil{}, Nil{}, Nil{}}))

def compile.first(pat: String) -> CompiledFirst(R.compile(pat)):
  parse.first(R.lex.tokens(pat))
