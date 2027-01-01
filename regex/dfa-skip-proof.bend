import Base
import ./regex.bend as R
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-learn-proof.bend as Learn
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N

def Guard(hit: Bool, +step: R.Dt) -> Data:
  match hit:
    case True{}:
      Unit
    case False{}:
      {step == R.Dt{Nil{}, False{}} : R.Dt}

def guard(+hit: Bool, +step: R.Dt, same: {hit == False{} : Bool}, h: Guard(hit, step)) ->
    {step == R.Dt{Nil{}, False{}} : R.Dt}:
  %same : Guard(_, step)
  h

# The static lead analysis must justify each character the scan may discard.
def SafeScan(+s: String, +kind: U32, +m: R.Asc, +sets: List<&2, R.Inst>, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Data:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{+x}, +t}:
      +Sigma<Guard(R.lead.has(x, m, sets), R.dfa.go(prog, fuel, R.dk.key(kind, Nil{}), Some{Chr{x}})),
        _ => SafeScan(t, R.dk.of(wb, x), m, sets, prog, fuel, wb)>

def last(k: Nat, +s: String, +q: U32) -> U32:
  match k:
    case 0n:
      q
    case 1n+j:
      match s:
        case SNil{}:
          q
        case SCon{Chr{+x}, +t}:
          last(j, t, x)

def next.kind(k: Nat, +s: String, +kind: U32, +wb: Bool) -> U32:
  match k:
    case 0n:
      kind
    case 1n+j:
      match s:
        case SNil{}:
          kind
        case SCon{Chr{+x}, +t}:
          next.kind(j, t, R.dk.of(wb, x), wb)

def DeadPrefix(n: Nat, s: String, +kind: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Data:
  match n s:
    case 0n _:
      Unit
    case 1n+k SNil{}:
      Empty
    case 1n+k SCon{Chr{+c}, t}:
      +Sigma<{R.dfa.go(prog, fuel, R.dk.key(kind, Nil{}), Some{Chr{c}}) == R.Dt{Nil{}, False{}} : R.Dt}, _ =>
        DeadPrefix(k, t, R.dk.of(wb, c), prog, fuel, wb)>

def Scan(+pass: R.Pass, +s: String, +n: U32, +q: U32, +kind: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Data:
  +Sigma<Nat, k => +Sigma<N.le(k, String.length(s)), _ =>
  +Sigma<{R.Pass.n(pass) == Packed.advance(k, n) : U32}, _ =>
  +Sigma<{R.Pass.prev(pass) == last(k, s, q) : U32}, _ =>
  +Sigma<{Trace.trace(s, R.dk.key(kind, Nil{}), prog, fuel, wb) ==
    Trace.trace(R.str.drop(k, s), R.dk.key(next.kind(k, s, kind, wb), Nil{}), prog, fuel, wb) : Bool}, _ =>
    DeadPrefix(k, s, kind, prog, fuel, wb)>>>>>

def stay(+s: String, +n: U32, +q: U32, +kind: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) ->
    Scan(R.Pass{n, q}, s, n, q, kind, prog, fuel, wb):
  (0n, (N.zero_le(String.length(s)), ({==}, ({==}, ({==}, Unit{})))))

def lift(+pass: R.Pass, +s: String, +x: U32, +n: U32, +q: U32, +kind: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +safe: {R.dfa.go(prog, fuel, R.dk.key(kind, Nil{}), Some{Chr{x}}) == R.Dt{Nil{}, False{}} : R.Dt},
    tail: Scan(pass, s, (n + 1 : U32), x, R.dk.of(wb, x), prog, fuel, wb)) ->
    Scan(pass, SCon{Chr{x}, s}, n, q, kind, prog, fuel, wb):
  (+k, (len, (end, (prev, (eq, dead))))) = tail
  +key = R.dk.key(kind, Nil{})
  +dt = R.dfa.go(prog, fuel, key, Some{Chr{x}})
  (1n+k, (N.succ_le_succ(k, String.length(s), len), (end, (prev,
    ((%Equal.sym(R.Dt, dt, R.Dt{Nil{}, False{}}, safe) :
      {R.dt.hit(_) || Trace.trace(s, Learn.target(_, wb, x), prog, fuel, wb) ==
        Trace.trace(R.str.drop(k, s), R.dk.key(next.kind(k, s, R.dk.of(wb, x), wb), Nil{}), prog, fuel, wb) : Bool}; eq),
      (safe, dead))))))

def scan.nil(hit: Bool, +n: U32, +q: U32, +kind: U32, +m: R.Asc, +sets: List<&2, R.Inst>, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) ->
    Scan(R.skip.str(SNil{}, hit, m, sets, n, q), SNil{}, n, q, kind, prog, fuel, wb):
  match hit:
    case False{}:
      stay(SNil{}, n, q, kind, prog, fuel, wb)
    case True{}:
      stay(SNil{}, n, q, kind, prog, fuel, wb)

def scan(+s: String, hit: Bool, +m: R.Asc, +sets: List<&2, R.Inst>, +n: U32, +q: U32, +kind: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    now: {R.head.in(s, m, sets) == hit : Bool}, safe: SafeScan(s, kind, m, sets, prog, fuel, wb)) ->
    Scan(R.skip.str(s, hit, m, sets, n, q), s, n, q, kind, prog, fuel, wb):
  match s:
    case SNil{}:
      scan.nil(hit, n, q, kind, m, sets, prog, fuel, wb)
    case SCon{Chr{+x}, +t}:
      match hit:
        case True{}:
          stay(SCon{Chr{x}, t}, n, q, kind, prog, fuel, wb)
        case False{}:
          (head, tail) = safe
          +h = R.head.in(t, m, sets)
          +next = (n + 1 : U32)
          proof = guard(R.lead.has(x, m, sets), R.dfa.go(prog, fuel, R.dk.key(kind, Nil{}), Some{Chr{x}}), now, head)
          lift(R.skip.str(t, h, m, sets, next, x), t, x, n, q, kind, prog, fuel, wb, proof,
            scan(t, h, m, sets, next, x, R.dk.of(wb, x), prog, fuel, wb, {==}, tail))

def SafeLead(lead: Maybe<&2, List<&2, R.Inst>>, asc: Maybe<&2, R.Asc>, +s: String, +kind: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Data:
  match lead asc:
    case Some{sets} Some{m}:
      SafeScan(s, kind, m, sets, prog, fuel, wb)
    case _ _:
      Unit

def safe.drop(k: Nat, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +s: String, +kind: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, safe: SafeLead(lead, asc, s, kind, prog, fuel, wb)) ->
    SafeLead(lead, asc, R.str.drop(k, s), next.kind(k, s, kind, wb), prog, fuel, wb):
  match k:
    case 0n:
      safe
    case 1n+j:
      match lead asc s:
        case Some{+sets} Some{+m} SCon{Chr{+x}, +t}:
          (_, tail) = safe
          safe.drop(j, Some{sets}, Some{m}, t, R.dk.of(wb, x), prog, fuel, wb, tail)
        case Some{_} Some{_} SNil{}:
          Unit{}
        case None{} _ _:
          Unit{}
        case Some{_} None{} _:
          Unit{}

def scan.lead(lead: Maybe<&2, List<&2, R.Inst>>, asc: Maybe<&2, R.Asc>, +s: String, +q: U32, +kind: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, safe: SafeLead(lead, asc, s, kind, prog, fuel, wb)) ->
    Scan(R.skip.lead(lead, asc, s, Chr{q}), s, 0, q, kind, prog, fuel, wb):
  match lead asc:
    case Some{+sets} Some{+m}:
      scan(s, R.head.in(s, m, sets), m, sets, 0, q, kind, prog, fuel, wb, {==}, safe)
    case None{} _:
      stay(s, 0, q, kind, prog, fuel, wb)
    case Some{_} None{}:
      stay(s, 0, q, kind, prog, fuel, wb)
