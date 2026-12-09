import Base
import ./regex.bend as R
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-learn-proof.bend as Learn
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N

# The static lead analysis must justify each character the scan may discard.
def SafeScan(+s: String, +kind: U32, +m: R.Asc, +sets: List<&2, R.Inst>, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{+x}, +t}:
      ({R.lead.has(x, m, sets) == False{} : Bool} ->
        {R.dfa.go(prog, fuel, R.dk.key(kind, Nil{}), Some{Chr{x}}) == R.Dt{Nil{}, False{}} : R.Dt}) &
      SafeScan(t, R.dk.of(wb, x), m, sets, prog, fuel, wb)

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

def Scan(+pass: R.Pass, +s: String, +n: U32, +q: U32, +kind: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) -> Type:
  &k: Nat -> N.le(k, String.length(s)) &
  {R.Pass.n(pass) == Packed.advance(k, n) : U32} &
  {R.Pass.prev(pass) == last(k, s, q) : U32} &
  {Trace.trace(s, R.dk.key(kind, Nil{}), prog, fuel, wb) ==
    Trace.trace(R.str.drop(k, s), R.dk.key(next.kind(k, s, kind, wb), Nil{}), prog, fuel, wb) : Bool}

def stay(+s: String, +n: U32, +q: U32, +kind: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool) ->
    Scan(R.Pass{n, q}, s, n, q, kind, prog, fuel, wb):
  (0n, (N.zero_le(String.length(s)), ({==}, ({==}, {==}))))

def lift(+pass: R.Pass, +s: String, +x: U32, +n: U32, +q: U32, +kind: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    safe: {R.dfa.go(prog, fuel, R.dk.key(kind, Nil{}), Some{Chr{x}}) == R.Dt{Nil{}, False{}} : R.Dt},
    tail: Scan(pass, s, (n + 1 : U32), x, R.dk.of(wb, x), prog, fuel, wb)) ->
    Scan(pass, SCon{Chr{x}, s}, n, q, kind, prog, fuel, wb):
  (+k, (len, (end, (prev, eq)))) = tail
  +key = R.dk.key(kind, Nil{})
  +dt = R.dfa.go(prog, fuel, key, Some{Chr{x}})
  (1n+k, (N.succ_le_succ(k, String.length(s), len), (end, (prev,
    (%Equal.sym(R.Dt, dt, R.Dt{Nil{}, False{}}, safe) :
      {R.dt.hit(_) || Trace.trace(s, Learn.target(_, wb, x), prog, fuel, wb) ==
        Trace.trace(R.str.drop(k, s), R.dk.key(next.kind(k, s, R.dk.of(wb, x), wb), Nil{}), prog, fuel, wb) : Bool}; eq)))))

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
          lift(R.skip.str(t, h, m, sets, next, x), t, x, n, q, kind, prog, fuel, wb, head(now),
            scan(t, h, m, sets, next, x, R.dk.of(wb, x), prog, fuel, wb, {==}, tail))
