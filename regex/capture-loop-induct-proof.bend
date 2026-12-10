import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Position
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Cold
import ./capture-idle-cache-proof.bend as Idle
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-terminal-proof.bend as Term
import ./capture-proof.bend as Cap
import ../encoding/utf8-spec.bend as S
import ./dfa-learn-proof.bend as Key
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

# The uncached branch handles the sentinel without looking up a row.
def NamedAt(st: R.Vm, +rows: T.Tree<R.Sk>, +n: U32, +row: U32) -> Data:
  match st:
    case R.Vm{Nil{}, _}:
      Unit
    case R.Vm{h <> t, best}:
      Key.LiveCell(U32.is_ne(row, R.seed.id()), rows, U32.to_nat(n), R.vm.key(R.Vm{h <> t, best}), row)

def Named(st: R.Vm, snap: Cache.Snapshot, row: U32) -> Data:
  Cache.Snapshot{rows, _, n} = snap
  NamedAt(st, rows, n, row)

def Cursor(+f: Nat, +src: Input.Source, +s: String, +p: U32, +i: U32, +dc: R.Dc) -> Type:
  N.le(1n+String.length(s), f) & S.scalars(s) & Input.At(Input.source.whole(src), s, p, i) & Input.Read(src, i, dc) & Input.Aligned(src, s, p, i, dc)

def Ready(+fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +st: R.Vm, -ar: R.Ar, -q: R.Qst, +room: Nat) -> Type:
  Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)) &
    Cold.ready(ar, q, Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st), room, hist, Live.Engine(fix)) &
    Idle.Active(Warm.start(fix), q) & Named(st, snap, row)

def Goal(+f: Nat, +fix: Loop.Fixed) -> Type:
  (@+snap:Cache.Snapshot -> @+hist:Cache.History -> @+ix:R.Trie<List<&2, R.Ix>> -> @+row:U32 ->
    @+s:String -> @+p:U32 -> @+i:U32 -> @+dc:R.Dc -> @+st:R.Vm -> @-ar:R.Ar -> @-q:R.Qst -> @+room:Nat -> @+flag:Bool ->
    Cursor(f, Loop.source(fix), s, p, i, dc) -> Ready(fix, snap, hist, ix, row, st, ar, q, room) ->
    {Loop.iterate(f, fix, Term.qa(fix, snap, ix, row, i, dc, q, flag)) == Loop.model(fix, s, p, st) : Input.Answer()})

def Moved(+f: Nat, +src: Input.Source, +s: String, +c: U32, +p: U32, +i: U32, +dc: R.Dc) -> Type:
  &w: U32 -> {dc == R.Dc{c, w} : R.Dc} &
    (&next: R.Dc -> Cursor(f, src, s, (p + 1 : U32), (i + w : U32), next) &
      Position.Position(Input.source.whole(src), s, (p + 1 : U32), (i + w : U32), c) &
      {(i + w : U32) == Cap.offset(Input.source.whole(src), (p + 1 : U32)) : U32} &
      {R.Dc.char(next) == String.get(s, 0n) : Maybe<&2, Char>})

def moved(+f: Nat, src: Input.Source, +s: String, +c: U32, +p: U32, +i: U32, +dc: R.Dc,
    bound: Input.Bound(src), budget: N.le(1n+String.length(s), f), valid: S.scalars(SCon{Chr{c}, s}),
    +at: Input.At(Input.source.whole(src), SCon{Chr{c}, s}, p, i), read: Input.Read(src, i, dc),
    aligned: Input.Aligned(src, SCon{Chr{c}, s}, p, i, dc)) -> Moved(f, src, s, c, p, i, dc):
  Input.Source{+whole, +len, +limit} = src
  (+fit, (+bytes, (code, (_, packed)))) = bound
  (+vc, +vs) = valid
  (+w, (+same, (off, (+next, (rd, (head, rest)))))) = aligned
  +x = {Input.Source{whole, len, limit} : Input.Source}
  +j = (i + w : U32)
  +q = (p + 1 : U32)
  +rd0 : Input.Read(x, i, R.Dc{c, w}) = (%same : Input.Read(x, i, _); read)
  +width = Input.width(whole, c, s, len, p, i, w, limit, fit, bytes, packed, at, (vc, vs), rd0)
  +place : Position.Position(whole, s, q, j, c) =
    (%Equal.sym(U32, w, R.u8w(c), width) : Position.Position(whole, s, q, (i + _ : U32), c);
      Input.advance(whole, c, s, p, i, limit, fit, bytes, code, at))
  (w, (same, (next, ((budget, (vs, (Input.at.idle(whole, s, q, j, c, place), (rd, rest)))), (place, (off, head))))))

def move(+f: Nat, +src: Input.Source, +s: String, +c: U32, +p: U32, +i: U32, +dc: R.Dc,
    bound: Input.Bound(src), here: Cursor(1n+f, src, SCon{Chr{c}, s}, p, i, dc)) -> Moved(f, src, s, c, p, i, dc):
  (budget, (valid, (at, (read, aligned)))) = here
  moved(f, src, s, c, p, i, dc, bound, budget, valid, at, read, aligned)
