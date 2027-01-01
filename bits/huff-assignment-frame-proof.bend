import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-assign-proof.bend as Assign
import ./huff-program-proof.bend as Program
import ./huff-fill-proof.bend as Fill
import ./huff-stride-proof.bend as Stride
import ./huff-reserve-lookup-proof.bend as Lookup

def table(subtable: Bool, ts: Assign.Tables) -> A.Tree:
  match subtable ts:
    case False{} Assign.Tables{t, sub}: t
    case True{} Assign.Tables{t, sub}: sub

type Patch is Data:
  Write{count: Nat, start: U32, stride: U32, value: U32}

def patch(long: Bool, +msb: Bool, +root: U32, +max: U32, +e: B.Encoding, +t: A.Tree) -> Patch:
  match long e:
    case False{} B.Encoding{sym, +len, code}:
      Write{Assign.repetitions(root, len), Assign.short_position(msb, root, len, code), Assign.step_size(msb, len), Assign.pack(sym, len)}
    case True{} B.Encoding{sym, +len, +code}:
      Write{Assign.repetitions(max, len), Assign.sub_position(msb, root, max, len, code, A.get(t, B.prefix(msb, root, len, code))),
        Assign.step_size(msb, U32.sub(len, root)), Assign.pack(sym, len)}

def written(subtable: Bool, long: Bool) -> Bool:
  match subtable long:
    case False{} False{}: True{}
    case True{} True{}: True{}
    case _ _: False{}

def apply(active: Bool, p: Patch, t: A.Tree) -> A.Tree:
  match active p:
    case False{} _: t
    case True{} Write{n, i, s, v}: Fill.fill(n, t, i, s, v)

def select(+e: B.Encoding, root: U32) -> Bool:
  B.Encoding{s, l, c} = e
  U32.is_gt(l, root)

def save(long: Bool, +msb: Bool, +root: U32, +max: U32, e: B.Encoding, ts: Assign.Tables) -> Assign.Tables:
  B.Encoding{sym, len, code} = e
  Program.save(long, msb, root, max, sym, len, code, ts)

def projected(subtable: Bool, long: Bool, +msb: Bool, +root: U32, +max: U32, +e: B.Encoding, +ts: Assign.Tables) ->
    {table(subtable, save(long, msb, root, max, e, ts)) == apply(written(subtable, long), patch(long, msb, root, max, e, table(False{}, ts)), table(subtable, ts)) : A.Tree}:
  match subtable long e ts:
    case False{} False{} B.Encoding{s, l, c} Assign.Tables{t, sub}: {==}
    case False{} True{} B.Encoding{s, l, c} Assign.Tables{t, sub}: {==}
    case True{} False{} B.Encoding{s, l, c} Assign.Tables{t, sub}: {==}
    case True{} True{} B.Encoding{s, l, c} Assign.Tables{t, sub}: {==}

def Miss(active: Bool, p: Patch, +d: Nat, +q: U32) -> Type:
  match active p:
    case False{} _: Unit
    case True{} Write{n, i, step, v}: Fill.fits(d, n, i, step) & {Fill.visited(n, i, step, q) == False{} : Bool}

def Path(+subtable: Bool, +msb: Bool, +root: U32, +max: U32, es: List<&2, B.Encoding>, +ts: Assign.Tables, +d: Nat, +q: U32) -> Type:
  match es:
    case Nil{}: Unit
    case Con{+entry, tail}:
      +long = select(entry, root)
      Miss(written(subtable, long), patch(long, msb, root, max, entry, table(False{}, ts)), d, q) &
        Path(subtable, msb, root, max, tail, save(long, msb, root, max, entry, ts), d, q)

def no_write(active: Bool, p: Patch, +t: A.Tree, +d: Nat, +q: U32,
    sh: A.shape(d, t), hd: N.lt(d, 32n), hq: N.lt(U32.to_nat(q), L.pow2(d)), miss: Miss(active, p, d, q)) -> {A.get(apply(active, p, t), q) == A.get(t, q) : U32}:
  match active p miss:
    case False{} _ Unit{}: {==}
    case True{} Write{+n, +i, +step, +v} Tuple{fits, e}:
      %e : {A.get(Fill.fill(n, t, i, step, v), q) == Bool.pick(U32, _, v, A.get(t, q)) : U32}
      Fill.read(d, n, t, i, step, q, v, sh, hd, hq, fits)

def apply_shape(active: Bool, p: Patch, +t: A.Tree, +d: Nat, sh: A.shape(d, t)) -> A.shape(d, apply(active, p, t)):
  match active p:
    case False{} _: sh
    case True{} Write{n, i, step, v}: Fill.shape(d, n, t, i, step, v, sh)

def save_shape(+subtable: Bool, +long: Bool, +msb: Bool, +root: U32, +max: U32, +entry: B.Encoding, +ts: Assign.Tables, +d: Nat,
    shape: A.shape(d, table(subtable, ts))) -> A.shape(d, table(subtable, save(long, msb, root, max, entry, ts))):
  %Equal.sym(A.Tree, table(subtable, save(long, msb, root, max, entry, ts)), apply(written(subtable, long), patch(long, msb, root, max, entry, table(False{}, ts)), table(subtable, ts)),
    projected(subtable, long, msb, root, max, entry, ts)) : A.shape(d, _)
  apply_shape(written(subtable, long), patch(long, msb, root, max, entry, table(False{}, ts)), table(subtable, ts), d, shape)

def save_frame(+subtable: Bool, +long: Bool, +msb: Bool, +root: U32, +max: U32, +entry: B.Encoding, +ts: Assign.Tables, +d: Nat, +q: U32,
    shape: A.shape(d, table(subtable, ts)), hd: N.lt(d, 32n), hq: N.lt(U32.to_nat(q), L.pow2(d)),
    miss: Miss(written(subtable, long), patch(long, msb, root, max, entry, table(False{}, ts)), d, q)) ->
    {A.get(table(subtable, save(long, msb, root, max, entry, ts)), q) == A.get(table(subtable, ts), q) : U32}:
  %Equal.sym(A.Tree, table(subtable, save(long, msb, root, max, entry, ts)), apply(written(subtable, long), patch(long, msb, root, max, entry, table(False{}, ts)), table(subtable, ts)),
    projected(subtable, long, msb, root, max, entry, ts)) : {A.get(_, q) == A.get(table(subtable, ts), q) : U32}
  no_write(written(subtable, long), patch(long, msb, root, max, entry, table(False{}, ts)), table(subtable, ts), d, q, shape, hd, hq, miss)

def keep(+subtable: Bool, +msb: Bool, +root: U32, +max: U32, es: List<&2, B.Encoding>, +ts: Assign.Tables, +d: Nat, +q: U32,
    sh: A.shape(d, table(subtable, ts)), +hd: N.lt(d, 32n), +hq: N.lt(U32.to_nat(q), L.pow2(d)), path: Path(subtable, msb, root, max, es, ts, d, q)) ->
    {A.get(table(subtable, Program.run(es, msb, root, max, ts)), q) == A.get(table(subtable, ts), q) : U32}:
  match es:
    case Nil{}: {==}
    case Con{B.Encoding{+sym, +len, +code}, +tail}:
      (miss, rest) = path
      +entry : B.Encoding = B.Encoding{sym, len, code}
      +long = select(entry, root)
      +next = save(long, msb, root, max, entry, ts)
      +prev = table(subtable, ts)
      Lookup.carry(d, prev, {A.get(table(subtable, Program.run(tail, msb, root, max, next)), q) == A.get(prev, q) : U32}, A.shape_copy(d, prev, sh),
        s1 => s2 => Equal.trans(U32, A.get(table(subtable, Program.run(tail, msb, root, max, next)), q), A.get(table(subtable, next), q), A.get(prev, q),
          keep(subtable, msb, root, max, tail, next, d, q, save_shape(subtable, long, msb, root, max, entry, ts, d, s1), hd, hq, rest),
          save_frame(subtable, long, msb, root, max, entry, ts, d, q, s2, hd, hq, miss)))

def visit(+n: Nat, +i: U32, +step: U32, +q: U32, +limit: Nat, modulus: {L.pow2(32n) == limit : Nat},
    room: N.lt(Stride.endpoint(n, U32.to_nat(i), U32.to_nat(step)), limit), h: Stride.Hit<n, U32.to_nat(i), U32.to_nat(step), U32.to_nat(q)>) ->
    {Fill.visited(n, i, step, q) == True{} : Bool}:
  Stride.HitAt{rank, inside, eq} = h
  %Equal.sym(Bool, Fill.visited(n, i, step, q), Stride.visits(n, U32.to_nat(i), U32.to_nat(step), U32.to_nat(q)), Stride.visited(n, i, step, q, limit, modulus, room)) :
    {_ == True{} : Bool}
  Stride.complete(n, rank, U32.to_nat(i), U32.to_nat(step), U32.to_nat(q), inside, eq)

def value(p: Patch) -> U32:
  Write{n, i, step, v} = p
  v

def Hit(active: Bool, p: Patch, +d: Nat, +q: U32, +limit: Nat) -> Type:
  match active p:
    case False{} _: Empty
    case True{} Write{+n, +i, +step, v}:
      Fill.fits(d, n, i, step) & (N.lt(Stride.endpoint(n, U32.to_nat(i), U32.to_nat(step)), limit) & Stride.Hit<n, U32.to_nat(i), U32.to_nat(step), U32.to_nat(q)>)

def apply_hit(active: Bool, +p: Patch, +t: A.Tree, +d: Nat, +q: U32, +limit: Nat,
    hd: N.lt(d, 32n), hq: N.lt(U32.to_nat(q), L.pow2(d)), modulus: {L.pow2(32n) == limit : Nat},
    sh: A.shape(d, t), hit: Hit(active, p, d, q, limit)) -> {A.get(apply(active, p, t), q) == value(p) : U32}:
  match active p hit:
    case False{} patch bad: Empty.absurd({A.get(t, q) == value(patch) : U32}, bad)
    case True{} Write{+n, +i, +step, +v} Tuple{fits, Tuple{room, rank}}:
      %visit(n, i, step, q, limit, modulus, room, rank) : {A.get(Fill.fill(n, t, i, step, v), q) == Bool.pick(U32, _, v, A.get(t, q)) : U32}
      Fill.read(d, n, t, i, step, q, v, sh, hd, hq, fits)

def install(+subtable: Bool, +long: Bool, +msb: Bool, +root: U32, +max: U32, +entry: B.Encoding, +ts: Assign.Tables, +d: Nat, +q: U32, +limit: Nat,
    shape: A.shape(d, table(subtable, ts)), hd: N.lt(d, 32n), hq: N.lt(U32.to_nat(q), L.pow2(d)), modulus: {L.pow2(32n) == limit : Nat},
    hit: Hit(written(subtable, long), patch(long, msb, root, max, entry, table(False{}, ts)), d, q, limit)) ->
    {A.get(table(subtable, save(long, msb, root, max, entry, ts)), q) == value(patch(long, msb, root, max, entry, table(False{}, ts))) : U32}:
  +t = table(subtable, ts)
  +active = written(subtable, long)
  +p = patch(long, msb, root, max, entry, table(False{}, ts))
  %Equal.sym(A.Tree, table(subtable, save(long, msb, root, max, entry, ts)), apply(active, p, t), projected(subtable, long, msb, root, max, entry, ts)) :
    {A.get(_, q) == value(p) : U32}
  apply_hit(active, p, t, d, q, limit, hd, hq, modulus, shape, hit)

def survive(+subtable: Bool, +msb: Bool, +root: U32, +max: U32, +entry: B.Encoding, +tail: List<&2, B.Encoding>, +ts: Assign.Tables, +d: Nat, +q: U32, +limit: Nat,
    shape: A.shape(d, table(subtable, ts)), +hd: N.lt(d, 32n), +hq: N.lt(U32.to_nat(q), L.pow2(d)), modulus: {L.pow2(32n) == limit : Nat},
    hit: Hit(written(subtable, select(entry, root)), patch(select(entry, root), msb, root, max, entry, table(False{}, ts)), d, q, limit),
    misses: Path(subtable, msb, root, max, tail, save(select(entry, root), msb, root, max, entry, ts), d, q)) ->
    {A.get(table(subtable, Program.run(Con{entry, tail}, msb, root, max, ts)), q) == value(patch(select(entry, root), msb, root, max, entry, table(False{}, ts))) : U32}:
  match entry:
    case B.Encoding{+s, +l, +c}:
      +e : B.Encoding = B.Encoding{s, l, c}
      +long = select(e, root)
      +next = save(long, msb, root, max, e, ts)
      +t = table(subtable, ts)
      +v = value(patch(long, msb, root, max, e, table(False{}, ts)))
      +v2 = A.get(table(subtable, next), q)
      +found = A.get(table(subtable, Program.run(tail, msb, root, max, next)), q)
      Lookup.carry(d, t, {found == v : U32}, A.shape_copy(d, t, shape),
        s1 => s2 => Equal.trans(U32, found, v2, v,
          keep(subtable, msb, root, max, tail, next, d, q, save_shape(subtable, long, msb, root, max, e, ts, d, s1), hd, hq, misses),
          install(subtable, long, msb, root, max, e, ts, d, q, limit, s2, hd, hq, modulus, hit)))
