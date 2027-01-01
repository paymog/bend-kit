import Base
import ./archive-entry-canonical-proof.bend as Canon
import ./archive-entries-proof.bend as E
import ./archive-grow-proof.bend as G
import ./archive-main-read-proof.bend as M
import ./archive-pax-hop-proof.bend as Pax
import ./archive-run-replay-proof.bend as Run
import ./archive-short-hop-proof.bend as Short
import ./archive-write-ready-proof.bend as Ready
import ./archive-writer-proof.bend as W
import ./encoder-step-proof.bend as Step
import ./tar.bend as Tar
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fields(e: E.Entry, c: Canon.entry(E.entry(e))) ->
    {G.Canon(M.nlen(e), M.name(e)) == True{} : Bool} & {G.Canon(M.dlen(e), M.data(e)) == True{} : Bool}:
  match e:
    case E.File{_, _, _, _}: c
    case E.Dir{_, _}: (c, {==})

def step(+o: U32, +a: Tree.Tree<U32>, e: E.Entry) ->
    {W.write(o, a, e) == W.selected(Step.good(o, M.dlen(e), M.nlen(e), M.name(e)),
      W.written(U32.is_lt(100, M.nlen(e)), o, a, M.nlen(e), M.name(e), M.dlen(e), M.data(e), M.kind(e), M.mode(e))) : Maybe<&2, W.Buffer>}:
  match e:
    case E.File{_, _, _, _}: {==}
    case E.Dir{_, _}: {==}

def choose(long: Bool, +e: E.Entry, +o: U32, +a: Tree.Tree<U32>, +q: Nat, +lim: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), +hc: N.lt(U32.to_nat(4294967295), lim),
    +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +ca: {G.Canon(o, a) == True{} : Bool}, align: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat},
    +cs: {G.Canon(M.nlen(e), M.name(e)) == True{} : Bool}, +cb: {G.Canon(M.dlen(e), M.data(e)) == True{} : Bool},
    test: {U32.is_lt(100, M.nlen(e)) == long : Bool},
    nz: {U32.is_ne(M.nlen(e), 0) == True{} : Bool}, room: {Tar.enc.room(o, M.dlen(e), M.nlen(e), long) == True{} : Bool},
    miss: {Step.found(M.nlen(e), M.name(e)) == None{} : Maybe<&2, U32>}) ->
    Run.Next(e, W.Buf{o, a}, W.written(long, o, a, M.nlen(e), M.name(e), M.dlen(e), M.data(e), M.kind(e), M.mode(e))):
  match long:
    case False{}:
      +n = M.nlen(e)
      +short : N.le(U32.to_nat(n), 100n) = N.le_of_not_lt(100n, U32.to_nat(n), (%L.u32_is_lt_nat(100, n) : {_ == False{} : Bool}; test))
      Short.run(e, o, a, lim, q, full, hu, hc, rh, cs, cb, ca, align, short, Ready.no_nul(n, M.name(e), nz, miss), room)
    case True{}:
      Pax.run(e, o, a, lim, q, full, hu, hc, rh, cs, cb, ca, align, test, nz, room)

def guards(+e: E.Entry, +o: U32, +a: Tree.Tree<U32>, +q: Nat, +lim: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), +hc: N.lt(U32.to_nat(4294967295), lim),
    +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +ca: {G.Canon(o, a) == True{} : Bool}, align: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat},
    cn: {G.Canon(M.nlen(e), M.name(e)) == True{} : Bool}, cd: {G.Canon(M.dlen(e), M.data(e)) == True{} : Bool},
    check: {U32.is_ne(M.nlen(e), 0) == True{} : Bool} & {Tar.enc.room(o, M.dlen(e), M.nlen(e), U32.is_lt(100, M.nlen(e))) == True{} : Bool} &
      {Step.found(M.nlen(e), M.name(e)) == None{} : Maybe<&2, U32>}) ->
    Run.Next(e, W.Buf{o, a}, W.written(U32.is_lt(100, M.nlen(e)), o, a, M.nlen(e), M.name(e), M.dlen(e), M.data(e), M.kind(e), M.mode(e))):
  (nz, room, no_hit) = check
  choose(U32.is_lt(100, M.nlen(e)), e, o, a, q, lim, full, hu, hc, rh, ca, align, cn, cd, {==}, nz, room, no_hit)

def accepted(+e: E.Entry, +o: U32, +a: Tree.Tree<U32>, +dst: W.Buffer, +q: Nat, +lim: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), +hc: N.lt(U32.to_nat(4294967295), lim),
    +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +ca: {G.Canon(o, a) == True{} : Bool}, align: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat},
    cs: {G.Canon(M.nlen(e), M.name(e)) == True{} : Bool} & {G.Canon(M.dlen(e), M.data(e)) == True{} : Bool},
    eq: {Step.good(o, M.dlen(e), M.nlen(e), M.name(e)) == True{} : Bool} &
      {W.written(U32.is_lt(100, M.nlen(e)), o, a, M.nlen(e), M.name(e), M.dlen(e), M.data(e), M.kind(e), M.mode(e)) == dst : W.Buffer}) ->
    Run.Next(e, W.Buf{o, a}, dst):
  (cn, cd) = cs
  (+ok, finished) = eq
  %finished : Run.Next(e, W.Buf{o, a}, _)
  guards(e, o, a, q, lim, full, hu, hc, rh, ca, align, cn, cd, Ready.guards(o, M.dlen(e), M.nlen(e), M.name(e), ok))

def src(+e: E.Entry, +a: W.Buffer, +dst: W.Buffer, +lim: Nat, +cap: U32,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), +hc: N.lt(U32.to_nat(4294967295), lim),
    +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), c: Canon.entry(E.entry(e)), g: Run.Good(a, cap),
    eq: {W.write(Run.len(a), Run.tree(a), e) == Some{dst} : Maybe<&2, W.Buffer>}) -> Run.Next(e, a, dst):
  match a g:
    case W.Buf{+o, +t} Tuple{+ca, Tuple{+q, Tuple{align, _}}}:
      accepted(e, o, t, dst, q, lim, full, hu, hc, rh, ca, align, fields(e, c),
        Ready.selected(Step.good(o, M.dlen(e), M.nlen(e), M.name(e)),
          W.written(U32.is_lt(100, M.nlen(e)), o, t, M.nlen(e), M.name(e), M.dlen(e), M.data(e), M.kind(e), M.mode(e)), dst,
          (%step(o, t, e) : {_ == Some{dst} : Maybe<&2, W.Buffer>}; eq)))

def hop(+e: E.Entry, +a: W.Buffer, +dst: W.Buffer, c: Canon.entry(E.entry(e)), g: Run.Good(a, 4294967295),
    eq: {W.write(Run.len(a), Run.tree(a), e) == Some{dst} : Maybe<&2, W.Buffer>}) -> Run.Next(e, a, dst):
  src(e, a, dst, L.pow2(32n), 4294967295, {==}, N.le_refl(L.pow2(32n)), L.u32_to_nat_lt(4294967295),
    (%Equal.sym(Nat, Nat.add(U32.to_nat(512), 3n), U32.to_nat(515), {==}) : N.lt(_, L.pow2(32n)); L.u32_to_nat_lt(515)), c, g, eq)
