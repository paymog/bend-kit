import Base
import ./regex.bend as R
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def tag(mask: List<&2, Maybe<&2, U32>>, +src: U32) -> List<&2, Maybe<&2, U32>>:
  List.append(&2, Maybe<&2, U32>, mask, [Some{src}])

def origin(mask: List<&2, Maybe<&2, U32>>, +src: U32) -> {R.sym.src(tag(mask, src)) == src : U32}:
  match mask:
    case Nil{}:
      {==}
    case Con{None{}, Nil{}}:
      {==}
    case Con{Some{_}, Nil{}}:
      {==}
    case Con{None{}, Con{h, t}}:
      origin(h <> t, src)
    case Con{Some{_}, Con{h, t}}:
      origin(h <> t, src)

def positions(mask: List<&2, Maybe<&2, U32>>, +i: U32) -> List<&2, U32>:
  match mask:
    case Nil{}:
      Nil{}
    case Con{None{}, t}:
      positions(t, (i + 1 : U32))
    case Con{Some{_}, t}:
      i <> positions(t, (i + 1 : U32))

def positions.agree(mask: List<&2, Maybe<&2, U32>>, +src: U32, +i: U32) ->
    {R.sym.saves(tag(mask, src), i) == positions(mask, i) : List<&2, U32>}:
  match mask:
    case Nil{}:
      {==}
    case Con{None{}, Nil{}}:
      {==}
    case Con{Some{_}, Nil{}}:
      {==}
    case Con{None{}, Con{h, t}}:
      positions.agree(h <> t, src, (i + 1 : U32))
    case Con{Some{_}, Con{+h, +t}}:
      +j = (i + 1 : U32)
      Equal.cong(List<&2, U32>, List<&2, U32>, out => i <> out, R.sym.saves(tag(h <> t, src), j), positions(h <> t, j), positions.agree(h <> t, src, j))

def mark(+mask: List<&2, Maybe<&2, U32>>, +k: Nat) -> List<&2, Maybe<&2, U32>>:
  List.set(&2, Maybe<&2, U32>, mask, k, Some{0})

def tag.mark(mask: List<&2, Maybe<&2, U32>>, k: Nat, +src: U32, fit: N.lt(k, List.length(&2, Maybe<&2, U32>, mask))) ->
    {List.set(&2, Maybe<&2, U32>, tag(mask, src), k, Some{0}) == tag(mark(mask, k), src) : List<&2, Maybe<&2, U32>>}:
  match mask k:
    case Nil{} j:
      Empty.absurd({List.set(&2, Maybe<&2, U32>, [Some{src}], j, Some{0}) == [Some{src}] : List<&2, Maybe<&2, U32>>},
        N.lt_zero(j)(fit))
    case Con{_, _} 0n:
      {==}
    case Con{+h, +t} 1n+j:
      Equal.cong(List<&2, Maybe<&2, U32>>, List<&2, Maybe<&2, U32>>, xs => h <> xs,
        List.set(&2, Maybe<&2, U32>, tag(t, src), j, Some{0}), tag(mark(t, j), src), tag.mark(t, j, src, fit))

def save(+slots: List<&2, Maybe<&2, U32>>, +k: Nat, +p: U32) -> List<&2, Maybe<&2, U32>>:
  List.set(&2, Maybe<&2, U32>, slots, k, Some{p})

def save.once(slots: List<&2, Maybe<&2, U32>>, k: Nat, +p: U32) ->
    {save(save(slots, k, p), k, p) == save(slots, k, p) : List<&2, Maybe<&2, U32>>}:
  match slots k:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+h, +t} 1n+j:
      Equal.cong(List<&2, Maybe<&2, U32>>, List<&2, Maybe<&2, U32>>, xs => h <> xs, save(save(t, j, p), j, p), save(t, j, p), save.once(t, j, p))

def save.swap(slots: List<&2, Maybe<&2, U32>>, i: Nat, j: Nat, +p: U32) ->
    {save(save(slots, i, p), j, p) == save(save(slots, j, p), i, p) : List<&2, Maybe<&2, U32>>}:
  match slots i j:
    case Nil{} _ _:
      {==}
    case Con{_, _} 0n 0n:
      {==}
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{+h, +t} 1n+a 1n+b:
      Equal.cong(List<&2, Maybe<&2, U32>>, List<&2, Maybe<&2, U32>>, xs => h <> xs,
        save(save(t, a, p), b, p), save(save(t, b, p), a, p), save.swap(t, a, b, p))

def saves.swap(writes: List<&2, U32>, +init: List<&2, Maybe<&2, U32>>, +k: Nat, +p: U32) ->
    {R.saves.put(writes, save(init, k, p), p) == save(R.saves.put(writes, init, p), k, p) : List<&2, Maybe<&2, U32>>}:
  match writes:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +j = U32.to_nat(h)
      %Equal.sym(List<&2, Maybe<&2, U32>>, save(save(init, k, p), j, p), save(save(init, j, p), k, p), save.swap(init, k, j, p)) :
        {R.saves.put(t, _, p) == save(R.saves.put(t, save(init, j, p), p), k, p) : List<&2, Maybe<&2, U32>>}
      saves.swap(t, save(init, j, p), k, p)

def saves.once(+writes: List<&2, U32>, +init: List<&2, Maybe<&2, U32>>, +k: Nat, +p: U32) ->
    {R.saves.put(writes, save(init, k, p), p) == save(R.saves.put(writes, save(init, k, p), p), k, p) : List<&2, Maybe<&2, U32>>}:
  %save.once(init, k, p) : {R.saves.put(writes, _, p) == save(R.saves.put(writes, save(init, k, p), p), k, p) : List<&2, Maybe<&2, U32>>}
  saves.swap(writes, save(init, k, p), k, p)

def patched(+mask: List<&2, Maybe<&2, U32>>, +i: U32, init: List<&2, Maybe<&2, U32>>, +p: U32) -> List<&2, Maybe<&2, U32>>:
  R.saves.put(positions(mask, i), init, p)

# Setting a symbolic slot commutes with applying the corresponding real
# save, even when a nullable path writes the same slot more than once.
def patch.mark(mask: List<&2, Maybe<&2, U32>>, k: Nat, +i: U32, +init: List<&2, Maybe<&2, U32>>, +p: U32,
    fit: N.lt(k, List.length(&2, Maybe<&2, U32>, mask))) ->
    {patched(mark(mask, k), i, init, p) == save(patched(mask, i, init, p), U32.to_nat(Packed.advance(k, i)), p) : List<&2, Maybe<&2, U32>>}:
  match mask k:
    case Nil{} j:
      Empty.absurd({init == save(init, U32.to_nat(Packed.advance(j, i)), p) : List<&2, Maybe<&2, U32>>}, N.lt_zero(j)(fit))
    case Con{None{}, +t} 0n:
      saves.swap(positions(t, (i + 1 : U32)), init, U32.to_nat(i), p)
    case Con{Some{_}, +t} 0n:
      saves.once(positions(t, (i + 1 : U32)), init, U32.to_nat(i), p)
    case Con{None{}, t} 1n+j:
      patch.mark(t, j, (i + 1 : U32), init, p, fit)
    case Con{Some{_}, t} 1n+j:
      patch.mark(t, j, (i + 1 : U32), save(init, U32.to_nat(i), p), p, fit)

# An encoded capture payload replays against its unchanged source thread.
def replay.caps(+mask: List<&2, Maybe<&2, U32>>, +src: U32, +pc: U32,
    +ths: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32) ->
    {R.replay(R.sym.outs([R.Th{pc, tag(mask, src)}]), ths, init, pos) ==
      [R.Th{pc, patched(mask, 0, R.caps.of(src, ths, init), pos)}] : List<&2, R.Th>}:
  +s = R.sym.saves(tag(mask, src), 0)
  +r = R.sym.src(tag(mask, src))
  +writes = positions(mask, 0)
  Equal.trans(List<&2, R.Th>,
    [R.Th{pc, R.saves.put(s, R.caps.of(r, ths, init), pos)}],
    [R.Th{pc, R.saves.put(writes, R.caps.of(r, ths, init), pos)}],
    [R.Th{pc, R.saves.put(writes, R.caps.of(src, ths, init), pos)}],
    Equal.cong(List<&2, U32>, List<&2, R.Th>,
      ws => [R.Th{pc, R.saves.put(ws, R.caps.of(r, ths, init), pos)}],
      s, writes, positions.agree(mask, src, 0)),
    Equal.cong(U32, List<&2, R.Th>,
      i => [R.Th{pc, R.saves.put(writes, R.caps.of(i, ths, init), pos)}],
      r, src, origin(mask, src)))

def stored.stack(st: R.Cl) -> List<&2, R.Th>:
  R.Cl{stack, _, _} = st
  stack

def stored(+mask: List<&2, Maybe<&2, U32>>, +src: U32, +pc: U32, +k: U32, +pos: U32) -> List<&2, R.Th>:
  stored.stack(R.close.inst(Some{R.ISave{k}}, pc, tag(mask, src), Nil{}, R.TTip{}, Nil{}, pos, None{}, None{}))

# Learning a save leaves the source index intact and replays the real write at
# the new input position (the symbolic write itself uses position zero).
def replay.save(+mask: List<&2, Maybe<&2, U32>>, +src: U32, +pc: U32, +k: U32,
    +ths: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32,
    +fit: N.lt(U32.to_nat(k), List.length(&2, Maybe<&2, U32>, mask))) ->
    {R.replay(R.sym.outs(stored(mask, src, pc, k, 0)), ths, init, pos) ==
      [R.Th{(pc + 1 : U32), save(patched(mask, 0, R.caps.of(src, ths, init), pos), U32.to_nat(k), pos)}] : List<&2, R.Th>}:
  +j = U32.to_nat(k)
  +q = (pc + 1 : U32)
  +caps = R.caps.of(src, ths, init)
  +marked = mark(mask, j)
  +word = Packed.advance_value(k, L.pow2(32n), L.u32_to_nat_lt(k), N.le_refl(L.pow2(32n)))
  +replayed = patched(mask, 0, caps, pos)
  +slot = Equal.cong(U32, List<&2, Maybe<&2, U32>>, i => save(replayed, U32.to_nat(i), pos),
    Packed.advance(j, 0), k, word)
  +real = Equal.trans(List<&2, Maybe<&2, U32>>, patched(marked, 0, caps, pos),
    save(replayed, U32.to_nat(Packed.advance(j, 0)), pos), save(replayed, j, pos),
    patch.mark(mask, j, 0, caps, pos, fit), slot)
  +tagged = Equal.cong(List<&2, Maybe<&2, U32>>, List<&2, R.Th>,
    slots => R.replay(R.sym.outs([R.Th{q, slots}]), ths, init, pos),
    save(tag(mask, src), j, 0), tag(marked, src), tag.mark(mask, j, src, fit))
  +symbolic = Equal.trans(List<&2, R.Th>,
    R.replay(R.sym.outs(stored(mask, src, pc, k, 0)), ths, init, pos),
    R.replay(R.sym.outs([R.Th{q, tag(marked, src)}]), ths, init, pos),
    [R.Th{q, patched(marked, 0, caps, pos)}],
    tagged, replay.caps(marked, src, q, ths, init, pos))
  Equal.trans(List<&2, R.Th>,
    R.replay(R.sym.outs(stored(mask, src, pc, k, 0)), ths, init, pos),
    [R.Th{q, patched(marked, 0, caps, pos)}], [R.Th{q, save(replayed, j, pos)}],
    symbolic, Equal.cong(List<&2, Maybe<&2, U32>>, List<&2, R.Th>, xs => [R.Th{q, xs}],
      patched(marked, 0, caps, pos), save(replayed, j, pos), real))
