import Base
import ./regex.bend as R
import ./capture-saves-proof.bend as Save
import bend-mathlib@0.8.0.0/nat.bend as N

# A symbolic capture list has one marker per real slot, then a mandatory
# source index which the writer must never touch.
def Ready(slots: Nat, caps: List<&2, Maybe<&2, U32>>) -> Data:
  match slots caps:
    case 0n Con{Some{_}, Nil{}}:
      Unit
    case 0n _:
      Empty
    case 1n+n Con{_, t}:
      Ready(n, t)
    case 1n+_ Nil{}:
      Empty

def fresh(slots: Nat, +src: U32) -> Ready(slots, R.sym.caps(slots, src)):
  match slots:
    case 0n:
      Unit{}
    case 1n+n:
      fresh(n, src)

def tag.ready(mask: List<&2, Maybe<&2, U32>>, +src: U32) -> Ready(List.length(&2, Maybe<&2, U32>, mask), Save.tag(mask, src)):
  match mask:
    case Nil{}:
      Unit{}
    case Con{_, t}:
      tag.ready(t, src)

def mark.ready(slots: Nat, caps: List<&2, Maybe<&2, U32>>, k: Nat, r: Ready(slots, caps), fit: N.lt(k, slots)) ->
    Ready(slots, Save.mark(caps, k)):
  match slots caps k:
    case 0n +xs +j:
      Empty.absurd(Ready(0n, Save.mark(xs, j)), N.lt_zero(j)(fit))
    case 1n+n Nil{} +j:
      Empty.absurd(Ready(1n+n, Save.mark(Nil{}, j)), r)
    case 1n+_ Con{_, _} 0n:
      r
    case 1n+n Con{_, t} 1n+j:
      mark.ready(n, t, j, r, fit)

def Decoded(+slots: Nat, +caps: List<&2, Maybe<&2, U32>>) -> Type:
  &mask: List<&2, Maybe<&2, U32>> -> &src: U32 ->
    {List.length(&2, Maybe<&2, U32>, mask) == slots : Nat} & {caps == Save.tag(mask, src) : List<&2, Maybe<&2, U32>>}

def prepend(+n: Nat, +h: Maybe<&2, U32>, +src: List<&2, Maybe<&2, U32>>, desc: Decoded(n, src)) -> Decoded(1n+n, h <> src):
  (+mask, (+id, (len, eq))) = desc
  (h <> mask, (id, (Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Maybe<&2, U32>, mask), n, len),
    Equal.cong(List<&2, Maybe<&2, U32>>, List<&2, Maybe<&2, U32>>, t => h <> t, src, Save.tag(mask, id), eq))))

def decode(slots: Nat, caps: List<&2, Maybe<&2, U32>>, valid: Ready(slots, caps)) -> Decoded(slots, caps):
  match slots caps:
    case 0n Con{Some{src}, Nil{}}:
      (Nil{}, (src, ({==}, {==})))
    case 0n Nil{}:
      Empty.absurd(Decoded(0n, Nil{}), valid)
    case 0n Con{None{}, +t}:
      Empty.absurd(Decoded(0n, None{} <> t), valid)
    case 0n Con{Some{+src}, Con{+h, +t}}:
      Empty.absurd(Decoded(0n, Some{src} <> h <> t), valid)
    case 1n+ +n Con{+h, +t}:
      prepend(n, h, t, decode(n, t, valid))
    case 1n+n Nil{}:
      Empty.absurd(Decoded(1n+n, Nil{}), valid)

def caps.put(+caps: List<&2, Maybe<&2, U32>>, +ths: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32) -> List<&2, Maybe<&2, U32>>:
  R.saves.put(R.sym.saves(caps, 0), R.caps.of(R.sym.src(caps), ths, init), pos)

def payload(xs: List<&2, R.Th>) -> List<&2, Maybe<&2, U32>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{R.Th{_, caps}, _}:
      caps

def restore.tag(+mask: List<&2, Maybe<&2, U32>>, +src: U32, +k: U32, +ths: List<&2, R.Th>,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, room: N.lt(U32.to_nat(k), List.length(&2, Maybe<&2, U32>, mask))) ->
    {caps.put(Save.mark(Save.tag(mask, src), U32.to_nat(k)), ths, init, pos) ==
      Save.save(caps.put(Save.tag(mask, src), ths, init, pos), U32.to_nat(k), pos) : List<&2, Maybe<&2, U32>>}:
  +j = U32.to_nat(k)
  +enc = Save.tag(mask, src)
  +plain = caps.put(enc, ths, init, pos)
  +patch = Save.patched(mask, 0, R.caps.of(src, ths, init), pos)
  +written = caps.put(Save.mark(enc, j), ths, init, pos)
  +base = Equal.cong(List<&2, R.Th>, List<&2, Maybe<&2, U32>>, payload,
    R.replay(R.sym.outs([R.Th{0, enc}]), ths, init, pos), [R.Th{0, patch}],
    Save.replay.caps(mask, src, 0, ths, init, pos))
  +step = Equal.cong(List<&2, R.Th>, List<&2, Maybe<&2, U32>>, payload,
    R.replay(R.sym.outs(Save.stored(mask, src, 0, k, 0)), ths, init, pos),
    [R.Th{1, Save.save(patch, j, pos)}], Save.replay.save(mask, src, 0, k, ths, init, pos, room))
  Equal.trans(List<&2, Maybe<&2, U32>>, written, Save.save(patch, j, pos), Save.save(plain, j, pos), step,
    Equal.cong(List<&2, Maybe<&2, U32>>, List<&2, Maybe<&2, U32>>, cs => Save.save(cs, j, pos),
      patch, plain, Equal.sym(List<&2, Maybe<&2, U32>>, plain, patch, base)))

def restore.decoded(+slots: Nat, +caps: List<&2, Maybe<&2, U32>>, +k: U32, +ths: List<&2, R.Th>,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, description: Decoded(slots, caps), fit: N.lt(U32.to_nat(k), slots)) ->
    {caps.put(Save.mark(caps, U32.to_nat(k)), ths, init, pos) ==
      Save.save(caps.put(caps, ths, init, pos), U32.to_nat(k), pos) : List<&2, Maybe<&2, U32>>}:
  (+mask, (+src, (len, eq))) = description
  %Equal.sym(List<&2, Maybe<&2, U32>>, caps, Save.tag(mask, src), eq) :
    {caps.put(Save.mark(_, U32.to_nat(k)), ths, init, pos) ==
      Save.save(caps.put(_, ths, init, pos), U32.to_nat(k), pos) : List<&2, Maybe<&2, U32>>}
  restore.tag(mask, src, k, ths, init, pos,
    (%Equal.sym(Nat, List.length(&2, Maybe<&2, U32>, mask), slots, len) : N.lt(U32.to_nat(k), _); fit))

def restore(+slots: Nat, +caps: List<&2, Maybe<&2, U32>>, +k: U32, +ths: List<&2, R.Th>,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, valid: Ready(slots, caps), fit: N.lt(U32.to_nat(k), slots)) ->
    {caps.put(Save.mark(caps, U32.to_nat(k)), ths, init, pos) ==
      Save.save(caps.put(caps, ths, init, pos), U32.to_nat(k), pos) : List<&2, Maybe<&2, U32>>}:
  restore.decoded(slots, caps, k, ths, init, pos, decode(slots, caps, valid), fit)
