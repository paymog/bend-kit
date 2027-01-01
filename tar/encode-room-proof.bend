import Base
import ./tar.bend as Tar
import ./pax-width-proof.bend as W
import ../bytes/canonical-model.bend as M
import ../bytes/decimal-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def before(+total: U32, +used: U32, +rest: Nat, +h: N.le(U32.to_nat(used), U32.to_nat(total)), room: N.le(rest, U32.to_nat(U32.sub(total, used)))) ->
    N.le(Nat.add(U32.to_nat(used), rest), U32.to_nat(total)):
  +x = U32.to_nat(used)
  +a = U32.to_nat(total)
  +b = U32.to_nat(U32.sub(total, used))
  %L.u32_sub_prefix(total, used, a, h, {==}) : N.le(Nat.add(x, rest), _)
  N.add_le_add_left(rest, b, x, room)

def data_fit(+r0: U32, +d: U32) -> Bool:
  +pd = Tar.pad(d)
  Bool.and(U32.is_le(1536, r0), Bool.and(U32.is_le(d, pd), U32.is_le(pd, U32.sub(r0, 1536))))

def path_fit(+r1: U32, +nl: U32, +long: Bool) -> Bool:
  +l = Tar.rec.len(nl)
  +pl = Tar.pad(l)
  Bool.or(Bool.not(long), Bool.and(U32.is_le(nl, 4294967040), Bool.and(U32.is_le(l, pl), Bool.and(U32.is_le(512, r1), U32.is_le(pl, U32.sub(r1, 512))))))

def data_ok(+o: U32, +d: U32, +nl: U32, +long: Bool, h: {Tar.enc.room(o, d, nl, long) == True{} : Bool}) -> {data_fit(U32.sub(4294967295, o), d) == True{} : Bool}:
  +r0 = U32.sub(4294967295, o)
  M.and_left(data_fit(r0, d), path_fit(U32.sub(U32.sub(r0, 1536), Tar.pad(d)), nl, long), h)

def path_ok(+o: U32, +d: U32, +nl: U32, h: {Tar.enc.room(o, d, nl, True{}) == True{} : Bool}) -> {path_fit(U32.sub(U32.sub(U32.sub(4294967295, o), 1536), Tar.pad(d)), nl, True{}) == True{} : Bool}:
  +r0 = U32.sub(4294967295, o)
  M.and_right(data_fit(r0, d), path_fit(U32.sub(U32.sub(r0, 1536), Tar.pad(d)), nl, True{}), h)

def DataRoom(+o: U32, +d: U32) -> Type:
  {U32.is_le(d, Tar.pad(d)) == True{} : Bool} &
  N.le(Nat.add(U32.to_nat(o), Nat.add(1536n, U32.to_nat(Tar.pad(d)))), U32.to_nat(4294967295))

def data_room(+o: U32, +d: U32, +r0: U32, r: {r0 == U32.sub(4294967295, o) : U32},
    +good: {data_fit(r0, d) == True{} : Bool}) -> DataRoom(o, d):
  +pd = Tar.pad(d)
  +rest = U32.sub(r0, 1536)
  +hs = M.and_left(U32.is_le(1536, r0), Bool.and(U32.is_le(d, pd), U32.is_le(pd, rest)), good)
  +tail = M.and_right(U32.is_le(1536, r0), Bool.and(U32.is_le(d, pd), U32.is_le(pd, rest)), good)
  +hd = M.and_left(U32.is_le(d, pd), U32.is_le(pd, rest), tail)
  +hf = M.and_right(U32.is_le(d, pd), U32.is_le(pd, rest), tail)
  (hd, before(4294967295, o, Nat.add(1536n, U32.to_nat(pd)), W.le_nat(o, 4294967295, D.u32_le_max(o)),
    (%r : N.le(Nat.add(1536n, U32.to_nat(pd)), U32.to_nat(_)); before(r0, 1536, U32.to_nat(pd), W.le_nat(1536, r0, hs), W.le_nat(pd, rest, hf)))))

def path_limits(+r: U32, +nl: U32, +l: U32, +pl: U32,
    +ok: {Bool.and(U32.is_le(nl, 4294967040), Bool.and(U32.is_le(l, pl), Bool.and(U32.is_le(512, r), U32.is_le(pl, U32.sub(r, 512))))) == True{} : Bool}) ->
    {U32.is_le(nl, 4294967040) == True{} : Bool} & {U32.is_le(l, pl) == True{} : Bool} &
    N.le(Nat.add(512n, U32.to_nat(pl)), U32.to_nat(r)):
  +a = U32.is_le(nl, 4294967040)
  +b = U32.is_le(l, pl)
  +c = U32.is_le(512, r)
  +d = U32.is_le(pl, U32.sub(r, 512))
  +rest = M.and_right(a, Bool.and(b, Bool.and(c, d)), ok)
  +last = M.and_right(b, Bool.and(c, d), rest)
  (M.and_left(a, Bool.and(b, Bool.and(c, d)), ok), M.and_left(b, Bool.and(c, d), rest),
   before(r, 512, U32.to_nat(pl), W.le_nat(512, r, M.and_left(c, d, last)), W.le_nat(pl, U32.sub(r, 512), M.and_right(c, d, last))))

def PathRoom(+o: U32, +d: U32, +nl: U32) -> Type:
  {U32.is_le(nl, 4294967040) == True{} : Bool} &
  {U32.is_le(Tar.rec.len(nl), Tar.pad(Tar.rec.len(nl))) == True{} : Bool} &
  N.le(Nat.add(U32.to_nat(o), Nat.add(1536n, Nat.add(U32.to_nat(Tar.pad(d)), Nat.add(512n, U32.to_nat(Tar.pad(Tar.rec.len(nl))))))), U32.to_nat(4294967295))

def combine(+o: U32, +d: U32, +nl: U32, +r0: U32, +r: {r0 == U32.sub(4294967295, o) : U32},
    +ok: {data_fit(r0, d) == True{} : Bool},
    path: {U32.is_le(nl, 4294967040) == True{} : Bool} &
    {U32.is_le(Tar.rec.len(nl), Tar.pad(Tar.rec.len(nl))) == True{} : Bool} &
    N.le(Nat.add(512n, U32.to_nat(Tar.pad(Tar.rec.len(nl)))), U32.to_nat(U32.sub(U32.sub(r0, 1536), Tar.pad(d))))) -> PathRoom(o, d, nl):
  (nl_bound, file, p_room) = path
  +pd = Tar.pad(d)
  +rest = U32.sub(r0, 1536)
  +pl = Tar.pad(Tar.rec.len(nl))
  +pa = Nat.add(512n, U32.to_nat(pl))
  +payload = Nat.add(U32.to_nat(pd), pa)
  +hs = M.and_left(U32.is_le(1536, r0), Bool.and(U32.is_le(d, pd), U32.is_le(pd, rest)), ok)
  +tail = M.and_right(U32.is_le(1536, r0), Bool.and(U32.is_le(d, pd), U32.is_le(pd, rest)), ok)
  +hp = M.and_right(U32.is_le(d, pd), U32.is_le(pd, rest), tail)
  (nl_bound, file,
   before(4294967295, o, Nat.add(1536n, payload), W.le_nat(o, 4294967295, D.u32_le_max(o)),
     (%r : N.le(Nat.add(1536n, payload), U32.to_nat(_));
      before(r0, 1536, payload, W.le_nat(1536, r0, hs), before(rest, pd, pa, W.le_nat(pd, rest, hp), p_room)))))

def accepted(+o: U32, +d: U32, +nl: U32, +ok: {Tar.enc.room(o, d, nl, True{}) == True{} : Bool}) -> PathRoom(o, d, nl):
  +r0 = U32.sub(4294967295, o)
  +r1 = U32.sub(U32.sub(r0, 1536), Tar.pad(d))
  +l = Tar.rec.len(nl)
  combine(o, d, nl, r0, {==}, data_ok(o, d, nl, True{}, ok), path_limits(r1, nl, l, Tar.pad(l), path_ok(o, d, nl, ok)))
