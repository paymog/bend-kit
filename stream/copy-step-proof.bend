import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./copy-model.bend as M
import ./copy-list-proof.bend as ListP

def cmp_prefix(n: Nat, +a: Nat, +b: Nat) -> {Nat.is_lt(Nat.add(n, a), Nat.add(n, b)) == Nat.is_lt(a, b) : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: cmp_prefix(p, a, b)

def result(+used: Nat, +cap: Nat, +src: M.Octets(), +buf: M.Octets(), +tail: M.Octets(),
    cap_split: {Nat.add(M.size(buf), used) == cap : Nat}, src_split: {M.cat(buf, tail) == src : M.Octets()}) ->
    {M.prepend(buf, M.expected(used, tail)) == M.expected(cap, src) : M.Copy}:
  +n = M.size(buf)
  +m = M.size(tail)
  +data = M.cat(buf, M.take(tail, used))
  +more = Nat.is_lt(used, m)
  %cap_split : {M.Copied{data, more} == M.expected(_, src) : M.Copy}
  %src_split : {M.Copied{data, more} == M.expected(Nat.add(n, used), _) : M.Copy}
  %Equal.sym(Nat, M.size(M.cat(buf, tail)), Nat.add(n, m), ListP.size_cat(buf, tail)) :
    {M.Copied{data, more} == M.Copied{M.take(M.cat(buf, tail), Nat.add(n, used)), Nat.is_lt(Nat.add(n, used), _)} : M.Copy}
  %Equal.sym(Bool, Nat.is_lt(Nat.add(n, used), Nat.add(n, m)), more, cmp_prefix(n, used, m)) :
    {M.Copied{data, more} == M.Copied{M.take(M.cat(buf, tail), Nat.add(n, used)), _} : M.Copy}
  %Equal.sym(M.Octets(), M.take(M.cat(buf, tail), Nat.add(n, used)), data, ListP.take_prefix(buf, tail, used)) :
    {M.Copied{data, more} == M.Copied{_, more} : M.Copy}
  {==}

def fuel_left(n: Nat, +rem: Nat, +f: Nat, positive: N.lt(0n, n), h: N.le(Nat.add(n, rem), f)) -> N.le(1n+rem, f):
  match n:
    case 0n: Empty.absurd(N.le(1n+rem, f), N.lt_irrefl(0n)(positive))
    case 1n+ +p:
      bound : N.le(rem, Nat.add(p, rem)) = (%N.add_comm(rem, p) : N.le(rem, _); N.le_add_right(rem, p))
      N.le_trans(1n+rem, 1n+Nat.add(p, rem), f, N.add_le_add_left(rem, Nat.add(p, rem), 1n, bound), h)
