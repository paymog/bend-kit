import Base
import ./pure.bend as D
import ./query-pack-proof.bend as Pack
import ../bytes/append-proof.bend as P
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fixed.length(+fixed: String, +last: String) -> Nat:
  2n+Nat.add(String.length(fixed), String.length(last))

def labels.length(+xs: List<&2, String>, +last: String) ->
  {String.length(Pack.fields(xs, last)) == Nat.add(D.labels.len(xs), String.length(last)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+l, +tail}:
      +w = String.length(l)
      +h = Pack.fields(tail, last)
      +n = D.labels.len(tail)
      +k = String.length(last)
      %Equal.sym(Nat, String.length(l ++ h), Nat.add(w, String.length(h)), P.length_append(l, h)) : {1n+_ == 1n+Nat.add(Nat.add(w, n), k) : Nat}
      %Equal.sym(Nat, String.length(h), Nat.add(n, k), labels.length(tail, last)) : {1n+Nat.add(w, _) == 1n+Nat.add(Nat.add(w, n), k) : Nat}
      Equal.cong(Nat, Nat, a => 1n+a, Nat.add(w, Nat.add(n, k)), Nat.add(Nat.add(w, n), k),
        Equal.sym(Nat, Nat.add(Nat.add(w, n), k), Nat.add(w, Nat.add(n, k)), N.add_assoc(w,n,k)))

def wire.length(+id: U32, +xs: List<&2, String>, +fixed: String, +last: String) ->
  {String.length(Pack.wire(id, xs, fixed, last)) == Nat.add(fixed.length(fixed,last), D.labels.len(xs)) : Nat}:
  +f = String.length(fixed)
  +lastn = String.length(last)
  +n = D.labels.len(xs)
  +p = Pack.fields(xs, last)
  %Equal.sym(Nat, String.length(fixed ++ p), Nat.add(f, String.length(p)), P.length_append(fixed, p)) : {2n+_ == 2n+Nat.add(Nat.add(f, lastn), n) : Nat}
  %Equal.sym(Nat, String.length(p), Nat.add(n, lastn), labels.length(xs, last)) : {2n+Nat.add(f, _) == 2n+Nat.add(Nat.add(f, lastn), n) : Nat}
  %Equal.sym(Nat, Nat.add(n, lastn), Nat.add(lastn, n), N.add_comm(n, lastn)) : {2n+Nat.add(f, _) == 2n+Nat.add(Nat.add(f, lastn), n) : Nat}
  Equal.cong(Nat, Nat, a => 2n+a, Nat.add(f, Nat.add(lastn, n)), Nat.add(Nat.add(f, lastn), n),
    Equal.sym(Nat, Nat.add(Nat.add(f, lastn), n), Nat.add(f, Nat.add(lastn, n)), N.add_assoc(f,lastn,n)))

def count.word(+n: U32, +k: Nat, +total: Nat, ec: {U32.to_nat(n) == Nat.add(k, 0n) : Nat}, length: {k == total : Nat}) ->
  {n == U32.from_nat(total) : U32}:
  Equal.trans(U32, n, U32.from_nat(U32.to_nat(n)), U32.from_nat(total), Equal.sym(U32, U32.from_nat(U32.to_nat(n)), n, L.u32_from_to_nat(n)),
    Equal.cong(Nat, U32, v => U32.from_nat(v), U32.to_nat(n), total,
      Equal.trans(Nat, U32.to_nat(n), Nat.add(k, 0n), total, ec,
        Equal.trans(Nat, Nat.add(k, 0n), k, total, N.add_zero(k), length))))

def bound.zero(+k: Nat, +lim: Nat, h: N.lt(k,lim)) -> N.lt(Nat.add(k,0n),lim):
  %Equal.sym(Nat,Nat.add(k,0n),k,N.add_zero(k)) : N.lt(_,lim)
  h

def count(+s: String, +total: Nat, +lim: Nat, cap: N.le(lim, L.pow2(32n)), h: N.lt(String.length(s), lim), length: {String.length(s) == total : Nat}) ->
  {Bytes.count(s, 0) == U32.from_nat(total) : U32}:
  %Hub.count(s,0) : {_ == U32.from_nat(total) : U32}
  count.word(Local.count(s,0),String.length(s),total,P.count_nat(s,0,lim,cap,bound.zero(String.length(s),lim,h)),length)

def packet(+id: U32, +xs: List<&2, String>, +fixed: String, +last: String, +n: U32,
  h: {Bytes.count(Pack.wire(id,xs,fixed,last), 0) == n : U32}) ->
  {D.packet.buffer(id, xs, n, fixed, last) == Bytes.from_string(Pack.wire(id,xs,fixed,last)) : Bytes.Bytes}:
  +s = Pack.wire(id,xs,fixed,last)
  +k = Bytes.count(s,0)
  Equal.trans(Bytes.Bytes,D.packet.buffer(id,xs,n,fixed,last),Bytes.Bytes{n,Bytes.from.go(s,Bytes.alloc(n),0,0)},Bytes.from_string(s),
    Pack.buffer(id,xs,n,fixed,last),
    Equal.cong(U32,Bytes.Bytes,i => Bytes.Bytes{i,Bytes.from.go(s,Bytes.alloc(i),0,0)},n,k,Equal.sym(U32,k,n,h)))

def capped(+n: Nat, cap: N.le(n, 254n), +size: Nat, bound: N.lt(Nat.add(size, 254n), 300n)) -> N.lt(Nat.add(size, n), 300n):
  N.lt_of_le_of_lt(Nat.add(size,n), Nat.add(size,254n), 300n, N.add_le_add_left(n, 254n, size, cap), bound)

def cap300() -> N.le(300n, L.pow2(32n)):
  N.le_of_lt(300n, L.pow2(32n), L.u32_to_nat_lt(300))

def bounded(+id: U32, +xs: List<&2, String>, +fixed: String, +last: String, +size: Nat,
  exact: {fixed.length(fixed,last) == size : Nat}, +cap: N.le(D.labels.len(xs), 254n),
  fit: N.lt(Nat.add(size, 254n), 300n)) -> N.lt(String.length(Pack.wire(id,xs,fixed,last)), 300n):
  %Equal.sym(Nat, String.length(Pack.wire(id,xs,fixed,last)), Nat.add(fixed.length(fixed,last), D.labels.len(xs)), wire.length(id,xs,fixed,last)) : N.lt(_, 300n)
  %Equal.sym(Nat, fixed.length(fixed,last), size, exact) : N.lt(Nat.add(_, D.labels.len(xs)), 300n)
  capped(D.labels.len(xs), cap, size, fit)

def text.bridge(+s: String) -> {Bytes.to_string(Bytes.from_string(s)) == Local.to_string(Local.from_string(s)) : String}:
  +n = Local.count(s,0)
  +t = P.from_string(s)
  %Equal.sym(Bytes.Bytes,Bytes.from_string(s),Bytes.Bytes{n,Tree.reify(U32,t)},Hub.from_string.tree(s)) :
    {Bytes.to_string(_) == Local.to_string(Local.from_string(s)) : String}
  %Equal.sym(Local.Bytes,Local.from_string(s),Local.Bytes{n,Tree.reify(U32,t)},P.from_bridge(s)) :
    {Bytes.to_string(Bytes.Bytes{n,Tree.reify(U32,t)}) == Local.to_string(_) : String}
  Hub.to_string.same(n,t)

def read.text(+s: String, +limit: Nat, h: N.lt(Nat.add(String.length(s),3n),limit), fit: N.le(limit,L.pow2(32n))) ->
  {Bytes.to_string(Bytes.from_string(s)) == P.mask(s) : String}:
  Equal.trans(String,Bytes.to_string(Bytes.from_string(s)),Local.to_string(Local.from_string(s)),P.mask(s),
    text.bridge(s),P.canonical_roundtrip(s,limit,h,fit))
