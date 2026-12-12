import Base
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-limb-proof.bend as Limb
import ./decimal-fast-floor-proof.bend as Strict
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exponent(+ea: U32,+eb: U32,+k: U32) -> U32:
  U32.sub(U32.add(U32.add(ea,5119),k),eb)

def lt(+a: U32,+b: U32,proof: {U32.is_lt(a,b) == True{} : Bool}) -> N.lt(U32.to_nat(a),U32.to_nat(b)):
  %L.u32_is_lt_nat(a,b) : {_ == True{} : Bool}
  proof

def doubling(+p: Nat) -> {Nat.add(L.pow2(p),L.pow2(p)) == L.pow2(1n+p) : Nat}:
  Equal.sym(Nat,L.pow2(1n+p),Nat.add(L.pow2(p),L.pow2(p)),N.double_eq_add(L.pow2(p)))

def lo_power(+v: U32,+c: U32,+i: Nat,+e: {U32.to_nat(c) == L.pow2(i) : Nat},h: {U32.is_lt(v,c) == True{} : Bool}) -> N.lt(U32.to_nat(v),L.pow2(i)):
  Strict.lt_right_at(U32.to_nat(v),U32.to_nat(c),L.pow2(i),e,lt(v,c,h))

def fold13() -> {U32.to_nat(8192) == L.pow2(13n) : Nat}:
  %Equal.sym(U32,8192,U32.shln(1,13n),{==}) : {U32.to_nat(_) == L.pow2(13n) : Nat}
  Field.shln_one_nat(13n,{==})

def bound_sum(+a: Nat,+b: Nat,+c: Nat,+base: Nat,word: {L.pow2(32n) == base : Nat},
    aa: N.lt(a,L.pow2(13n)),bb: N.lt(b,L.pow2(13n)),cc: N.lt(c,L.pow2(13n))) -> N.lt(Nat.add(Nat.add(a,b),c),base):
  +p = L.pow2(13n)
  +q = L.pow2(14n)
  +r = L.pow2(15n)
  +ab = Nat.add(a,b)
  +s = Nat.add(ab,c)
  +one : N.lt(ab,q) = Strict.lt_right_at(ab,Nat.add(p,p),q,doubling(13n),N.add_lt_add(a,b,p,p,aa,bb))
  +two : N.lt(c,q) = N.lt_trans(c,p,q,cc,Field.pow2_lt(13n,14n,{==}))
  +all : N.lt(s,r) = Strict.lt_right_at(s,Nat.add(q,q),r,doubling(14n),N.add_lt_add(ab,c,q,q,one,two))
  N.lt_trans(s,r,base,all,Strict.lt_right_at(r,L.pow2(32n),base,word,Field.pow2_lt(15n,32n,{==})))

def upper_a(+a: Nat,k: N.le(a,U32.to_nat(6142))) -> N.lt(a,L.pow2(13n)):
  N.lt_of_le_of_lt(a,U32.to_nat(6142),L.pow2(13n),k,lo_power(6142,8192,13n,fold13(),{==}))

def lower_sum(+a: Nat,+b: Nat,+c: Nat,a_low: N.le(U32.to_nat(4097),a),b_high: N.le(b,U32.to_nat(6142))) ->
    N.le(b,Nat.add(Nat.add(a,U32.to_nat(5119)),c)):
  +q = Nat.add(a,U32.to_nat(5119))
  +m = Nat.add(U32.to_nat(4097),U32.to_nat(5119))
  +bound : N.le(U32.to_nat(6142),m) = {==}
  N.le_trans(b,U32.to_nat(6142),Nat.add(q,c),b_high,
    N.le_trans(U32.to_nat(6142),m,Nat.add(q,c),bound,N.le_trans(m,q,Nat.add(q,c),
      N.add_le_add_right(U32.to_nat(4097),a,U32.to_nat(5119),a_low),N.le_add_right(q,c))))

type Exponent<-ea: U32,-eb: U32,-k: U32,-base: Nat> is Data:
  Exponent{ledger: {Nat.add(U32.to_nat(exponent(ea,eb,k)),U32.to_nat(eb)) == Nat.add(Nat.add(U32.to_nat(ea),U32.to_nat(5119)),U32.to_nat(k)) : Nat},
    room: N.lt(1n+Nat.add(U32.to_nat(exponent(ea,eb,k)),127n),base)}

def with_sum(+ea: U32,+eb: U32,+k: U32,+base: Nat,+width: {L.pow2(32n) == base : Nat},
    +lower: N.le(U32.to_nat(eb),Nat.add(Nat.add(U32.to_nat(ea),U32.to_nat(5119)),U32.to_nat(k))),
    +total: {U32.to_nat(U32.add(U32.add(ea,5119),k)) == Nat.add(Nat.add(U32.to_nat(ea),U32.to_nat(5119)),U32.to_nat(k)) : Nat},
    room: N.lt(1n+Nat.add(Nat.add(Nat.add(U32.to_nat(ea),U32.to_nat(5119)),U32.to_nat(k)),127n),base)) -> Exponent<ea,eb,k,base>:
  +t = U32.add(U32.add(ea,5119),k)
  +tn = U32.to_nat(t)
  +s = Nat.add(Nat.add(U32.to_nat(ea),U32.to_nat(5119)),U32.to_nat(k))
  +d = U32.to_nat(eb)
  +e = U32.to_nat(exponent(ea,eb,k))
  +eq = Offset.difference(t,eb,(%Equal.sym(Nat,tn,s,total) : N.le(d,_); lower))
  +ledger = Equal.trans(Nat,Nat.add(e,d),tn,s,eq,total)
  +le : N.le(e,s) = (%ledger : N.le(e,_); N.le_add_right(e,d))
  Exponent{ledger,N.lt_of_le_of_lt(1n+Nat.add(e,127n),1n+Nat.add(s,127n),base,N.succ_le_succ(Nat.add(e,127n),Nat.add(s,127n),N.add_le_add_right(e,s,127n,le)),room)}

def shift_room(+c: Nat,cap: N.le(c,52n)) -> N.lt(Nat.add(c,128n),L.pow2(13n)):
  +a = Nat.add(c,128n)
  +b = Nat.add(52n,128n)
  +le = N.add_le_add_right(c,52n,128n,cap)
  N.lt_of_le_of_lt(a,b,L.pow2(13n),le,lo_power(180,8192,13n,fold13(),{==}))

def room_at(+a: Nat,+b: Nat,+c: Nat,+base: Nat,word: {L.pow2(32n) == base : Nat},
    aa: N.lt(a,L.pow2(13n)),bb: N.lt(b,L.pow2(13n)),cc: N.le(c,52n)) -> N.lt(1n+Nat.add(Nat.add(Nat.add(a,b),c),127n),base):
  +s = Nat.add(a,b)
  +x = Nat.add(s,c)
  %N.add_succ(x,127n) : N.lt(_,base)
  %N.add_assoc_sym(s,c,128n) : N.lt(_,base)
  bound_sum(a,b,Nat.add(c,128n),base,word,aa,bb,shift_room(c,cc))

def exact(+ea: U32,+eb: U32,+k: U32,+base: Nat,+g: Nat,+word: {L.pow2(32n) == base : Nat},
    +a_low: N.le(U32.to_nat(4097),U32.to_nat(ea)),+a_high: N.le(U32.to_nat(ea),U32.to_nat(6142)),
    b_high: N.le(U32.to_nat(eb),U32.to_nat(6142)),+shift: {U32.to_nat(k) == g : Nat},gsmall: N.le(g,52n)) -> Exponent<ea,eb,k,base>:
  +x = U32.to_nat(ea)
  +y = U32.to_nat(5119)
  +z = U32.to_nat(k)
  +ab = Nat.add(x,y)
  +raw = U32.add(ea,5119)
  +s = Nat.add(ab,z)
  +z_limit : N.le(z,52n) = (%Equal.sym(Nat,z,g,shift) : N.le(_,52n); gsmall)
  +aa = upper_a(x,a_high)
  +bb = lo_power(5119,8192,13n,fold13(),{==})
  +expanded = room_at(x,y,z,base,word,aa,bb,z_limit)
  +fit : N.lt(s,base) = N.lt_of_le_of_lt(s,1n+Nat.add(s,127n),base,
    N.le_trans(s,Nat.add(s,127n),1n+Nat.add(s,127n),N.le_add_right(s,127n),N.le_of_lt(Nat.add(s,127n),1n+Nat.add(s,127n),N.lt_succ_self(Nat.add(s,127n)))),expanded)
  +ab_fit = N.lt_of_le_of_lt(ab,s,base,N.le_add_right(ab,z),fit)
  +left = L.u32_add_nat(ea,5119,Limb.below_word(ab,base,word,ab_fit))
  +b0 = U32.to_nat(raw)
  +bound : N.lt(Nat.add(b0,z),base) = (%Equal.sym(Nat,b0,ab,left) : N.lt(Nat.add(_,z),base); fit)
  +result = Equal.trans(Nat,U32.to_nat(U32.add(raw,k)),Nat.add(b0,z),s,L.u32_add_nat(raw,k,Limb.below_word(Nat.add(b0,z),base,word,bound)),
    Equal.cong(Nat,Nat,j => Nat.add(j,z),b0,ab,left))
  with_sum(ea,eb,k,base,word,lower_sum(x,U32.to_nat(eb),z,a_low,b_high),result,expanded)
