import Base
import ./f64.bend as F
import ./decimal-carry-chain-proof.bend as Carry
import ./decimal-fast-div10-proof.bend as D
import ./decimal-large-shift-proof.bend as Large
import ./decimal-mul-columns-proof.bend as Col
import ./decimal-quotient-word-proof.bend as W
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-midpoint-transfer-proof.bend as Eq
import ./round-wide-add-proof.bend as Limb
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def regroup(+base: Nat,+place: Nat,+carry: Nat,+digit: Nat,+lo: Nat) ->
    {Nat.add(D.push(place,digit,lo),Nat.mul(carry,Nat.mul(base,place))) == D.push(place,D.push(base,carry,digit),lo) : Nat}:
  +a = Nat.mul(digit,place)
  +b = Nat.mul(carry,Nat.mul(base,place))
  +c = Nat.mul(carry,base)
  +u = Nat.mul(c,place)
  +out = D.push(place,D.push(base,carry,digit),lo)
  Equal.trans(Nat,Nat.add(Nat.add(a,lo),b),Nat.add(b,Nat.add(a,lo)),out,N.add_comm(Nat.add(a,lo),b),
    Equal.trans(Nat,Nat.add(b,Nat.add(a,lo)),Nat.add(u,Nat.add(a,lo)),out,
      Equal.cong(Nat,Nat,j => Nat.add(j,Nat.add(a,lo)),b,u,Equal.sym(Nat,u,b,N.mul_assoc(carry,base,place))),Col.prepend(place,c,digit,lo)))

def extend(+base: Nat,+place: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+m: Nat,+cin: Nat,+s: Nat,+cout: Nat,
    old: {Nat.add(m,Nat.mul(cin,place)) == Nat.add(x,y) : Nat},
    next: {D.push(base,cout,s) == Nat.add(Nat.add(a,b),cin) : Nat}) ->
    {Nat.add(D.push(place,s,m),Nat.mul(cout,Nat.mul(base,place))) == Nat.add(D.push(place,a,x),D.push(place,b,y)) : Nat}:
  +h = Nat.add(a,b)
  +l = Nat.add(x,y)
  +in0 = Nat.add(h,cin)
  +r = Nat.add(Nat.mul(h,place),Nat.add(Nat.mul(cin,place),m))
  +out = Nat.add(D.push(place,a,x),D.push(place,b,y))
  +t = D.push(place,in0,m)
  +u = Nat.add(Nat.mul(h,place),l)
  +k = Nat.add(Nat.mul(cin,place),m)
  +eq = Equal.trans(Nat,t,r,u,Equal.sym(Nat,r,t,Col.prepend(place,h,cin,m)),
    Equal.cong(Nat,Nat,j => Nat.add(Nat.mul(h,place),j),k,l,Equal.trans(Nat,k,Nat.add(m,Nat.mul(cin,place)),l,N.add_comm(Nat.mul(cin,place),m),old)))
  +v = D.push(place,D.push(base,cout,s),m)
  Equal.trans(Nat,Nat.add(D.push(place,s,m),Nat.mul(cout,Nat.mul(base,place))),v,out,regroup(base,place,cout,s,m),
    Equal.trans(Nat,v,t,out,Equal.cong(Nat,Nat,j => D.push(place,j,m),D.push(base,cout,s),in0,next),
      Equal.trans(Nat,t,u,out,eq,Col.sum_push(place,a,x,b,y))))

def word_step(+base: Nat,+place: Nat,+a: U32,+b: U32,+x: Nat,+y: Nat,+m: Nat,+cin: U32,+word: {L.pow2(32n) == base : Nat},
    carry: N.le(U32.to_nat(cin),1n),old: {Nat.add(m,Nat.mul(U32.to_nat(cin),place)) == Nat.add(x,y) : Nat}) ->
    {Nat.add(D.push(place,U32.to_nat(Carry.digit(F.Limb.add(a,b,cin))),m),
       Nat.mul(U32.to_nat(Carry.carry(F.Limb.add(a,b,cin))),Nat.mul(base,place))) == Nat.add(D.push(place,U32.to_nat(a),x),D.push(place,U32.to_nat(b),y)) : Nat}:
  +next = F.Limb.add(a,b,cin)
  extend(base,place,U32.to_nat(a),U32.to_nat(b),x,y,m,U32.to_nat(cin),U32.to_nat(Carry.digit(next)),U32.to_nat(Carry.carry(next)),old,
    Carry.with_input(base,a,b,cin,word,carry))

def no_wrap(c: Nat,+cap: Nat,+rank: Nat,+sum: Nat,e: {Nat.add(rank,Nat.mul(c,cap)) == sum : Nat},fit: N.lt(sum,cap)) -> {rank == sum : Nat}:
  match c:
    case 0n: Equal.trans(Nat,rank,Nat.add(rank,0n),sum,N.add_zero_sym(rank),e)
    case 1n+ +p:
      +u = Nat.mul(1n+p,cap)
      +v = Nat.add(rank,u)
      +h = N.le_trans(cap,u,v,N.le_add_right(cap,Nat.mul(p,cap)),N.le_add_left(u,rank))
      +le : N.le(cap,sum) = (%e : N.le(cap,_); h)
      Empty.absurd({rank == sum : Nat},N.lt_irrefl(cap)(N.lt_of_le_of_lt(cap,sum,cap,le,fit)))

def rebalance(+cap: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
    {D.push(cap,D.push(cap,D.push(cap,a,b),c),d) == D.push(Nat.mul(Nat.mul(cap,cap),cap),a,D.push(Nat.mul(cap,cap),b,D.push(cap,c,d))) : Nat}:
  +top = Nat.mul(Nat.mul(cap,cap),cap)
  +x = D.push(cap,D.push(cap,b,c),d)
  +y = D.push(Nat.mul(cap,cap),b,D.push(cap,c,d))
  Equal.trans(Nat,D.push(cap,D.push(cap,D.push(cap,a,b),c),d),D.push(top,a,x),D.push(top,a,y),
    Large.group_three(cap,a,b,c,d),Equal.cong(Nat,Nat,j => D.push(top,a,j),x,y,Whole.group_two(cap,b,c,d)))

def finish(+cap: Nat,+top: Nat,+c: Nat,+rank: Nat,+x: Nat,+y: Nat,+r0: Nat,+x0: Nat,+y0: Nat,
    er: {rank == r0 : Nat},ex: {x == x0 : Nat},ey: {y == y0 : Nat},
    step: {Nat.add(r0,Nat.mul(c,Nat.mul(cap,top))) == Nat.add(x0,y0) : Nat},
    fit: N.lt(Nat.add(x,y),Nat.mul(cap,top))) -> {rank == Nat.add(x,y) : Nat}:
  +tail = Nat.mul(c,Nat.mul(cap,top))
  +a = Nat.add(rank,tail)
  +b = Nat.add(r0,tail)
  +z = Nat.add(x,y)
  +rank_eq = Equal.trans(Nat,a,b,z,Equal.cong(Nat,Nat,j => Nat.add(j,tail),rank,r0,er),
    Equal.trans(Nat,b,Nat.add(x0,y0),z,step,Equal.sym(Nat,z,Nat.add(x0,y0),Eq.sum_cong(x,y,x0,y0,ex,ey))))
  no_wrap(c,Nat.mul(cap,top),rank,z,rank_eq,fit)


def add_rank(+cap: Nat,+x: F.W4,+y: F.W4) -> Nat: Nat.add(W.rank(x,cap),W.rank(y,cap))

def exact_at(+cap: Nat,+a: U32,+b: U32,+c: U32,+d: U32,+j: U32,+k: U32,+l: U32,+m: U32,+word: {L.pow2(32n) == cap : Nat},
    fit: N.lt(add_rank(cap,F.W4{a,b,c,d},F.W4{j,k,l,m}),Nat.mul(cap,Nat.mul(Nat.mul(cap,cap),cap)))) ->
    {W.rank(F.W4.add(F.W4{a,b,c,d},F.W4{j,k,l,m}),cap) == add_rank(cap,F.W4{a,b,c,d},F.W4{j,k,l,m}) : Nat}:
  +eo = F.Limb.add(d,m,0)
  +u = Carry.carry(eo)
  +od = Carry.digit(eo)
  +ep = F.Limb.add(c,l,u)
  +v = Carry.carry(ep)
  +oc = Carry.digit(ep)
  +eq = F.Limb.add(b,k,v)
  +w = Carry.carry(eq)
  +ob = Carry.digit(eq)
  +er = F.Limb.add(a,j,w)
  +z = Carry.carry(er)
  +oa = Carry.digit(er)
  +cap2 = Nat.mul(cap,cap)
  +top = Nat.mul(cap2,cap)
  +x2 = D.push(cap,U32.to_nat(c),U32.to_nat(d))
  +y2 = D.push(cap,U32.to_nat(l),U32.to_nat(m))
  +o2 = D.push(cap,U32.to_nat(oc),U32.to_nat(od))
  +x3 = D.push(cap2,U32.to_nat(b),x2)
  +y3 = D.push(cap2,U32.to_nat(k),y2)
  +o3 = D.push(cap2,U32.to_nat(ob),o2)
  +in1 = Nat.add(U32.to_nat(d),U32.to_nat(m))
  +s0 = Equal.trans(Nat,Nat.add(U32.to_nat(od),Nat.mul(U32.to_nat(u),cap)),Carry.rank(cap,u,od),in1,
    N.add_comm(U32.to_nat(od),Nat.mul(U32.to_nat(u),cap)),Carry.root(cap,d,m,word))
  +s1 = word_step(cap,cap,c,l,U32.to_nat(d),U32.to_nat(m),U32.to_nat(od),u,word,Limb.carry_bound(d,m,0),s0)
  +s2 = word_step(cap,cap2,b,k,x2,y2,o2,v,word,Limb.carry_bound(c,l,u),s1)
  +s2b : {Nat.add(o3,Nat.mul(U32.to_nat(w),top)) == Nat.add(x3,y3) : Nat} =
    (%N.mul_comm(cap,cap2) : {Nat.add(o3,Nat.mul(U32.to_nat(w),_)) == Nat.add(x3,y3) : Nat}; s2)
  +s3 = word_step(cap,top,a,j,x3,y3,o3,w,word,Limb.carry_bound(b,k,v),s2b)
  +xr = W.rank(F.W4{a,b,c,d},cap)
  +yr = W.rank(F.W4{j,k,l,m},cap)
  +ro = W.rank(F.W4{oa,ob,oc,od},cap)
  +x_ledger = rebalance(cap,U32.to_nat(a),U32.to_nat(b),U32.to_nat(c),U32.to_nat(d))
  +y_ledger = rebalance(cap,U32.to_nat(j),U32.to_nat(k),U32.to_nat(l),U32.to_nat(m))
  +o_ledger = rebalance(cap,U32.to_nat(oa),U32.to_nat(ob),U32.to_nat(oc),U32.to_nat(od))
  finish(cap,top,U32.to_nat(z),ro,xr,yr,D.push(top,U32.to_nat(oa),o3),D.push(top,U32.to_nat(a),x3),D.push(top,U32.to_nat(j),y3),o_ledger,x_ledger,y_ledger,s3,fit)

def capacity(+cap: Nat) -> Nat: Nat.mul(cap,Nat.mul(Nat.mul(cap,cap),cap))

def exact(+cap: Nat,x: F.W4,y: F.W4,word: {L.pow2(32n) == cap : Nat},fit: N.lt(add_rank(cap,x,y),capacity(cap))) ->
    {W.rank(F.W4.add(x,y),cap) == add_rank(cap,x,y) : Nat}:
  match x y:
    case F.W4{a,b,c,d} F.W4{j,k,l,m}: exact_at(cap,a,b,c,d,j,k,l,m,word,fit)
