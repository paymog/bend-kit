import Base
import ./f64.bend as F
import ./limb-add-proof.bend as Limb
import ./round-wide-add-proof.bend as Sum
import ./decimal-printer-band-proof.bend as Index
import ./decimal-fast-div10-proof.bend as D
import ./decimal-mul-columns-proof.bend as Coeff
import ./decimal-mul-word-proof.bend as Word
import ./decimal-retained-proof.bend as Retained
import ../lemmas/lemmas.bend as Local
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def digit(l: F.Limb) -> U32:
  match l:
    case F.Limb{s,_}: s

def carry(l: F.Limb) -> U32:
  match l:
    case F.Limb{_,c}: c

def rank(+cap: Nat,+c: U32,+s: U32) -> Nat: D.push(cap,U32.to_nat(c),U32.to_nat(s))

def preserve(+cap: Nat,l: F.Limb,+v: Nat,eq: {Limb.decoded(cap,l) == v : Nat}) -> {rank(cap,carry(l),digit(l)) == v : Nat}:
  match l:
    case F.Limb{+s,+c}:
      +x = U32.to_nat(s)
      +a = Nat.mul(U32.to_nat(c),cap)
      Equal.trans(Nat,Nat.add(a,x),Nat.add(x,a),v,N.add_comm(a,x),eq)

def root_at(+cap: Nat,+w: Nat,+l: F.Limb,+target: Nat,width: {w == cap : Nat},e: {Limb.decoded(w,l) == target : Nat}) ->
    {rank(cap,carry(l),digit(l)) == target : Nat}:
  preserve(cap,l,target,Equal.trans(Nat,Limb.decoded(cap,l),Limb.decoded(w,l),target,
    Equal.cong(Nat,Nat,j => Limb.decoded(j,l),cap,w,Equal.sym(Nat,w,cap,width)),e))

def root(+cap: Nat,+x: U32,+y: U32,word: {L.pow2(32n) == cap : Nat}) ->
    {rank(cap,carry(F.Limb.add(x,y,0)),digit(F.Limb.add(x,y,0))) == Nat.add(U32.to_nat(x),U32.to_nat(y)) : Nat}:
  root_at(cap,Local.pow2(32n),F.Limb.add(x,y,0),Nat.add(U32.to_nat(x),U32.to_nat(y)),Retained.local_width(32n,cap,word),Sum.low_exact(x,y))

def with_input(+cap: Nat,+a: U32,+b: U32,+c: U32,word: {L.pow2(32n) == cap : Nat},fit: N.le(U32.to_nat(c),1n)) ->
    {rank(cap,carry(F.Limb.add(a,b,c)),digit(F.Limb.add(a,b,c))) == Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)) : Nat}:
  root_at(cap,Local.pow2(32n),F.Limb.add(a,b,c),Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)),
    Retained.local_width(32n,cap,word),Limb.exact(a,b,c,fit))

def carry_fit(+a: U32,+b: U32) -> N.le(U32.to_nat(carry(F.Limb.add(a,b,0))),1n):
  Sum.carry_bound(a,b,0)

def carry_sum(+cap: Nat,+a: U32,+b: U32,+m: Nat,+n: Nat,+word: {L.pow2(32n) == cap : Nat},
    ah: N.le(U32.to_nat(a),m),bh: N.le(U32.to_nat(b),n),limit: N.le(Nat.add(m,n),2099n)) ->
    {U32.to_nat(U32.add(a,b)) == Nat.add(U32.to_nat(a),U32.to_nat(b)) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +v = Nat.add(x,y)
  +fit = N.le_trans(v,Nat.add(m,n),2099n,N.add_le_add(x,y,m,n,ah,bh),limit)
  Word.plus(a,b,x,y,cap,word,{==},{==},Index.word_fit(v,cap,word,fit))

def merge(+cap: Nat,+old: Nat,+new: Nat,+c: Nat,+d: Nat,+carry_total: Nat,+sum: Nat,+x: Nat,
    init: {D.push(cap,c,old) == sum : Nat},next: {D.push(cap,d,new) == Nat.add(old,x) : Nat},
    eq: {carry_total == Nat.add(c,d) : Nat}) -> {D.push(cap,carry_total,new) == Nat.add(sum,x) : Nat}:
  +a = Nat.mul(c,cap)
  +st = D.push(cap,Nat.add(c,d),new)
  +m = Nat.add(a,D.push(cap,d,new))
  +n = Nat.add(a,Nat.add(old,x))
  +r = Nat.add(D.push(cap,c,old),x)
  +out = Nat.add(sum,x)
  Equal.trans(Nat,D.push(cap,carry_total,new),st,out,Equal.cong(Nat,Nat,j => D.push(cap,j,new),carry_total,Nat.add(c,d),eq),
    Equal.trans(Nat,st,m,out,Equal.sym(Nat,m,st,Coeff.prepend(cap,c,d,new)),
      Equal.trans(Nat,m,n,out,Equal.cong(Nat,Nat,j => Nat.add(a,j),D.push(cap,d,new),Nat.add(old,x),next),
        Equal.trans(Nat,n,r,out,Equal.sym(Nat,r,n,N.add_assoc(a,old,x)),Equal.cong(Nat,Nat,j => Nat.add(j,x),D.push(cap,c,old),sum,init)))))

def step(+cap: Nat,+old: U32,+c: U32,+value: Nat,+x: U32,+m: Nat,+word: {L.pow2(32n) == cap : Nat},
    rank0: {rank(cap,c,old) == value : Nat},room: N.le(U32.to_nat(c),m),fit: N.le(Nat.add(m,1n),2099n)) ->
    {rank(cap,U32.add(c,carry(F.Limb.add(old,x,0))),digit(F.Limb.add(old,x,0))) == Nat.add(value,U32.to_nat(x)) : Nat}:
  +l = F.Limb.add(old,x,0)
  +d = carry(l)
  +y = digit(l)
  +c0 = U32.to_nat(c)
  +d0 = U32.to_nat(d)
  merge(cap,U32.to_nat(old),U32.to_nat(y),c0,d0,U32.to_nat(U32.add(c,d)),value,U32.to_nat(x),rank0,root(cap,old,x,word),
    carry_sum(cap,c,d,m,1n,word,room,carry_fit(old,x),fit))

def step_bound(+cap: Nat,+old: U32,+c: U32,+x: U32,+m: Nat,word: {L.pow2(32n) == cap : Nat},
    +room: N.le(U32.to_nat(c),m),fit: N.le(Nat.add(m,1n),2099n)) ->
    N.le(U32.to_nat(U32.add(c,carry(F.Limb.add(old,x,0)))),Nat.add(m,1n)):
  +d = carry(F.Limb.add(old,x,0))
  +a = U32.to_nat(c)
  +b = U32.to_nat(d)
  +out = Nat.add(m,1n)
  +e = carry_sum(cap,c,d,m,1n,word,room,carry_fit(old,x),fit)
  %Equal.sym(Nat,U32.to_nat(U32.add(c,d)),Nat.add(a,b),e) : N.le(_,out)
  N.add_le_add(a,b,m,1n,room,carry_fit(old,x))
