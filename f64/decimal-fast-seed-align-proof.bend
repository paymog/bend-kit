import Base
import ./f64.bend as F
import ./decimal-fast-grid-ratio-proof.bend as Grid
import ./decimal-fast-midpoint-operands-proof.bend as Operands
import ./decimal-fast-rational-proof.bend as Rational
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-printer-shifts-proof.bend as Shift
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-limb-proof.bend as Big
import ./decimal-estimate-room-proof.bend as Pow
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def extra(near: Bool) -> Nat: Bool.pick(Nat,near,0n,1n)

def exponent(+p: Nat,+near: Bool) -> Nat: Nat.add(Nat.add(p,U32.to_nat(F.u01(near))),1n)

def high_exp(near: Bool,+p: Nat) -> {Nat.add(Nat.add(p,U32.to_nat(F.u01(near))),extra(near)) == Nat.add(p,1n) : Nat}:
  match near:
    case True{}: N.add_zero(Nat.add(p,1n))
    case False{}: Equal.cong(Nat,Nat,j => Nat.add(j,1n),Nat.add(p,0n),p,N.add_zero(p))

def full_exp(near: Bool,+p: Nat) -> {Nat.add(exponent(p,near),extra(near)) == Nat.add(p,2n) : Nat}:
  match near:
    case True{}: Equal.trans(Nat,Nat.add(Nat.add(Nat.add(p,1n),1n),0n),Nat.add(Nat.add(p,1n),1n),Nat.add(p,2n),
      N.add_zero(Nat.add(Nat.add(p,1n),1n)),N.add_assoc(p,1n,1n))
    case False{}: Equal.trans(Nat,Nat.add(Nat.add(Nat.add(p,0n),1n),1n),Nat.add(Nat.add(p,1n),1n),Nat.add(p,2n),
      Equal.cong(Nat,Nat,j => Nat.add(Nat.add(j,1n),1n),Nat.add(p,0n),p,N.add_zero(p)),N.add_assoc(p,1n,1n))

def low_pow(near: Bool,+p: Nat) -> {Nat.mul(L.pow2(p),L.pow2(extra(near))) == Nat.mul(Operands.delta(near),L.pow2(p)) : Nat}:
  match near:
    case True{}: N.mul_comm(L.pow2(p),1n)
    case False{}: N.mul_comm(L.pow2(p),2n)

def extend(+a: Nat,+b: Nat,+extra: Nat,+out: Nat,e: {a == b : Nat},sum: {Nat.add(b,extra) == out : Nat}) ->
    {Nat.mul(L.pow2(a),L.pow2(extra)) == L.pow2(out) : Nat}:
  %Equal.sym(Nat,a,b,e) : {Nat.mul(L.pow2(_),L.pow2(extra)) == L.pow2(out) : Nat}
  Pow.split_power(b,extra,out,sum)

def mul_shift(+p: Nat,+a: Nat,+z: Nat,q: {Nat.add(z,p) == a : Nat}) -> {L.pow2(a) == Nat.mul(L.pow2(z),L.pow2(p)) : Nat}:
  Equal.sym(Nat,Nat.mul(L.pow2(z),L.pow2(p)),L.pow2(a),Pow.split_power(z,p,a,q))

def scaled(v: Sc.Ratio,+k: Nat) -> Sc.Ratio:
  match v:
    case Sc.Ratio{r,s,mp,mm}: Sc.Ratio{Nat.mul(r,k),Nat.mul(s,k),Nat.mul(mp,k),Nat.mul(mm,k)}

def seed_at(+m: Nat,+x: Nat,+p: Nat,+q: Nat,+r: Nat,+s: Nat,+u: Nat,+near: Bool,
    scale: {m == Nat.mul(x,4n) : Nat},er: {r == exponent(p,near) : Nat},es: {s == exponent(q,near) : Nat},eu: {u == Nat.add(p,U32.to_nat(F.u01(near))) : Nat}) ->
    {scaled(Sc.Ratio{Nat.mul(x,L.pow2(r)),L.pow2(s),L.pow2(u),L.pow2(p)},L.pow2(extra(near))) == Grid.model(m,Operands.delta(near),p,Nat.add(q,2n)) : Sc.Ratio}:
  +k = L.pow2(extra(near))
  +a = L.pow2(p)
  +rs = Nat.mul(Nat.mul(x,L.pow2(r)),k)
  +ss = Nat.mul(L.pow2(s),k)
  +us = Nat.mul(L.pow2(u),k)
  +ls = Nat.mul(a,k)
  +r0 = Nat.mul(m,a)
  +s0 = L.pow2(Nat.add(q,2n))
  +u0 = Nat.mul(2n,a)
  +l0 = Nat.mul(Operands.delta(near),a)
  +rpow = Equal.trans(Nat,Nat.mul(L.pow2(r),k),L.pow2(Nat.add(p,2n)),Nat.mul(4n,a),
    extend(r,exponent(p,near),extra(near),Nat.add(p,2n),er,full_exp(near,p)),mul_shift(p,Nat.add(p,2n),2n,N.add_comm(2n,p)))
  +upow = Equal.trans(Nat,us,L.pow2(Nat.add(p,1n)),u0,extend(u,Nat.add(p,U32.to_nat(F.u01(near))),extra(near),Nat.add(p,1n),eu,high_exp(near,p)),
    mul_shift(p,Nat.add(p,1n),1n,N.add_comm(1n,p)))
  +r_eq = Equal.trans(Nat,rs,Nat.mul(x,Nat.mul(L.pow2(r),k)),r0,N.mul_assoc(x,L.pow2(r),k),
    Equal.trans(Nat,Nat.mul(x,Nat.mul(L.pow2(r),k)),Nat.mul(x,Nat.mul(4n,a)),r0,
      Equal.cong(Nat,Nat,j => Nat.mul(x,j),Nat.mul(L.pow2(r),k),Nat.mul(4n,a),rpow),
      Equal.trans(Nat,Nat.mul(x,Nat.mul(4n,a)),Nat.mul(Nat.mul(x,4n),a),r0,Equal.sym(Nat,Nat.mul(Nat.mul(x,4n),a),Nat.mul(x,Nat.mul(4n,a)),N.mul_assoc(x,4n,a)),
        Equal.cong(Nat,Nat,j => Nat.mul(j,a),Nat.mul(x,4n),m,Equal.sym(Nat,m,Nat.mul(x,4n),scale)))))
  %Equal.sym(Nat,rs,r0,r_eq) : {Sc.Ratio{_,ss,us,ls} == Sc.Ratio{r0,s0,u0,l0} : Sc.Ratio}
  %Equal.sym(Nat,ss,s0,extend(s,exponent(q,near),extra(near),Nat.add(q,2n),es,full_exp(near,q))) : {Sc.Ratio{r0,_,us,ls} == Sc.Ratio{r0,s0,u0,l0} : Sc.Ratio}
  %Equal.sym(Nat,us,u0,upow) : {Sc.Ratio{r0,s0,_,ls} == Sc.Ratio{r0,s0,u0,l0} : Sc.Ratio}
  %Equal.sym(Nat,ls,l0,low_pow(near,p)) : {Sc.Ratio{r0,s0,u0,_} == Sc.Ratio{r0,s0,u0,l0} : Sc.Ratio}
  {==}

def align(+base: Nat,+m: Nat,+f: List<&2,U32>,+be: U32,+near: Bool,scale: {m == Nat.mul(Big.value(base,f),4n) : Nat},proof: Shift.Shifts<be,F.u01(near)>) ->
    {scaled(Print.seed(base,f,be,F.u01(near)),L.pow2(extra(near))) == Grid.model(m,Operands.delta(near),Offset.plus(be,1075),Nat.add(Offset.minus(be,1075),2n)) : Sc.Ratio}:
  Shift.Shifts{er,es,eu} = proof
  +t = F.u01(near)
  seed_at(m,Big.value(base,f),Offset.plus(be,1075),Offset.minus(be,1075),U32.to_nat(Shift.r(be,t)),U32.to_nat(Shift.s(be,t)),U32.to_nat(Shift.mp(be,t)),near,scale,er,es,eu)

def ratio_at(+from: Sc.Ratio,+to: Sc.Ratio,+even: Bool,+src: Nat,+dst: Nat,e: {from == to : Sc.Ratio},
    proof: Mid.rational_at(even,to,src,dst)) -> Mid.rational_at(even,from,src,dst):
  %Equal.sym(Sc.Ratio,from,to,e) : Mid.rational_at(even,_,src,dst)
  proof

def retarget(v: Sc.Ratio,+even: Bool,+f: Nat,+out: Sc.Ratio,+src: Nat,+dst: Nat,pos: N.lt(0n,f),e: {scaled(v,f) == out : Sc.Ratio},
    proof: Mid.rational_at(even,out,src,dst)) -> Mid.rational_at(even,v,src,dst):
  match v:
    case Sc.Ratio{+r,+s,+mp,+mm}:
      Rational.unscale(even,r,s,mp,mm,src,dst,f,pos,ratio_at(scaled(Sc.Ratio{r,s,mp,mm},f),out,even,src,dst,e,proof))
