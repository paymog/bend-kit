import Base
import ./decimal-estimate-balance-proof.bend as Balance
import ./decimal-estimate-envelope-proof.bend as Envelope
import bend-mathlib@0.8.0.0/nat.bend as N

type Between<-k: Nat,-x: Nat,-a: Nat,-c: Nat,-lo: Nat,-hi: Nat> is Data:
  Between{lower: N.le(Nat.add(Nat.mul(x,c),lo),Nat.mul(k,a)),upper: N.le(Nat.mul(k,a),Nat.add(Nat.mul(x,c),hi))}

def offset(+x: Nat,+step: Nat,+c: Nat,+n: Nat,+v: Nat,eq: {Nat.add(Nat.mul(step,c),n) == v : Nat}) ->
    {Nat.add(Nat.mul(Nat.add(x,step),c),n) == Nat.add(Nat.mul(x,c),v) : Nat}:
  +p = Nat.mul(x,c)
  +q = Nat.mul(step,c)
  %eq : {Nat.add(Nat.mul(Nat.add(x,step),c),n) == Nat.add(p,_) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(x,step),c),Nat.add(p,q),N.add_mul(x,step,c)) : {Nat.add(_,n) == Nat.add(p,Nat.add(q,n)) : Nat}
  N.add_assoc(p,q,n)

def lifted(+k: Nat,+x: Nat,+step: Nat,+a: Nat,+c: Nat,+lo: Nat,+hi: Nat,+l: Nat,+h: Nat,
    le: {Nat.add(Nat.mul(step,c),lo) == l : Nat},he: {Nat.add(Nat.mul(step,c),hi) == h : Nat},proof: Between<k,Nat.add(x,step),a,c,lo,hi>) -> Between<k,x,a,c,l,h>:
  Between{lower,upper} = proof
  +v = Nat.mul(k,a)
  Between{(%offset(x,step,c,lo,l,le) : N.le(_,v); lower),(%offset(x,step,c,hi,h,he) : N.le(v,_); upper)}

def scaled(+q: Nat,+r: Nat,+u: Nat,+z: Nat,+m: Nat,+k: Nat,+a: Nat,+bias: Nat,
    rank: {Nat.add(Nat.mul(q,u),r) == Nat.mul(z,m) : Nat},idx: {k == Nat.add(q,bias) : Nat}) ->
    {Nat.add(Nat.mul(Nat.mul(k,a),u),Nat.mul(r,a)) == Nat.add(Nat.mul(z,Nat.mul(m,a)),Nat.mul(Nat.mul(bias,a),u)) : Nat}:
  +l = Nat.add(Nat.mul(Nat.mul(k,a),u),Nat.mul(r,a))
  +rhs = Nat.add(Nat.mul(z,Nat.mul(m,a)),Nat.mul(Nat.mul(bias,a),u))
  +at = Nat.mul(Nat.add(z,0n),m)
  +e : {Nat.add(Nat.mul(q,u),r) == at : Nat} = (%Equal.sym(Nat,Nat.add(z,0n),z,N.add_zero(z)) : {Nat.add(Nat.mul(q,u),r) == Nat.mul(_,m) : Nat}; rank)
  +pad = Nat.mul(0n,Nat.mul(m,a))
  %Equal.sym(Nat,pad,0n,N.zero_mul(Nat.mul(m,a))) : {l == Nat.add(Nat.mul(z,Nat.mul(m,a)),Nat.add(_,Nat.mul(Nat.mul(bias,a),u))) : Nat}
  Balance.affine(q,r,u,z,m,a,0n,k,bias,e,idx)

def below(+q: Nat,+r: Nat,+u: Nat,+z: Nat,+m: Nat,+k: Nat,+a: Nat,+c: Nat,+bias: Nat,+delta: Nat,+lo: Nat,+hi: Nat,+fall: Nat,+margin: Nat,
    rank: {Nat.add(Nat.mul(q,u),r) == Nat.mul(z,m) : Nat},idx: {k == Nat.add(q,bias) : Nat},
    slope: {Nat.add(Nat.mul(m,a),delta) == Nat.mul(c,u) : Nat},+pos: N.lt(0n,u),rfit: N.le(r,u),dfit: N.le(Nat.mul(z,delta),Nat.mul(fall,u)),
    sum: {Nat.add(lo,Nat.add(a,fall)) == margin : Nat},lo_room: N.le(margin,Nat.mul(bias,a)),hi_room: N.le(Nat.mul(bias,a),hi)) -> Between<k,z,a,c,lo,hi>:
  +s = Nat.mul(k,a)
  +x = Nat.mul(z,c)
  +rr = Nat.mul(r,a)
  +e = Nat.mul(z,delta)
  +b = Nat.mul(Nat.mul(bias,a),u)
  +left = Nat.add(Nat.mul(s,u),rr)
  +proof = Balance.minus(left,z,m,a,c,u,delta,b,scaled(q,r,u,z,m,k,a,bias,rank,idx),slope)
  +rr_order = N.le_trans(rr,Nat.mul(u,a),Nat.mul(a,u),N.mul_le_mul_right(r,u,a,rfit),(%N.mul_comm(u,a) : N.le(Nat.mul(u,a),_); N.le_refl(Nat.mul(u,a))))
  +rmax = Nat.mul(a,u)
  +emax = Nat.mul(fall,u)
  +remain = Nat.add(rmax,emax)
  +base = Nat.mul(lo,u)
  +tight = Nat.add(base,remain)
  +prefix = Nat.add(lo,Nat.add(a,fall))
  +rew = Equal.trans(Nat,Nat.mul(margin,u),Nat.mul(prefix,u),tight,
    Equal.cong(Nat,Nat,y => Nat.mul(y,u),margin,prefix,Equal.sym(Nat,prefix,margin,sum)),
    Equal.trans(Nat,Nat.mul(prefix,u),Nat.add(base,Nat.mul(Nat.add(a,fall),u)),tight,N.add_mul(lo,Nat.add(a,fall),u),
      Equal.cong(Nat,Nat,y => Nat.add(base,y),Nat.mul(Nat.add(a,fall),u),remain,N.add_mul(a,fall,u))))
  +within = N.le_trans(Nat.add(base,Nat.add(rr,e)),tight,b,
    N.add_le_add_left(Nat.add(rr,e),remain,base,N.add_le_add(rr,e,rmax,emax,rr_order,dfit)),
    (%rew : N.le(_,b); N.mul_le_mul_right(margin,Nat.mul(bias,a),u,lo_room)))
  Between{Envelope.lower(s,x,u,rr,e,lo,b,pos,proof,within),
    Envelope.upper(s,x,u,rr,e,hi,b,pos,proof,N.le_trans(b,Nat.mul(hi,u),Nat.add(Nat.mul(hi,u),e),
      N.mul_le_mul_right(Nat.mul(bias,a),hi,u,hi_room),N.le_add_right(Nat.mul(hi,u),e)))}

def above(+q: Nat,+r: Nat,+u: Nat,+z: Nat,+m: Nat,+k: Nat,+a: Nat,+c: Nat,+bias: Nat,+delta: Nat,+lo: Nat,+hi: Nat,+rise: Nat,+limit: Nat,
    rank: {Nat.add(Nat.mul(q,u),r) == Nat.mul(z,m) : Nat},idx: {k == Nat.add(q,bias) : Nat},
    slope: {Nat.mul(m,a) == Nat.add(Nat.mul(c,u),delta) : Nat},+pos: N.lt(0n,u),rfit: N.le(r,u),dfit: N.le(Nat.mul(z,delta),Nat.mul(rise,u)),
    lo_room: N.le(Nat.add(lo,a),Nat.mul(bias,a)),sum: {Nat.add(rise,Nat.mul(bias,a)) == limit : Nat},hi_room: N.le(limit,hi)) -> Between<k,z,a,c,lo,hi>:
  +s = Nat.mul(k,a)
  +x = Nat.mul(z,c)
  +rr = Nat.mul(r,a)
  +e = Nat.mul(z,delta)
  +b = Nat.mul(Nat.mul(bias,a),u)
  +extra = Nat.add(e,b)
  +left = Nat.add(Nat.mul(s,u),rr)
  +proof = Balance.plus(left,z,m,a,c,u,delta,b,scaled(q,r,u,z,m,k,a,bias,rank,idx),slope)
  +rr_order = N.le_trans(rr,Nat.mul(u,a),Nat.mul(a,u),N.mul_le_mul_right(r,u,a,rfit),(%N.mul_comm(u,a) : N.le(Nat.mul(u,a),_); N.le_refl(Nat.mul(u,a))))
  +rmax = Nat.mul(a,u)
  +base = Nat.mul(lo,u)
  +tight = Nat.add(base,rmax)
  +lfit = N.le_trans(Nat.add(base,rr),tight,extra,N.add_le_add_left(rr,rmax,base,rr_order),
    N.le_trans(tight,b,extra,(%N.add_mul(lo,a,u) : N.le(_,b); N.mul_le_mul_right(Nat.add(lo,a),Nat.mul(bias,a),u,lo_room)),N.le_add_left(b,e)))
  +emax = Nat.mul(rise,u)
  +top = Nat.mul(hi,u)
  +scaled_sum = Equal.trans(Nat,Nat.mul(limit,u),Nat.mul(Nat.add(rise,Nat.mul(bias,a)),u),Nat.add(emax,b),
    Equal.cong(Nat,Nat,j => Nat.mul(j,u),limit,Nat.add(rise,Nat.mul(bias,a)),Equal.sym(Nat,Nat.add(rise,Nat.mul(bias,a)),limit,sum)),N.add_mul(rise,Nat.mul(bias,a),u))
  +hfit = N.le_trans(extra,Nat.add(emax,b),top,N.add_le_add_right(e,emax,b,dfit),
    (%scaled_sum : N.le(_,top); N.mul_le_mul_right(limit,hi,u,hi_room)))
  +padded = Equal.trans(Nat,Nat.add(left,0n),left,Nat.add(Nat.mul(x,u),extra),N.add_zero(left),proof)
  Between{Envelope.lower(s,x,u,rr,0n,lo,extra,pos,padded,(%Equal.sym(Nat,Nat.add(rr,0n),rr,N.add_zero(rr)) : N.le(Nat.add(base,_),extra); lfit)),
    Envelope.upper(s,x,u,rr,0n,hi,extra,pos,padded,(%Equal.sym(Nat,Nat.add(top,0n),top,N.add_zero(top)) : N.le(extra,_); hfit))}
