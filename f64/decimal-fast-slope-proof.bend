import Base
import ./decimal-estimate-slope-proof.bend as S
import ./decimal-estimate-balance-proof.bend as B
import ./decimal-midpoint-transfer-proof.bend as Eq
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def linear(+m: Nat,+x: Nat,+y: Nat,+a: Nat,+b: Nat) ->
    {Nat.mul(m,Nat.add(Nat.mul(x,a),Nat.mul(y,b))) == Nat.add(Nat.mul(Nat.mul(m,x),a),Nat.mul(Nat.mul(m,y),b)) : Nat}:
  +p = Nat.mul(m,Nat.mul(x,a))
  +q = Nat.mul(m,Nat.mul(y,b))
  +r = Nat.mul(Nat.mul(m,x),a)
  +s = Nat.mul(Nat.mul(m,y),b)
  Equal.trans(Nat,Nat.mul(m,Nat.add(Nat.mul(x,a),Nat.mul(y,b))),Nat.add(p,q),Nat.add(r,s),N.mul_add(m,Nat.mul(x,a),Nat.mul(y,b)),
    Eq.sum_cong(p,q,r,s,Equal.sym(Nat,r,p,N.mul_assoc(m,x,a)),Equal.sym(Nat,s,q,N.mul_assoc(m,y,b))))

def linear_right(+m: Nat,+x: Nat,+y: Nat,+a: Nat,+b: Nat) ->
    {Nat.mul(Nat.add(Nat.mul(x,a),Nat.mul(y,b)),m) == Nat.add(Nat.mul(Nat.mul(x,m),a),Nat.mul(Nat.mul(y,m),b)) : Nat}:
  +v = Nat.add(Nat.mul(x,a),Nat.mul(y,b))
  +p = Nat.mul(Nat.mul(m,x),a)
  +q = Nat.mul(Nat.mul(m,y),b)
  +r = Nat.mul(Nat.mul(x,m),a)
  +s = Nat.mul(Nat.mul(y,m),b)
  Equal.trans(Nat,Nat.mul(v,m),Nat.mul(m,v),Nat.add(r,s),N.mul_comm(v,m),
    Equal.trans(Nat,Nat.mul(m,v),Nat.add(p,q),Nat.add(r,s),linear(m,x,y,a,b),
      Eq.sum_cong(p,q,r,s,Equal.cong(Nat,Nat,n => Nat.mul(n,a),Nat.mul(m,x),Nat.mul(x,m),N.mul_comm(m,x)),
        Equal.cong(Nat,Nat,n => Nat.mul(n,b),Nat.mul(m,y),Nat.mul(y,m),N.mul_comm(m,y)))))

def mix(+u: Nat,+v: Nat,+p: Nat,+q: Nat,+d: Nat,+e: Nat,+a: Nat,+b: Nat,
    lo: {Nat.add(u,d) == p : Nat},hi: {v == Nat.add(q,e) : Nat}) ->
    {Nat.add(Nat.add(Nat.mul(u,a),Nat.mul(v,b)),Nat.mul(d,a)) == Nat.add(Nat.add(Nat.mul(p,a),Nat.mul(q,b)),Nat.mul(e,b)) : Nat}:
  +ua = Nat.mul(u,a)
  +vb = Nat.mul(v,b)
  +da = Nat.mul(d,a)
  +pa = Nat.mul(p,a)
  +qb = Nat.mul(q,b)
  +eb = Nat.mul(e,b)
  +l = Nat.add(Nat.add(ua,vb),da)
  +r = Nat.add(Nat.add(pa,qb),eb)
  +h = Equal.trans(Nat,Nat.add(ua,da),Nat.mul(Nat.add(u,d),a),pa,
    Equal.sym(Nat,Nat.mul(Nat.add(u,d),a),Nat.add(ua,da),N.add_mul(u,d,a)),
    Equal.cong(Nat,Nat,n => Nat.mul(n,a),Nat.add(u,d),p,lo))
  +k = Equal.trans(Nat,vb,Nat.mul(Nat.add(q,e),b),Nat.add(qb,eb),Equal.cong(Nat,Nat,n => Nat.mul(n,b),v,Nat.add(q,e),hi),N.add_mul(q,e,b))
  Equal.trans(Nat,l,Nat.add(Nat.add(ua,da),vb),r,B.sum_swap(ua,vb,da),
    Equal.trans(Nat,Nat.add(Nat.add(ua,da),vb),Nat.add(pa,Nat.add(qb,eb)),r,
      Eq.sum_cong(Nat.add(ua,da),vb,pa,Nat.add(qb,eb),h,k),Equal.sym(Nat,r,Nat.add(pa,Nat.add(qb,eb)),N.add_assoc(pa,qb,eb))))

def estimate(+m: Nat,+u: Nat,+d: Nat,+e: Nat,+a: Nat,+b: Nat,
    lo: {Nat.add(Nat.mul(m,53n),d) == Nat.mul(16n,u) : Nat},hi: {Nat.mul(m,10n) == Nat.add(Nat.mul(3n,u),e) : Nat}) ->
    {Nat.add(Nat.mul(m,Nat.add(Nat.mul(53n,a),Nat.mul(10n,b))),Nat.mul(d,a)) ==
      Nat.add(Nat.mul(Nat.add(Nat.mul(16n,a),Nat.mul(3n,b)),u),Nat.mul(e,b)) : Nat}:
  +x = Nat.mul(m,Nat.add(Nat.mul(53n,a),Nat.mul(10n,b)))
  +z = Nat.mul(Nat.add(Nat.mul(16n,a),Nat.mul(3n,b)),u)
  +y = Nat.add(Nat.mul(Nat.mul(m,53n),a),Nat.mul(Nat.mul(m,10n),b))
  +w = Nat.add(Nat.mul(Nat.mul(16n,u),a),Nat.mul(Nat.mul(3n,u),b))
  +l = Nat.mul(d,a)
  +r = Nat.mul(e,b)
  Equal.trans(Nat,Nat.add(x,l),Nat.add(y,l),Nat.add(z,r),Equal.cong(Nat,Nat,n => Nat.add(n,l),x,y,linear(m,53n,10n,a,b)),
    Equal.trans(Nat,Nat.add(y,l),Nat.add(w,r),Nat.add(z,r),mix(Nat.mul(m,53n),Nat.mul(m,10n),Nat.mul(16n,u),Nat.mul(3n,u),d,e,a,b,lo,hi),
      Equal.cong(Nat,Nat,n => Nat.add(n,r),w,z,Equal.sym(Nat,z,w,linear_right(u,16n,3n,a,b)))) )

def negative_at(+m: Nat,+p: Nat,+d: Nat,+n: Nat,+r: Nat,
    mix: {Nat.add(m,n) == Nat.add(p,r) : Nat},diff: {Nat.add(r,d) == n : Nat}) -> {Nat.add(m,d) == p : Nat}:
  +a = Nat.add(m,d)
  +b = Nat.add(m,Nat.add(d,r))
  +e = Equal.trans(Nat,Nat.add(a,r),b,Nat.add(p,r),N.add_assoc(m,d,r),
    Equal.trans(Nat,b,Nat.add(m,n),Nat.add(p,r),Equal.cong(Nat,Nat,j => Nat.add(m,j),Nat.add(d,r),n,
      Equal.trans(Nat,Nat.add(d,r),Nat.add(r,d),n,N.add_comm(d,r),diff)),mix))
  N.add_left_cancel(r,a,p,Equal.trans(Nat,Nat.add(r,a),Nat.add(a,r),Nat.add(r,p),N.add_comm(r,a),
    Equal.trans(Nat,Nat.add(a,r),Nat.add(p,r),Nat.add(r,p),e,N.add_comm(p,r))))

def positive_at(+m: Nat,+p: Nat,+d: Nat,+n: Nat,+r: Nat,
    mix: {Nat.add(m,n) == Nat.add(p,r) : Nat},diff: {Nat.add(n,d) == r : Nat}) -> {m == Nat.add(p,d) : Nat}:
  +a = Nat.add(p,d)
  +b = Nat.add(p,Nat.add(d,n))
  +e = Equal.trans(Nat,Nat.add(m,n),Nat.add(p,r),Nat.add(a,n),mix,
    Equal.trans(Nat,Nat.add(p,r),b,Nat.add(a,n),Equal.cong(Nat,Nat,j => Nat.add(p,j),r,Nat.add(d,n),
      Equal.trans(Nat,r,Nat.add(n,d),Nat.add(d,n),Equal.sym(Nat,Nat.add(n,d),r,diff),N.add_comm(n,d))),
      Equal.sym(Nat,Nat.add(a,n),b,N.add_assoc(p,d,n))))
  N.add_left_cancel(n,m,a,Equal.trans(Nat,Nat.add(n,m),Nat.add(m,n),Nat.add(n,a),N.add_comm(n,m),
    Equal.trans(Nat,Nat.add(m,n),Nat.add(a,n),Nat.add(n,a),e,N.add_comm(a,n))))

def d11915(+b: U32,+out: U32,+k: Nat,bits: {U32.mul(11915,b) == out : U32},k_eq: {U32.to_nat(b) == k : Nat},room: N.le(U32.to_nat(b),L.pow2(4n))) ->
    {U32.to_nat(out) == Nat.mul(U32.to_nat(11915),k) : Nat}:
  %bits : {U32.to_nat(_) == Nat.mul(U32.to_nat(11915),k) : Nat}
  %k_eq : {U32.to_nat(U32.mul(11915,b)) == Nat.mul(U32.to_nat(11915),_) : Nat}
  S.mul(11915,b,14n,4n,S.weak_low(11915,16383,14n,14,{==},{==},{==}),room,{==})

def p2698(+b: U32,+out: U32,+k: Nat,bits: {U32.mul(2698,b) == out : U32},k_eq: {U32.to_nat(b) == k : Nat},room: N.le(U32.to_nat(b),L.pow2(4n))) ->
    {U32.to_nat(out) == Nat.mul(U32.to_nat(2698),k) : Nat}:
  %bits : {U32.to_nat(_) == Nat.mul(U32.to_nat(2698),k) : Nat}
  %k_eq : {U32.to_nat(U32.mul(2698,b)) == Nat.mul(U32.to_nat(2698),_) : Nat}
  S.mul(2698,b,12n,4n,S.weak_low(2698,4095,12n,12,{==},{==},{==}),room,{==})

def estimate_at(+m: Nat,+u: Nat,+d: Nat,+e: Nat,+a: Nat,+b: Nat,+p: Nat,+q: Nat,
    left: {Nat.add(Nat.mul(53n,a),Nat.mul(10n,b)) == p : Nat},
    right: {Nat.add(Nat.mul(16n,a),Nat.mul(3n,b)) == q : Nat},
    lo: {Nat.add(Nat.mul(m,53n),d) == Nat.mul(16n,u) : Nat},hi: {Nat.mul(m,10n) == Nat.add(Nat.mul(3n,u),e) : Nat}) ->
    {Nat.add(Nat.mul(m,p),Nat.mul(d,a)) == Nat.add(Nat.mul(q,u),Nat.mul(e,b)) : Nat}:
  %left : {Nat.add(Nat.mul(m,_),Nat.mul(d,a)) == Nat.add(Nat.mul(q,u),Nat.mul(e,b)) : Nat}
  %right : {Nat.add(Nat.mul(m,Nat.add(Nat.mul(53n,a),Nat.mul(10n,b))),Nat.mul(d,a)) == Nat.add(Nat.mul(_,u),Nat.mul(e,b)) : Nat}
  estimate(m,u,d,e,a,b,lo,hi)

def negative() -> {Nat.add(Nat.mul(U32.to_nat(78913),289n),U32.to_nat(671)) == Nat.mul(87n,L.pow2(18n)) : Nat}:
  negative_at(Nat.mul(U32.to_nat(78913),289n),Nat.mul(87n,L.pow2(18n)),U32.to_nat(671),Nat.mul(U32.to_nat(11915),3n),Nat.mul(U32.to_nat(2698),13n),
    estimate_at(U32.to_nat(78913),L.pow2(18n),U32.to_nat(11915),U32.to_nat(2698),3n,13n,289n,87n,{==},{==},S.negative(),S.positive()),
    S.add_difference(35074,35745,671,Nat.mul(U32.to_nat(2698),13n),Nat.mul(U32.to_nat(11915),3n),
      p2698(13,35074,13n,{==},{==},S.weak_low(13,15,4n,4,{==},{==},{==})),d11915(3,35745,3n,{==},{==},S.weak_low(3,15,4n,4,{==},{==},{==})),{==},{==}))

def positive() -> {Nat.mul(U32.to_nat(78913),103n) == Nat.add(Nat.mul(31n,L.pow2(18n)),U32.to_nat(1575)) : Nat}:
  positive_at(Nat.mul(U32.to_nat(78913),103n),Nat.mul(31n,L.pow2(18n)),U32.to_nat(1575),Nat.mul(U32.to_nat(11915),1n),Nat.mul(U32.to_nat(2698),5n),
    estimate_at(U32.to_nat(78913),L.pow2(18n),U32.to_nat(11915),U32.to_nat(2698),1n,5n,103n,31n,{==},{==},S.negative(),S.positive()),
    S.add_difference(11915,13490,1575,Nat.mul(U32.to_nat(11915),1n),Nat.mul(U32.to_nat(2698),5n),
      d11915(1,11915,1n,{==},{==},S.weak_low(1,15,4n,4,{==},{==},{==})),p2698(5,13490,5n,{==},{==},S.weak_low(5,15,4n,4,{==},{==},{==})),{==},{==}))
