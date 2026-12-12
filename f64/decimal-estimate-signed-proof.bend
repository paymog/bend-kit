import Base
import ./decimal-estimate-balance-proof.bend as Balance
import ./decimal-limb-proof.bend as Big
import ./decimal-estimate-bounds-proof.bend as Bounds
import ./decimal-estimate-envelope-proof.bend as Envelope
import ./decimal-estimate-margin-proof.bend as Marg
import ./decimal-estimate-word-proof.bend as W
import ./decimal-fix-proof.bend as Fix
import ./decimal-signed-power-proof.bend as Cross
import bend-mathlib@0.8.0.0/nat.bend as N

type Signed<-a: Nat,-center: Nat> is Data:
  Signed{pos: Nat,neg: Nat,replay: {Nat.add(pos,center) == Nat.add(neg,a) : Nat}}

def signed_case(lo: Bool,+a: Nat,+center: Nat,test: {Cmp.is_lt(Nat.cmp(a,center)) == lo : Bool}) -> Signed<a,center>:
  match lo:
    case False{}: Signed{Nat.sub(a,center),0n,N.sub_add_cancel(a,center,N.le_of_not_lt(a,center,test))}
    case True{}: Signed{0n,Nat.sub(center,a),Equal.sym(Nat,Nat.add(Nat.sub(center,a),a),center,N.sub_add_cancel(center,a,N.le_of_lt(a,center,test)))}

def signed(+a: Nat,+center: Nat) -> Signed<a,center>:
  signed_case(Cmp.is_lt(Nat.cmp(a,center)),a,center,{==})

def swap(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(a,Nat.add(b,c)) == Nat.add(b,Nat.add(a,c)) : Nat}:
  +l = Nat.add(Nat.add(a,b),c)
  +r = Nat.add(Nat.add(b,a),c)
  Equal.trans(Nat,Nat.add(a,Nat.add(b,c)),l,Nat.add(b,Nat.add(a,c)),Equal.sym(Nat,l,Nat.add(a,Nat.add(b,c)),N.add_assoc(a,b,c)),
    Equal.trans(Nat,l,r,Nat.add(b,Nat.add(a,c)),Equal.cong(Nat,Nat,j => Nat.add(j,c),Nat.add(a,b),Nat.add(b,a),N.add_comm(a,b)),N.add_assoc(b,a,c)))

def scale_eq(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+u: Nat,eq: {Nat.add(a,b) == Nat.add(c,d) : Nat}) ->
    {Nat.add(Nat.mul(a,u),Nat.mul(b,u)) == Nat.add(Nat.mul(c,u),Nat.mul(d,u)) : Nat}:
  +l = Nat.mul(Nat.add(a,b),u)
  +r = Nat.mul(Nat.add(c,d),u)
  +ls = Nat.add(Nat.mul(a,u),Nat.mul(b,u))
  +rs = Nat.add(Nat.mul(c,u),Nat.mul(d,u))
  Equal.trans(Nat,ls,l,rs,Equal.sym(Nat,l,ls,N.add_mul(a,b,u)),
    Equal.trans(Nat,l,r,rs,Equal.cong(Nat,Nat,j => Nat.mul(j,u),Nat.add(a,b),Nat.add(c,d),eq),N.add_mul(c,d,u)))

def balance(+ep: Nat,+en: Nat,+dp: Nat,+dn: Nat,+x: Nat,+k: Nat,+b: Nat,+d: Nat,+gap: Nat,
    bin: {Nat.add(ep,b) == Nat.add(en,x) : Nat},dec: {Nat.add(dp,d) == Nat.add(dn,k) : Nat},base: {d == Nat.add(b,gap) : Nat}) ->
    {Nat.add(Nat.add(ep,dn),k) == Nat.add(Nat.add(Nat.add(en,dp),x),gap) : Nat}:
  +start = Nat.add(Nat.add(ep,dn),k)
  +left = Nat.add(ep,Nat.add(dn,k))
  +mid = Nat.add(ep,Nat.add(dp,d))
  +middle = Nat.add(dp,Nat.add(ep,d))
  +end = Nat.add(dp,Nat.add(ep,Nat.add(b,gap)))
  +right = Nat.add(dp,Nat.add(Nat.add(ep,b),gap))
  +last = Nat.add(dp,Nat.add(Nat.add(en,x),gap))
  +result = Nat.add(Nat.add(Nat.add(en,dp),x),gap)
  +bridge = Equal.trans(Nat,start,left,mid,N.add_assoc(ep,dn,k),
    Equal.cong(Nat,Nat,j => Nat.add(ep,j),Nat.add(dn,k),Nat.add(dp,d),Equal.sym(Nat,Nat.add(dp,d),Nat.add(dn,k),dec)))
  +switch = Equal.trans(Nat,mid,middle,right,swap(ep,dp,d),
    Equal.trans(Nat,middle,end,right,Equal.cong(Nat,Nat,j => Nat.add(dp,Nat.add(ep,j)),d,Nat.add(b,gap),base),
      Equal.cong(Nat,Nat,j => Nat.add(dp,j),Nat.add(ep,Nat.add(b,gap)),Nat.add(Nat.add(ep,b),gap),
        Equal.sym(Nat,Nat.add(Nat.add(ep,b),gap),Nat.add(ep,Nat.add(b,gap)),N.add_assoc(ep,b,gap)))))
  Equal.trans(Nat,start,mid,result,bridge,
    Equal.trans(Nat,mid,right,result,switch,
      Equal.trans(Nat,right,last,result,Equal.cong(Nat,Nat,j => Nat.add(dp,Nat.add(j,gap)),Nat.add(ep,b),Nat.add(en,x),bin),
        Equal.trans(Nat,last,Nat.add(Nat.add(dp,Nat.add(en,x)),gap),result,
          Equal.sym(Nat,Nat.add(Nat.add(dp,Nat.add(en,x)),gap),last,N.add_assoc(dp,Nat.add(en,x),gap)),
          Equal.cong(Nat,Nat,j => Nat.add(j,gap),Nat.add(dp,Nat.add(en,x)),Nat.add(Nat.add(en,dp),x),
            Equal.trans(Nat,Nat.add(dp,Nat.add(en,x)),Nat.add(en,Nat.add(dp,x)),Nat.add(Nat.add(en,dp),x),swap(dp,en,x),
              Equal.sym(Nat,Nat.add(Nat.add(en,dp),x),Nat.add(en,Nat.add(dp,x)),N.add_assoc(en,dp,x))))))))

def cancel(+a: Nat,+b: Nat,+c: Nat,h: N.le(Nat.add(a,c),Nat.add(b,c))) -> N.le(a,b):
  Envelope.cancel(a,b,1n,c,{==},(%Equal.sym(Nat,Nat.mul(a,1n),a,N.mul_one(a)) : N.le(Nat.add(_,c),Nat.add(Nat.mul(b,1n),c)); %Equal.sym(Nat,Nat.mul(b,1n),b,N.mul_one(b)) : N.le(Nat.add(a,c),Nat.add(_,c)); h))

def upper(+a: Nat,+c: Nat,+x: Nat,+k: Nat,+gap: Nat,+slack: Nat,+lo: Nat,
    eq: {Nat.add(a,k) == Nat.add(Nat.add(c,x),gap) : Nat},trim: {Nat.add(lo,slack) == gap : Nat},margin: N.le(Nat.add(x,lo),k)) -> N.le(a,Nat.add(c,slack)):
  +small = Nat.add(c,Nat.add(x,lo))
  +large = Nat.add(c,k)
  +p = Nat.add(Nat.add(c,x),gap)
  +r = Nat.add(Nat.add(c,slack),k)
  +le : N.le(Nat.add(small,slack),Nat.add(large,slack)) =
    N.add_le_add_right(small,large,slack,N.add_le_add_left(Nat.add(x,lo),k,c,margin))
  +l1 = Equal.trans(Nat,Nat.add(a,k),p,Nat.add(small,slack),eq,
    Equal.trans(Nat,p,Nat.add(Nat.add(c,x),Nat.add(lo,slack)),Nat.add(small,slack),
      Equal.cong(Nat,Nat,j => Nat.add(Nat.add(c,x),j),gap,Nat.add(lo,slack),Equal.sym(Nat,Nat.add(lo,slack),gap,trim)),
      Equal.trans(Nat,Nat.add(Nat.add(c,x),Nat.add(lo,slack)),Nat.add(Nat.add(Nat.add(c,x),lo),slack),Nat.add(small,slack),
        Equal.sym(Nat,Nat.add(Nat.add(Nat.add(c,x),lo),slack),Nat.add(Nat.add(c,x),Nat.add(lo,slack)),N.add_assoc(Nat.add(c,x),lo,slack)),
        Equal.cong(Nat,Nat,j => Nat.add(j,slack),Nat.add(Nat.add(c,x),lo),small,N.add_assoc(c,x,lo)))))
  cancel(a,Nat.add(c,slack),k,
    (%Equal.sym(Nat,Nat.add(a,k),Nat.add(small,slack),l1) : N.le(_,r); %Equal.sym(Nat,r,Nat.add(large,slack),Balance.sum_swap(c,slack,k)) : N.le(Nat.add(small,slack),_); le))

def lower(+a: Nat,+c: Nat,+x: Nat,+k: Nat,+gap: Nat,+slack: Nat,+hi: Nat,
    eq: {Nat.add(a,k) == Nat.add(Nat.add(c,x),gap) : Nat},margin: N.le(k,Nat.add(x,hi)),room: N.le(hi,Nat.add(gap,slack))) -> N.le(c,Nat.add(a,slack)):
  +left = Nat.add(Nat.add(c,x),gap)
  +right = Nat.add(Nat.add(a,slack),Nat.add(x,gap))
  +p = Nat.add(x,Nat.add(gap,slack))
  +q = Nat.add(a,p)
  +le = N.add_le_add_left(k,p,a,N.le_trans(k,Nat.add(x,hi),p,margin,N.add_le_add_left(hi,Nat.add(gap,slack),x,room)))
  +ra = Equal.trans(Nat,right,Nat.add(a,Nat.add(slack,Nat.add(x,gap))),q,N.add_assoc(a,slack,Nat.add(x,gap)),
    Equal.cong(Nat,Nat,j => Nat.add(a,j),Nat.add(slack,Nat.add(x,gap)),p,
      Equal.trans(Nat,Nat.add(slack,Nat.add(x,gap)),Nat.add(Nat.add(x,gap),slack),p,N.add_comm(slack,Nat.add(x,gap)),N.add_assoc(x,gap,slack))))
  cancel(c,Nat.add(a,slack),Nat.add(x,gap),
    (%N.add_assoc(c,x,gap) : N.le(_,right);
     %eq : N.le(_,right);
     %Equal.sym(Nat,right,q,ra) : N.le(Nat.add(a,k),_); le))

def pad(+a: Nat,+b: Nat,+c: Nat,+r: Nat,+f: Nat,+slack: Nat,
    size: {Nat.mul(f,r) == slack : Nat},le: N.le(a,Nat.add(Nat.add(b,Nat.mul(c,r)),slack))) ->
    N.le(a,Nat.add(b,Nat.mul(Nat.add(c,f),r))):
  %Equal.sym(Nat,Nat.mul(Nat.add(c,f),r),Nat.add(Nat.mul(c,r),Nat.mul(f,r)),N.add_mul(c,f,r)) : N.le(a,Nat.add(b,_))
  %N.add_assoc(b,Nat.mul(c,r),Nat.mul(f,r)) : N.le(a,_)
  %Equal.sym(Nat,Nat.mul(f,r),slack,size) : N.le(a,Nat.add(Nat.add(b,Nat.mul(c,r)),_))
  le

def pad_first(+a: Nat,+b: Nat,+c: Nat,+r: Nat,+f: Nat,+slack: Nat,
    size: {Nat.mul(f,r) == slack : Nat},le: N.le(a,Nat.add(Nat.add(b,Nat.mul(c,r)),slack))) ->
    N.le(a,Nat.add(Nat.mul(Nat.add(c,f),r),b)):
  %N.add_comm(b,Nat.mul(Nat.add(c,f),r)) : N.le(a,_)
  pad(a,b,c,r,f,slack,size,le)

type Room<-ep: Nat,-en: Nat,-dp: Nat,-dn: Nat> is Data:
  Room{upper: N.le(Cross.term(ep,dn),Cross.term(en,Nat.add(dp,4n))),lower: N.le(Cross.term(en,dp),Cross.term(ep,Nat.add(dn,4n)))}

def regroup(+x: Nat,+c: Nat,+i: Nat,+j: Nat,+p: Nat,+u: Nat,+q: Nat,
    xe: {x == Nat.mul(i,j) : Nat},me: {Nat.mul(i,c) == Nat.mul(p,u) : Nat},ue: {Nat.mul(u,j) == q : Nat}) ->
    {Nat.mul(x,c) == Nat.mul(p,q) : Nat}:
  %Equal.sym(Nat,x,Nat.mul(i,j),xe) : {Nat.mul(_,c) == Nat.mul(p,q) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.mul(i,j),c),Nat.mul(Nat.mul(i,c),j),Big.product_order(i,j,c)) : {_ == Nat.mul(p,q) : Nat}
  %Equal.sym(Nat,Nat.mul(i,c),Nat.mul(p,u),me) : {Nat.mul(_,j) == Nat.mul(p,q) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.mul(p,u),j),Nat.mul(p,Nat.mul(u,j)),N.mul_assoc(p,u,j)) : {_ == Nat.mul(p,q) : Nat}
  Equal.cong(Nat,Nat,k => Nat.mul(p,k),Nat.mul(u,j),q,ue)

def bias(+l: Nat,+r: Nat,+p: Nat,+q: Nat,+chunk: Nat,+shift: Nat,+s: Nat,
    left: {l == Nat.mul(p,chunk) : Nat},right: {r == Nat.mul(q,chunk) : Nat},
    gap: {s == Nat.mul(shift,chunk) : Nat},eq: {p == Nat.add(q,shift) : Nat}) -> {l == Nat.add(r,s) : Nat}:
  %Equal.sym(Nat,l,Nat.mul(p,chunk),left) : {_ == Nat.add(r,s) : Nat}
  %Equal.sym(Nat,r,Nat.mul(q,chunk),right) : {Nat.mul(p,chunk) == Nat.add(_,s) : Nat}
  %Equal.sym(Nat,s,Nat.mul(shift,chunk),gap) : {Nat.mul(p,chunk) == Nat.add(Nat.mul(q,chunk),_) : Nat}
  %Equal.sym(Nat,p,Nat.add(q,shift),eq) : {Nat.mul(_,chunk) == Nat.add(Nat.mul(q,chunk),Nat.mul(shift,chunk)) : Nat}
  N.add_mul(q,shift,chunk)

def wide_bias() -> {Nat.mul(400n,53n) == Nat.add(Nat.mul(1075n,16n),4000n) : Nat}:
  bias(Nat.mul(400n,53n),Nat.mul(1075n,16n),212n,172n,100n,40n,4000n,
    regroup(400n,53n,4n,100n,212n,1n,100n,{==},{==},{==}),regroup(1075n,16n,43n,25n,172n,4n,100n,{==},{==},{==}),{==},{==})

def bands(+x: Nat,+k: Nat,+base: Nat,+cap: Nat,+ep: Nat,+en: Nat,+dp: Nat,+dn: Nat,+radix: Fix.Radix<base,cap>,
    +bin: {Nat.add(ep,1075n) == Nat.add(en,x) : Nat},+dec: {Nat.add(dp,400n) == Nat.add(dn,k) : Nat},
    wide: Marg.Between<k,x,53n,16n,3788n,4196n>,narrow: Marg.Between<k,x,10n,3n,735n,812n>) -> Room<ep,en,dp,dn>:
  Marg.Between{wide_lo,wide_hi} = wide
  Marg.Between{narrow_lo,narrow_hi} = narrow
  +e16 = Nat.mul(ep,16n)
  +n16 = Nat.mul(en,16n)
  +p53 = Nat.mul(dp,53n)
  +n53 = Nat.mul(dn,53n)
  +e3 = Nat.mul(ep,3n)
  +n3 = Nat.mul(en,3n)
  +p10 = Nat.mul(dp,10n)
  +n10 = Nat.mul(dn,10n)
  +a = Nat.add(e16,n53)
  +c = Nat.add(n16,p53)
  +b = Nat.add(e3,n10)
  +d = Nat.add(n3,p10)
  +we = balance(e16,n16,p53,n53,Nat.mul(x,16n),Nat.mul(k,53n),Nat.mul(1075n,16n),Nat.mul(400n,53n),4000n,
    scale_eq(ep,1075n,en,x,16n,bin),scale_eq(dp,400n,dn,k,53n,dec),wide_bias())
  +ne = balance(e3,n3,p10,n10,Nat.mul(x,3n),Nat.mul(k,10n),Nat.mul(1075n,3n),Nat.mul(400n,10n),775n,
    scale_eq(ep,1075n,en,x,3n,bin),scale_eq(dp,400n,dn,k,10n,dec),{==})
  +up_w = pad(a,n16,dp,53n,4n,212n,{==},upper(a,c,Nat.mul(x,16n),Nat.mul(k,53n),4000n,212n,3788n,we,{==},wide_lo))
  +up_n = pad_first(b,n3,dp,10n,4n,40n,{==},upper(b,d,Nat.mul(x,3n),Nat.mul(k,10n),775n,40n,735n,ne,{==},narrow_lo))
  +lo_w = pad(c,e16,dn,53n,4n,212n,{==},lower(a,c,Nat.mul(x,16n),Nat.mul(k,53n),4000n,212n,4196n,we,wide_hi,{==}))
  +lo_n = pad_first(d,e3,dn,10n,4n,40n,{==},lower(b,d,Nat.mul(x,3n),Nat.mul(k,10n),775n,40n,812n,ne,narrow_hi,{==}))
  Room{Cross.compare(ep,en,dn,Nat.add(dp,4n),base,cap,radix,up_w,(%N.add_comm(e3,n10) : N.le(_,Nat.add(Nat.mul(Nat.add(dp,4n),10n),n3)); up_n)),
    Cross.compare(en,ep,dp,Nat.add(dn,4n),base,cap,radix,lo_w,(%N.add_comm(n3,p10) : N.le(_,Nat.add(Nat.mul(Nat.add(dn,4n),10n),e3)); lo_n))}
