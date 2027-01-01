import Base
import ./decimal-limb-proof.bend as Big
import ./decimal-estimate-signed-proof.bend as Estimate
import ./decimal-fallback-room-proof.bend as Room
import ./decimal-fix-normal-proof.bend as Normal
import ./decimal-fix-proof.bend as Fix
import ./decimal-print-scale-proof.bend as S
import ./decimal-signed-power-proof.bend as Cross
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scaled(+r: Nat,+s: Nat,+mp: Nat,+mm: Nat,+dp: Nat,+dn: Nat) -> S.Ratio:
  +n = Fix.power(dn)
  S.Ratio{Nat.mul(r,n),Nat.mul(s,Fix.power(dp)),Nat.mul(mp,n),Nat.mul(mm,n)}

def scale(dir: Bool,+digits: Nat,+r: Nat,+s: Nat,+mp: Nat,+mm: Nat) ->
    {S.ratio_scaled(dir,Fix.power(digits),S.Ratio{r,s,mp,mm}) == scaled(r,s,mp,mm,Bool.pick(Nat,dir,digits,0n),Bool.pick(Nat,dir,0n,digits)) : S.Ratio}:
  match dir:
    case False{}:
      +f = Fix.power(digits)
      Equal.cong(Nat,S.Ratio,j => S.Ratio{Nat.mul(r,f),j,Nat.mul(mp,f),Nat.mul(mm,f)},s,Nat.mul(s,1n),Equal.sym(Nat,Nat.mul(s,1n),s,N.mul_one(s)))
    case True{}:
      +q = Nat.mul(s,Fix.power(digits))
      %Equal.sym(Nat,Nat.mul(r,1n),r,N.mul_one(r)) : {S.Ratio{r,q,mp,mm} == S.Ratio{_,q,Nat.mul(mp,1n),Nat.mul(mm,1n)} : S.Ratio}
      %Equal.sym(Nat,Nat.mul(mp,1n),mp,N.mul_one(mp)) : {S.Ratio{r,q,mp,mm} == S.Ratio{r,q,_,Nat.mul(mm,1n)} : S.Ratio}
      %Equal.sym(Nat,Nat.mul(mm,1n),mm,N.mul_one(mm)) : {S.Ratio{r,q,mp,mm} == S.Ratio{r,q,mp,_} : S.Ratio}
      {==}

def shifted(+a: Nat,+t: Nat,+dp: Nat) -> {Nat.mul(L.pow2(Nat.add(a,t)),Fix.power(dp)) == Nat.mul(Cross.term(a,dp),L.pow2(t)) : Nat}:
  +x = L.pow2(a)
  +y = L.pow2(t)
  +p = Nat.mul(x,y)
  +h = Fix.power(dp)
  Equal.trans(Nat,Nat.mul(L.pow2(Nat.add(a,t)),h),Nat.mul(p,h),Nat.mul(Cross.term(a,dp),y),
    Equal.cong(Nat,Nat,k => Nat.mul(k,h),L.pow2(Nat.add(a,t)),p,Field.pow2_add(a,t)),Big.product_order(x,y,h))

def upper_shift(+a: Nat,+t: Nat,+d: Nat,shift: {d == Nat.add(Nat.add(a,t),1n) : Nat}) ->
    {L.pow2(d) == Nat.mul(L.pow2(Nat.add(a,t)),2n) : Nat}:
  +j = Nat.add(a,t)
  Equal.trans(Nat,L.pow2(d),L.pow2(Nat.add(j,1n)),Nat.mul(L.pow2(j),2n),Equal.cong(Nat,Nat,L.pow2,d,Nat.add(j,1n),shift),Field.pow2_add(j,1n))

def upper_extent(+m: Nat,+a: Nat,+t: Nat,+d: Nat,+dn: Nat,shift: {d == Nat.add(Nat.add(a,t),1n) : Nat}) ->
    {Nat.add(Nat.mul(Nat.mul(m,L.pow2(d)),Fix.power(dn)),Nat.mul(L.pow2(Nat.add(a,t)),Fix.power(dn))) ==
      Nat.mul(Nat.add(Nat.mul(m,2n),1n),Nat.mul(Cross.term(a,dn),L.pow2(t))) : Nat}:
  +f = Fix.power(dn)
  +q = L.pow2(Nat.add(a,t))
  +v = Nat.mul(q,f)
  +z = Nat.mul(m,2n)
  +start = Nat.mul(Nat.mul(m,L.pow2(d)),f)
  +mid = Nat.mul(Nat.mul(m,Nat.mul(q,2n)),f)
  +next = Nat.mul(Nat.mul(z,q),f)
  +p = Nat.mul(z,v)
  +c = Nat.mul(Cross.term(a,dn),L.pow2(t))
  +transform = Equal.trans(Nat,start,mid,p,
    Equal.cong(Nat,Nat,j => Nat.mul(Nat.mul(m,j),f),L.pow2(d),Nat.mul(q,2n),upper_shift(a,t,d,shift)),
    Equal.trans(Nat,mid,next,p,
      Equal.cong(Nat,Nat,j => Nat.mul(j,f),Nat.mul(m,Nat.mul(q,2n)),Nat.mul(z,q),
        Equal.trans(Nat,Nat.mul(m,Nat.mul(q,2n)),Nat.mul(Nat.mul(m,q),2n),Nat.mul(z,q),
          Equal.sym(Nat,Nat.mul(Nat.mul(m,q),2n),Nat.mul(m,Nat.mul(q,2n)),N.mul_assoc(m,q,2n)),Big.product_order(m,q,2n))),N.mul_assoc(z,q,f)))
  Equal.trans(Nat,Nat.add(start,v),Nat.add(p,v),Nat.mul(Nat.add(z,1n),c),Equal.cong(Nat,Nat,j => Nat.add(j,v),start,p,transform),
    Equal.trans(Nat,Nat.add(p,v),Nat.mul(Nat.add(z,1n),v),Nat.mul(Nat.add(z,1n),c),
      Equal.sym(Nat,Nat.mul(Nat.add(z,1n),v),Nat.add(p,v),(%N.one_mul(v) : {Nat.mul(Nat.add(z,1n),v) == Nat.add(p,_) : Nat}; N.add_mul(z,1n,v))),
      Equal.cong(Nat,Nat,j => Nat.mul(Nat.add(z,1n),j),v,c,shifted(a,t,dn))))

def denominator(+b: Nat,+t: Nat,+d: Nat,+dp: Nat,shift: {d == Nat.add(Nat.add(b,t),1n) : Nat}) ->
    {Nat.mul(L.pow2(d),Fix.power(dp)) == Nat.mul(Nat.mul(Cross.term(b,dp),L.pow2(t)),2n) : Nat}:
  +q = L.pow2(Nat.add(b,t))
  +f = Fix.power(dp)
  +x = Nat.mul(q,f)
  +y = Nat.mul(Cross.term(b,dp),L.pow2(t))
  Equal.trans(Nat,Nat.mul(L.pow2(d),f),Nat.mul(Nat.mul(q,2n),f),Nat.mul(y,2n),
    Equal.cong(Nat,Nat,k => Nat.mul(k,f),L.pow2(d),Nat.mul(q,2n),upper_shift(b,t,d,shift)),
    Equal.trans(Nat,Nat.mul(Nat.mul(q,2n),f),Nat.mul(x,2n),Nat.mul(y,2n),Big.product_order(q,2n,f),Equal.cong(Nat,Nat,k => Nat.mul(k,2n),x,y,shifted(b,t,dp))))

def transport(+ratio: S.Ratio,+u: Nat,+v: Nat,+f: Nat,
    +upper: {Normal.upper(ratio) == u : Nat},+denom: {Normal.denom(ratio) == v : Nat},
    fit: N.lt(u,Nat.mul(v,Fix.power(f))) & N.lt(v,Nat.mul(u,Fix.power(1n+f)))) ->
    Normal.UpRoom(f,ratio) & Normal.LowerRoom(f,ratio):
  (hi,lo) = fit
  +a = Normal.upper(ratio)
  +b = Normal.denom(ratio)
  ((%Equal.sym(Nat,a,u,upper) : N.lt(_,Nat.mul(b,Fix.power(f))); %Equal.sym(Nat,b,v,denom) : N.lt(u,Nat.mul(_,Fix.power(f))); hi),
   (%Equal.sym(Nat,b,v,denom) : N.lt(_,Nat.mul(a,Fix.power(1n+f))); %Equal.sym(Nat,a,u,upper) : N.lt(v,Nat.mul(_,Fix.power(1n+f))); lo))

def exact(+ratio: S.Ratio,+m: Nat,+floor: Nat,+a: Nat,+b: Nat,+t: Nat,+r: Nat,+s: Nat,+mm: Nat,+dp: Nat,+dn: Nat,
    +rank: {ratio == scaled(Nat.mul(m,L.pow2(r)),L.pow2(s),L.pow2(Nat.add(a,t)),mm,dp,dn) : S.Ratio},
    er: {r == Nat.add(Nat.add(a,t),1n) : Nat},es: {s == Nat.add(Nat.add(b,t),1n) : Nat},
    lower: N.le(L.pow2(floor),m),upper: N.lt(m,L.pow2(1n+floor)),band: Estimate.Room<Nat.add(a,1n+floor),b,dp,dn>) ->
    Normal.UpRoom(4n,ratio) & Normal.LowerRoom(4n,ratio):
  +model = scaled(Nat.mul(m,L.pow2(r)),L.pow2(s),L.pow2(Nat.add(a,t)),mm,dp,dn)
  +u = Nat.mul(Nat.add(Nat.mul(m,2n),1n),Nat.mul(Cross.term(a,dn),L.pow2(t)))
  +v = Nat.mul(Nat.mul(Cross.term(b,dp),L.pow2(t)),2n)
  +ae = Equal.trans(Nat,Normal.upper(ratio),Normal.upper(model),u,Equal.cong(S.Ratio,Nat,Normal.upper,ratio,model,rank),upper_extent(m,a,t,r,dn,er))
  +be = Equal.trans(Nat,Normal.denom(ratio),Normal.denom(model),v,Equal.cong(S.Ratio,Nat,Normal.denom,ratio,model,rank),denominator(b,t,s,dp,es))
  transport(ratio,u,v,4n,ae,be,Room.room(m,floor,a,b,dp,dn,t,lower,upper,band))
