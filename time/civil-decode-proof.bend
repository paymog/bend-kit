import Base
import ./pure.bend as T
import ./civil-word-proof.bend as W
import ./civil-month-proof.bend as M
import ./civil-month-word-proof.bend as MW
import ./civil-year-proof.bend as Y
import ./civil-year-word-proof.bend as YW
import ./civil-z-word-proof.bend as Z
import ./civil-shift-proof.bend as S
import ./civil-normalize-proof.bend as Shift
import ./civil-date-proof.bend as D
import ./civil-valid-proof.bend as V
import ./civil-quotient-proof.bend as Q
import ./duration-carry-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Bounds<-b: Nat,-e: Nat,-o: Nat,-y: Nat,-m: Nat,-d: Nat,-cap: Nat> is Data:
  Bounds{eproduct: N.lt(Nat.mul(e,b),cap), stage1: N.lt(YW.correction1(o),cap), stage1_sub: N.le(Nat.div(o,146096n),YW.correction1(o)),
    yproduct: N.lt(Nat.mul(365n,y),cap), yquarter: N.lt(Nat.add(Nat.mul(365n,y),Nat.div(y,4n)),cap),
    ycentury: N.le(Nat.div(y,100n),Nat.add(Nat.mul(365n,y),Nat.div(y,4n))),
    month_find_mul: N.lt(Nat.mul(5n,d),cap), month_find_add: N.lt(Nat.add(Nat.mul(5n,d),2n),cap),
    mproduct: N.lt(Nat.mul(153n,m),cap), madded: N.lt(Nat.add(Nat.mul(153n,m),2n),cap),
    eyear: N.lt(Nat.mul(e,400n),cap), year_sum: N.lt(Nat.add(y,Nat.mul(e,400n)),cap)}

type YearDivisors is Data:
  YearDivisors{q4: {U32.to_nat(1460) == 1460n : Nat}, q100: {U32.to_nat(36524) == 36524n : Nat}, q400: {U32.to_nat(146096) == 146096n : Nat}}

def joined.year(+z: U32,+e: Nat,+y: Nat,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},er: {U32.to_nat(Z.era_part(z)) == e : Nat},
  yv: {U32.to_nat(Z.yoe_part(z)) == y : Nat},prod: N.lt(Nat.mul(e,400n),cap),sum: N.lt(Nat.add(y,Nat.mul(e,400n)),cap)) ->
  {U32.to_nat(Z.year_part(z)) == A.pack(400n,e,y) : Nat}:
  +era = Z.era_part(z)
  +yr = Z.yoe_part(z)
  +c = Nat.mul(e,400n)
  +mid = Nat.add(y,c)
  +exact = W.mul(era,400,e,400n,cap,ec,er,{==},prod)
  Equal.trans(Nat,U32.to_nat(Z.year_part(z)),mid,A.pack(400n,e,y),
    W.add(yr,U32.mul(era,400),y,c,cap,ec,yv,exact,sum),Y.add.right(y,c,Nat.mul(400n,e),N.mul_comm(e,400n)))

def finish.flag(+z: U32,+y: U32,+m: U32,+d: U32,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},mfit: N.lt(U32.to_nat(m),cap),
  +ef: {U32.to_nat(Z.year_part(z)) == D.shifted(U32.to_nat(y),U32.to_nat(m)) : Nat},
  +em: {U32.to_nat(Z.month_part(z)) == V.model(U32.to_nat(m)) : Nat},
  month: Shift.Month<Nat.is_le(U32.to_nat(m),2n),U32.to_nat(m)>) ->
  {T.Date.of_z.fin(Nat.is_lt(V.model(U32.to_nat(m)),10n),Z.year_part(z),Z.month_part(z),d) == T.Date{y,m,d} : T.Date}:
  match month:
    case Shift.JanFeb{_,ey,ep,flag}:
      %Equal.sym(Bool,Nat.is_lt(V.model(U32.to_nat(m)),10n),False{},flag) : {T.Date.of_z.fin(_,Z.year_part(z),Z.month_part(z),d) == T.Date{y,m,d} : T.Date}
      +en = Equal.trans(Nat,U32.to_nat(Z.year_part(z)),D.shifted(U32.to_nat(y),U32.to_nat(m)),Nat.add(U32.to_nat(y),399n),ef,
        Equal.cong(Nat,Nat,v => Nat.add(U32.to_nat(y),v),D.mshift(U32.to_nat(m)),399n,ey))
      +en2 = Equal.trans(Nat,U32.to_nat(Z.month_part(z)),V.model(U32.to_nat(m)),Nat.add(U32.to_nat(m),9n),em,ep)
      S.fin.jf(y,m,d,Z.year_part(z),Z.month_part(z),en,en2)
    case Shift.MarchOn{_,ey,ep,flag}:
      %Equal.sym(Bool,Nat.is_lt(V.model(U32.to_nat(m)),10n),True{},flag) : {T.Date.of_z.fin(_,Z.year_part(z),Z.month_part(z),d) == T.Date{y,m,d} : T.Date}
      +en = Equal.trans(Nat,U32.to_nat(Z.year_part(z)),D.shifted(U32.to_nat(y),U32.to_nat(m)),Nat.add(U32.to_nat(y),400n),ef,
        Equal.cong(Nat,Nat,v => Nat.add(U32.to_nat(y),v),D.mshift(U32.to_nat(m)),400n,ey))
      +en2 = Equal.trans(Nat,U32.to_nat(m),Nat.add(V.model(U32.to_nat(m)),3n),Nat.add(U32.to_nat(Z.month_part(z)),3n),
        Equal.sym(Nat,Nat.add(V.model(U32.to_nat(m)),3n),U32.to_nat(m),ep),
        Y.add.left(3n,V.model(U32.to_nat(m)),U32.to_nat(Z.month_part(z)),Equal.sym(Nat,U32.to_nat(Z.month_part(z)),V.model(U32.to_nat(m)),em)))
      S.fin.mar(y,m,d,Z.year_part(z),Z.month_part(z),cap,ec,en,en2,mfit)
def finish.parts(+z: U32,+y: U32,+m: U32,+d: U32,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},mfit: N.lt(U32.to_nat(m),cap),
  +ef: {U32.to_nat(Z.year_part(z)) == D.shifted(U32.to_nat(y),U32.to_nat(m)) : Nat},
  +em: {U32.to_nat(Z.month_part(z)) == V.model(U32.to_nat(m)) : Nat},ed: {Z.day_part(z) == d : U32},
  month: Shift.Month<Nat.is_le(U32.to_nat(m),2n),U32.to_nat(m)>) -> {T.Date.of_z(z) == T.Date{y,m,d} : T.Date}:
  Z.from_parts(z,V.model(U32.to_nat(m)),Z.year_part(z),d,T.Date{y,m,d},em,{==},ed,finish.flag(z,y,m,d,cap,ec,mfit,ef,em,month))


def decode.parts(+z: U32,+y: U32,+m: U32,+d: U32,+base: Nat,+e: Nat,+yr: Nat,+dm: Nat,+day0: Nat,+rest: Nat,+cap: Nat,
  +ec: {cap == L.pow2(32n) : Nat},requested: {A.pack(400n,e,yr) == D.shifted(U32.to_nat(y),U32.to_nat(m)) : Nat},
  month_model: {dm == V.model(U32.to_nat(m)) : Nat},+day_model: {Nat.add(day0,1n) == U32.to_nat(d) : Nat},
  split: +Sigma<{U32.to_nat(Z.era_part(z)) == e : Nat},_ => {U32.to_nat(Z.doe_part(z)) == rest : Nat}>,
  rem_model: {rest == Nat.add(Y.start(yr),Nat.add(Q.start(dm),day0)) : Nat},
  year_inv: {Y.decode(rest) == yr : Nat}, month_inv: {Q.index(Nat.add(Q.start(dm),day0)) == dm : Nat},
  divs: YearDivisors,fs: Bounds<base,e,rest,yr,dm,Nat.add(Q.start(dm),day0),cap>,
  shape: Shift.Month<Nat.is_le(U32.to_nat(m),2n),U32.to_nat(m)>) -> {T.Date.of_z(z) == T.Date{y,m,d} : T.Date}:
  (ee,+de) = split
  YearDivisors{q4,q100,q400} = divs
  Bounds{_,rf,ru,yf,ya,yc,df,da,mf,ma,ep,yp} = fs
  +yrW = Z.yoe_part(z)
  +yrv = Equal.trans(Nat,U32.to_nat(yrW),Y.decode(rest),yr,YW.year(Z.doe_part(z),rest,cap,ec,de,q4,q100,q400,rf,ru),year_inv)
  +doy = Nat.add(Q.start(dm),day0)
  +edoy = Z.residual(Z.doe_part(z),yrW,yr,doy,
    Equal.trans(Nat,U32.to_nat(Z.doe_part(z)),rest,Nat.add(Y.start(yr),doy),de,rem_model),YW.start(yrW,yr,cap,ec,yrv,yf,ya,yc))
  +mpW = Z.month_part(z)
  +mpv = Equal.trans(Nat,U32.to_nat(mpW),Q.index(doy),dm,MW.month(Z.doy_part(z),doy,cap,ec,edoy,df,da),month_inv)
  +day_fit : N.lt(Nat.add(day0,1n),cap) = (%Equal.sym(Nat,Nat.add(day0,1n),U32.to_nat(d),day_model) : N.lt(_,cap);
    %Equal.sym(Nat,cap,L.pow2(32n),ec) : N.lt(U32.to_nat(d),_); L.u32_to_nat_lt(d))
  +dv = MW.day(Z.doy_part(z),mpW,dm,day0,cap,ec,edoy,mpv,mf,ma,day_fit)
  +day = L.u32_to_nat_inj(Z.day_part(z),d,Equal.trans(Nat,U32.to_nat(Z.day_part(z)),Nat.add(day0,1n),U32.to_nat(d),dv,day_model))
  +mfit : N.lt(U32.to_nat(m),cap) = (%Equal.sym(Nat,cap,L.pow2(32n),ec) : N.lt(U32.to_nat(m),_); L.u32_to_nat_lt(m))
  finish.parts(z,y,m,d,cap,ec,mfit,
    Equal.trans(Nat,U32.to_nat(Z.year_part(z)),A.pack(400n,e,yr),D.shifted(U32.to_nat(y),U32.to_nat(m)),joined.year(z,e,yr,cap,ec,ee,yrv,ep,yp),requested),
    Equal.trans(Nat,U32.to_nat(mpW),dm,V.model(U32.to_nat(m)),mpv,month_model),day,shape)
