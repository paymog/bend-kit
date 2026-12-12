import Base
import ./pure.bend as T
import ./civil-date-proof.bend as D
import ./civil-valid-proof.bend as V
import ./civil-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def choose.year(jf: Bool,y: U32) -> U32:
  match jf:
    case True{}: U32.add(y,399)
    case False{}: U32.add(y,400)

def choose.month(jf: Bool,m: U32) -> U32:
  match jf:
    case True{}: U32.add(m,9)
    case False{}: U32.sub(m,3)

type Month<-jf: Bool,-m: Nat> is Data:
  JanFeb{flag: {jf == True{} : Bool}, shift: {D.mshift(m) == 399n : Nat}, month: {V.model(m) == Nat.add(m,9n) : Nat}, late: {Nat.is_lt(V.model(m),10n) == False{} : Bool}}
  MarchOn{flag: {jf == False{} : Bool}, shift: {D.mshift(m) == 400n : Nat}, month: {Nat.add(V.model(m),3n) == m : Nat}, early: {Nat.is_lt(V.model(m),10n) == True{} : Bool}}

def normalize(m: Nat,h: N.le(1n,m),k: N.le(m,12n)) -> Month<Nat.is_le(m,2n),m>:
  match m:
    case 0n: Empty.absurd(Month<Nat.is_le(0n,2n),0n>,V.impossible(h))
    case 1n: JanFeb{{==},{==},{==},{==}}
    case 2n: JanFeb{{==},{==},{==},{==}}
    case 3n+ +r:
      +p = N.le_of_succ_le_succ(2n+r,11n,k)
      +q = N.le_of_succ_le_succ(1n+r,10n,p)
      +bound = N.le_of_succ_le_succ(r,9n,q)
      +sum = Equal.trans(Nat,Nat.add(r,3n),Nat.add(3n,r),3n+r,N.add_comm(r,3n),{==})
      MarchOn{{==},{==},sum,N.lt_of_le_of_lt(r,9n,10n,bound,{==})}

# Drop the comparison before checking the word arithmetic in each branch.
type Shift<-jf: Bool,-y: U32,-m: U32> is Data:
  Shift{year: {U32.to_nat(choose.year(jf,y)) == D.shifted(U32.to_nat(y),U32.to_nat(m)) : Nat},
    month: {U32.to_nat(choose.month(jf,m)) == V.model(U32.to_nat(m)) : Nat},
    order: {Nat.is_lt(V.model(U32.to_nat(m)),10n) == Bool.not(jf) : Bool}}

def shift.janfeb(+y: U32,+m: U32,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},+big: N.lt(10399n,cap),hy: N.le(U32.to_nat(y),9999n),hm: N.le(U32.to_nat(m),12n),
  fl: {Nat.is_le(U32.to_nat(m),2n) == True{} : Bool},ys: {D.mshift(U32.to_nat(m)) == 399n : Nat},
  ms: {V.model(U32.to_nat(m)) == Nat.add(U32.to_nat(m),9n) : Nat},order: {Nat.is_lt(V.model(U32.to_nat(m)),10n) == False{} : Bool}) ->
  Shift<Nat.is_le(U32.to_nat(m),2n),y,m>:
  +a = U32.to_nat(y)
  +b = U32.to_nat(m)
  +q = Nat.add(a,399n)
  +r = Nat.add(b,9n)
  +ey = W.add(y,399,a,399n,cap,ec,{==},{==},N.lt_of_le_of_lt(q,10399n,cap,D.shift.upper(a,399n,10399n,hy,{==},{==}),big))
  +em = W.add(m,9,b,9n,cap,ec,{==},{==},N.lt_of_le_of_lt(r,10399n,cap,
    N.le_trans(r,21n,10399n,N.add_le_add_right(b,12n,9n,hm),{==}),big))
  %Equal.sym(Bool,Nat.is_le(b,2n),True{},fl) : Shift<_,y,m>
  Shift{Equal.trans(Nat,U32.to_nat(U32.add(y,399)),q,D.shifted(a,b),ey,
    Equal.cong(Nat,Nat,v => Nat.add(a,v),399n,D.mshift(b),Equal.sym(Nat,D.mshift(b),399n,ys))),
    Equal.trans(Nat,U32.to_nat(U32.add(m,9)),r,V.model(b),em,Equal.sym(Nat,V.model(b),r,ms)),order}

def shift.march(+y: U32,+m: U32,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},big: N.lt(10399n,cap),hy: N.le(U32.to_nat(y),9999n),
  fl: {Nat.is_le(U32.to_nat(m),2n) == False{} : Bool},ys: {D.mshift(U32.to_nat(m)) == 400n : Nat},
  +ms: {Nat.add(V.model(U32.to_nat(m)),3n) == U32.to_nat(m) : Nat},order: {Nat.is_lt(V.model(U32.to_nat(m)),10n) == True{} : Bool}) ->
  Shift<Nat.is_le(U32.to_nat(m),2n),y,m>:
  +a = U32.to_nat(y)
  +b = U32.to_nat(m)
  +u = V.model(b)
  +q = Nat.add(a,400n)
  +ey = W.add(y,400,a,400n,cap,ec,{==},{==},N.lt_of_le_of_lt(q,10399n,cap,D.shift.upper(a,400n,10399n,hy,{==},{==}),big))
  +ep = Equal.sym(Nat,Nat.add(u,3n),b,ms)
  +em = W.sub(m,3,Nat.add(u,3n),3n,ep,{==},N.le_add_left(3n,u))
  %Equal.sym(Bool,Nat.is_le(b,2n),False{},fl) : Shift<_,y,m>
  Shift{Equal.trans(Nat,U32.to_nat(U32.add(y,400)),q,D.shifted(a,b),ey,
    Equal.cong(Nat,Nat,v => Nat.add(a,v),400n,D.mshift(b),Equal.sym(Nat,D.mshift(b),400n,ys))),
    Equal.trans(Nat,U32.to_nat(U32.sub(m,3)),Nat.sub(Nat.add(u,3n),3n),u,em,N.add_sub_cancel(u,3n)),order}

def shift.parts(+y: U32,+m: U32,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},+big: N.lt(10399n,cap),+hy: N.le(U32.to_nat(y),9999n),+hm: N.le(U32.to_nat(m),12n),
  h: Month<Nat.is_le(U32.to_nat(m),2n),U32.to_nat(m)>) -> Shift<Nat.is_le(U32.to_nat(m),2n),y,m>:
  match h:
    case JanFeb{flag,ys,ms,order}: shift.janfeb(y,m,cap,ec,big,hy,hm,flag,ys,ms,order)
    case MarchOn{flag,ys,ms,order}: shift.march(y,m,cap,ec,big,hy,flag,ys,ms,order)

def shift(+y: U32,+m: U32,+d: U32,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},big: N.lt(10399n,cap),h: D.Valid<y,m,d>) -> Shift<U32.is_le(m,2),y,m>:
  D.Valid{hy,lo,+hi,_,_,_} = h
  +n = U32.to_nat(m)
  %Equal.sym(Bool,U32.is_le(m,2),Nat.is_le(n,2n),W.le(m,2,n,2n,{==},{==})) : Shift<_,y,m>
  shift.parts(y,m,cap,ec,big,hy,hi,normalize(n,lo,hi))

def encode.flag(jf: Bool,+y: U32,+m: U32,+d: U32) -> {T.Date.to_z.go(jf,y,m,d) == T.Date.to_z.at(choose.year(jf,y),choose.month(jf,m),d) : U32}:
  match jf:
    case False{}: {==}
    case True{}: {==}
