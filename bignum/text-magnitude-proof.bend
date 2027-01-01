import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./text-digits-proof.bend as D
import ./text-d4-proof.bend as D4
import ./text-top-proof.bend as Top
import ./text-top-group-proof.bend as Group
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def decoded(raw: Bool & M.Limbs) -> Bool & M.Limbs:
  (ok,ds) = raw
  (ok,B.Mag.group(ds))

def chars(+s: String,+ds: M.Limbs) -> Bool & M.Limbs:
  decoded(B.Mag.digits(s,True{},ds))

def append1(+lo: M.Limbs,+x: U32,+tail: M.Limbs) ->
  {List.append(&2,U32,List.append(&2,U32,lo,x <> Nil{}),tail) == List.append(&2,U32,lo,x <> tail) : M.Limbs}:
  match lo:
    case Nil{}: {==}
    case +y <> +ys:
      Equal.cong(M.Limbs,M.Limbs,t => y <> t,List.append(&2,U32,List.append(&2,U32,ys,x <> Nil{}),tail),List.append(&2,U32,ys,x <> tail),append1(ys,x,tail))

def suffix(+s: String,+lo: M.Limbs) -> Type:
  @ds:M.Limbs -> {chars(s,ds) == (True{},List.append(&2,U32,lo,B.Mag.group(ds))) : Bool & M.Limbs}

def ended(ds: M.Limbs) -> {chars("",ds) == (True{},B.Mag.group(ds)) : Bool & M.Limbs}:
  {==}

def read.more(+s: String,+lo: M.Limbs,+x: U32,+ds: M.Limbs,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},
  lim: N.le(58n,cap),h: N.lt(U32.to_nat(x),10000n),room: N.lt(U32.to_nat(x),cap),rest: suffix(s,lo)) ->
  {chars(B.Mag.d4(x,s),ds) == (True{},List.append(&2,U32,List.append(&2,U32,lo,x <> Nil{}),B.Mag.group(ds))) : Bool & M.Limbs}:
  +t = D.collect(D4.unpack(x),ds)
  a = chars(B.Mag.d4(x,s),ds)
  b = chars(s,t)
  c : Bool & M.Limbs = (True{},List.append(&2,U32,lo,B.Mag.group(t)))
  d : Bool & M.Limbs = (True{},List.append(&2,U32,lo,x <> B.Mag.group(ds)))
  out : Bool & M.Limbs = (True{},List.append(&2,U32,List.append(&2,U32,lo,x <> Nil{}),B.Mag.group(ds)))
  Equal.trans(Bool & M.Limbs,a,b,out,
    Equal.cong(Bool & M.Limbs,Bool & M.Limbs,decoded,B.Mag.digits(B.Mag.d4(x,s),True{},ds),B.Mag.digits(s,True{},t),D4.scan(x,s,ds,cap,ec,lim,h)),
    Equal.trans(Bool & M.Limbs,b,c,out,rest(t),
      Equal.trans(Bool & M.Limbs,c,d,out,
        Equal.cong(M.Limbs,Bool & M.Limbs,w => (True{},List.append(&2,U32,lo,w)),B.Mag.group(t),x <> B.Mag.group(ds),D4.group(x,ds,cap,ec,room)),
        Equal.cong(M.Limbs,Bool & M.Limbs,w => (True{},w),List.append(&2,U32,lo,x <> B.Mag.group(ds)),
          List.append(&2,U32,List.append(&2,U32,lo,x <> Nil{}),B.Mag.group(ds)),
          Equal.sym(M.Limbs,List.append(&2,U32,List.append(&2,U32,lo,x <> Nil{}),B.Mag.group(ds)),List.append(&2,U32,lo,x <> B.Mag.group(ds)),append1(lo,x,B.Mag.group(ds)))))))

def show.top(+s: String,+lo: M.Limbs,+x: U32,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),
  +h: N.lt(U32.to_nat(x),10000n),room: N.lt(U32.to_nat(x),cap),+nz: N.lt(0n,U32.to_nat(x)),rest: suffix(s,lo)) ->
  {chars(U32.show(x) ++ s,Nil{}) == (True{},List.append(&2,U32,lo,x <> Nil{})) : Bool & M.Limbs}:
  +t = Top.low(4n,x,Nil{})
  a = chars(U32.show(x) ++ s,Nil{})
  b = chars(s,t)
  c : Bool & M.Limbs = (True{},List.append(&2,U32,lo,B.Mag.group(t)))
  out : Bool & M.Limbs = (True{},List.append(&2,U32,lo,x <> Nil{}))
  Equal.trans(Bool & M.Limbs,a,b,out,
    Equal.cong(Bool & M.Limbs,Bool & M.Limbs,decoded,B.Mag.digits(U32.show(x) ++ s,True{},Nil{}),B.Mag.digits(s,True{},t),Top.shown(x,s,Nil{},cap,ec,lim,h,nz)),
    Equal.trans(Bool & M.Limbs,b,c,out,rest(t),Equal.cong(M.Limbs,Bool & M.Limbs,w => (True{},List.append(&2,U32,lo,w)),
      B.Mag.group(t),x <> Nil{},Group.top.low.group(x,cap,ec,room,h,nz))))

def parse(+xs: M.Limbs,+s: String,+lo: M.Limbs,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},+lim: N.le(58n,cap),
  +size: N.le(10000n,cap),dx: M.digits(10000,xs),tx: M.top.ok(xs),rest: suffix(s,lo)) ->
  {chars(B.Mag.show(xs,s),Nil{}) == (True{},List.append(&2,U32,lo,xs)) : Bool & M.Limbs}:
  match xs:
    case Nil{}: rest(Nil{})
    case +x <> Nil{}:
      (+h,_) = dx
      %Top.render(U32.is_zero(x),x,s) : {chars(_,Nil{}) == (True{},List.append(&2,U32,lo,x <> Nil{})) : Bool & M.Limbs}
      show.top(s,lo,x,cap,ec,lim,h,N.lt_of_lt_of_le(U32.to_nat(x),10000n,cap,h,size),tx,rest)
    case +x <> +y <> +t:
      (+h,ds) = dx
      +more = B.Mag.d4(x,s)
      +prefix = List.append(&2,U32,lo,x <> Nil{})
      +tail : M.Limbs = y <> t
      +room = N.lt_of_lt_of_le(U32.to_nat(x),10000n,cap,h,size)
      +rel = append1(lo,x,tail)
      Equal.trans(Bool & M.Limbs,chars(B.Mag.show(tail,more),Nil{}),(True{},List.append(&2,U32,prefix,tail)),(True{},List.append(&2,U32,lo,x <> tail)),
        parse(tail,more,prefix,cap,ec,lim,size,ds,tx,acc => read.more(s,lo,x,acc,cap,ec,lim,h,room,rest)),
        Equal.cong(M.Limbs,Bool & M.Limbs,w => (True{},w),List.append(&2,U32,prefix,tail),List.append(&2,U32,lo,x <> tail),rel))

def parsed(+xs: M.Limbs,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),size: N.le(10000n,cap),dx: M.digits(10000,xs),tx: M.top.ok(xs)) ->
  {chars(B.Mag.show(xs,""),Nil{}) == (True{},xs) : Bool & M.Limbs}:
  parse(xs,"",Nil{},cap,ec,lim,size,dx,tx,ended)
