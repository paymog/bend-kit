import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-kara-proof.bend as K
import ./mul-limb-proof.bend as P
import ./mul-split-proof.bend as Split
import ./order-proof.bend as O
import ./div-prefix-proof.bend as Prefix
import ./div-top-proof.bend as Top
import ./div-length-proof.bend as Length
import ./div-step-proof.bend as Step
import ./div-window-proof.bend as W
import ./div-unscale-proof.bend as U
import ./div-scale-proof.bend as Scale
import ./div-factor-word-proof.bend as FW
import ./div-normal-factor-proof.bend as Factor
import ./add-limbs-proof.bend as A
import ./sub-model-proof.bend as Sub
import bend-mathlib@0.8.0.0/nat.bend as N

def rotate(+a: Nat,+p: Nat,+f: Nat) -> {Nat.mul(Nat.mul(a,p),f) == Nat.mul(Nat.mul(a,f),p) : Nat}:
  +ap = Nat.mul(a,p)
  +af = Nat.mul(a,f)
  +pf = Nat.mul(p,f)
  +fp = Nat.mul(f,p)
  Equal.trans(Nat,Nat.mul(ap,f),Nat.mul(a,pf),Nat.mul(af,p),N.mul_assoc(a,p,f),
    Equal.trans(Nat,Nat.mul(a,pf),Nat.mul(a,fp),Nat.mul(af,p),Equal.cong(Nat,Nat,t => Nat.mul(a,t),pf,fp,N.mul_comm(p,f)),
      Equal.sym(Nat,Nat.mul(af,p),Nat.mul(a,fp),N.mul_assoc(a,f,p))))

def low(+p: Nat,+x: Nat,+q: Nat,w: W.Quotient<p,x,q>) -> N.le(Nat.mul(q,p),x):
  W.Quotient{lo,_} = w
  lo

def move.top(+p: Nat,+x: Nat,+a: Nat,+b: Nat,e: {a == b : Nat},w: W.Quotient<p,x,a>) -> W.Quotient<p,x,b>:
  %e : W.Quotient<p,x,_>
  w

def prefix(+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+xs: M.Limbs,+k: Nat,e: {B.Mag.len(xs) == 1n+k : Nat},
  pr: N.lt(0n,r),ds: M.digits(10000,xs)) -> W.Quotient<Split.place(r,k),M.value(r,xs),U32.to_nat(B.Mag.top(xs))>:
  +p = Split.place(r,k)
  +x = M.value(r,xs)
  +q = M.value(r,List.drop(&2,U32,xs,k))
  move.top(p,x,q,U32.to_nat(B.Mag.top(xs)),Top.leading(r,k,xs,e),Prefix.prefix(10000,r,k,xs,Step.radix(r,cap,env),pr,ds))

type Band<-r: Nat,-p: Nat,-x: Nat,-head: Nat> is Data:
  Band{head_floor: N.le(Nat.mul(head,p),x), upper: N.lt(x,Nat.mul(r,p))}

def scale.band(+r: Nat,+p: Nat,+b: Nat,+v: Nat,+f: Nat,+y: Nat,
  +w: W.Quotient<p,b,v>,pf: N.lt(0n,f),cap: N.le(Nat.mul(1n+v,f),r),+e: {y == Nat.mul(b,f) : Nat}) ->
  Band<r,p,y,Nat.mul(v,f)>:
  +start = Nat.mul(Nat.mul(v,p),f)
  +floor = Nat.mul(Nat.mul(v,f),p)
  +bf = Nat.mul(b,f)
  +edge = Nat.mul(Nat.mul(1n+v,p),f)
  +edge2 = Nat.mul(Nat.mul(1n+v,f),p)
  +out = Nat.mul(r,p)
  +le = N.mul_le_mul_right(Nat.mul(v,p),b,f,low(p,b,v,w))
  +left = A.le.rewrite(start,floor,y,rotate(v,p,f),Sub.le.right(start,bf,y,Equal.sym(Nat,y,bf,e),le))
  +strict = U.strict.mul(b,Nat.mul(1n+v,p),f,Factor.upper(p,b,v,w),pf)
  +mid = Scale.lt.right(bf,edge,edge2,rotate(1n+v,p,f),strict)
  +all = N.lt_of_lt_of_le(bf,edge2,out,mid,N.mul_le_mul_right(Nat.mul(1n+v,f),r,p,cap))
  Band{left,(%Equal.sym(Nat,y,bf,e) : N.lt(_,out); all)}

def band.bottom(+p: Nat,+x: Nat,+h: Nat,ph: N.lt(0n,h),lo: N.le(Nat.mul(h,p),x)) -> N.le(p,x):
  +hp = Nat.mul(h,p)
  +le : N.le(p,hp) = (%N.one_mul(p) : N.le(_,hp); N.mul_le_mul_right(1n,h,p,N.succ_le_of_lt(0n,h,ph)))
  N.le_trans(p,hp,x,le,lo)

def finish(+r: Nat,+cap: Nat,+k: Nat,+env: K.Settings<r,cap>,+h: Nat,+xs: M.Limbs,
  +pr: N.lt(0n,r),+d: M.digits(10000,xs),+t: M.top.ok(xs),
  half: N.le(r,Nat.mul(2n,h)),lo: N.le(Nat.mul(h,Split.place(r,k)),M.value(r,xs)),
  hi: N.lt(M.value(r,xs),Split.place(r,1n+k)),lb: N.le(Split.place(r,k),M.value(r,xs)),+px: N.lt(0n,M.value(r,xs))) ->
  Step.Divisor<r,k,xs>:
  match xs:
    case Nil{}: Empty.absurd(Step.Divisor<r,k,Nil{}>,N.lt_zero(0n)(px))
    case +a <> +as:
      +j = B.Mag.len(as)
      +row : M.Limbs = a <> as
      +top = B.Mag.top(row)
      +v = U32.to_nat(top)
      +p = Split.place(r,k)
      +x = M.value(r,row)
      +radix = Step.radix(r,cap,env)
      +pos = K.positive(r,cap,env)
      +n_eq = Length.same.from.bounds(r,k,j,x,pr,lb,hi,Length.lower(r,j,row,{==},t),Length.upper(10000,r,row,radix,pr,d))
      +out_eq = Equal.cong(Nat,Nat,n => 1n+n,j,k,Equal.sym(Nat,k,j,n_eq))
      +win = prefix(r,cap,env,row,k,out_eq,pr,d)
      +strict = N.lt_of_le_of_lt(Nat.mul(h,p),x,Nat.mul(1n+v,p),lo,Factor.upper(p,x,v,win))
      +v_ge = N.le_of_lt_succ(h,v,N.lt_of_mul_lt_mul_right(h,1n+v,p,strict))
      Step.Divisor{out_eq,d,t,px,Length.nonempty.top(as,a,t),O.digit(10000,r,top,radix,Length.top.valid(10000,row,pos,d)),
        N.le_trans(r,Nat.mul(2n,h),Nat.mul(2n,v),half,N.mul_le_mul_left(h,v,2n,v_ge))}

def scaled.cert(+r: Nat,+cap: Nat,+k: Nat,+env: K.Settings<r,cap>,+h: Nat,+xs: M.Limbs,
  +pr: N.lt(0n,r),ph: N.lt(0n,h),half: N.le(r,Nat.mul(2n,h)),+d: M.digits(10000,xs),+t: M.top.ok(xs),
  band: Band<r,Split.place(r,k),M.value(r,xs),h>) -> Step.Divisor<r,k,xs>:
  Band{+lo,+hi} = band
  +p = Split.place(r,k)
  +lb = band.bottom(p,M.value(r,xs),h,ph,lo)
  +px = N.lt_of_lt_of_le(0n,p,M.value(r,xs),Prefix.positive(r,k,pr),lb)
  finish(r,cap,k,env,h,xs,pr,d,t,half,lo,hi,lb,px)

def value(+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+xs: M.Limbs,+f: U32,h: N.lt(0n,r),
  fm: N.lt(U32.to_nat(f),r),d: M.digits(10000,xs)) -> P.Eval<r,B.Mag.mul1(xs,f,0),Nat.mul(M.value(r,xs),U32.to_nat(f))>:
  +m = Nat.mul(M.value(r,xs),U32.to_nat(f))
  %N.add_zero(m) : P.Eval<r,B.Mag.mul1(xs,f,0),_>
  Scale.eval(r,cap,env,xs,f,0,fm,h,d)

def divisor(+r: Nat,+cap: Nat,+half: Nat,+env: K.Settings<r,cap>,+xs: M.Limbs,+k: Nat,
  +eq: {B.Mag.len(xs) == 1n+k : Nat},even: {r == Nat.mul(2n,half) : Nat},
  +pr: N.lt(0n,r),+d: M.digits(10000,xs),+t: M.top.ok(xs),factor: FW.FactorInfo<r,U32.to_nat(B.Mag.top(xs)),U32.to_nat(FW.word(xs))>) ->
  Step.Divisor<r,k,B.Mag.mul1(xs,FW.word(xs),0)>:
  FW.FactorInfo{+ef,+pf,+hf} = factor
  +f = FW.word(xs)
  +f0 = U32.to_nat(f)
  +vt = B.Mag.top(xs)
  +v = U32.to_nat(vt)
  +p = Split.place(r,k)
  +b = M.value(r,xs)
  +out = B.Mag.mul1(xs,f,0)
  +y = M.value(r,out)
  +h = Nat.mul(v,f0)
  +d0 : Nat = 1n+v
  +model = Nat.div(r,d0)
  +eq_cap = Equal.trans(Nat,Nat.mul(model,d0),Nat.mul(f0,d0),Nat.mul(d0,f0),
    Equal.cong(Nat,Nat,n => Nat.mul(n,d0),model,f0,Equal.sym(Nat,f0,model,ef)),N.mul_comm(f0,d0))
  +factor_cap = A.le.rewrite(Nat.mul(model,d0),Nat.mul(d0,f0),r,eq_cap,N.div_mul_le_self(r,d0))
  +hv = Length.top.nonzero(xs,k,eq,t)
  +vt_room = O.digit(10000,r,vt,Step.radix(r,cap,env),Length.top.valid(10000,xs,K.positive(r,cap,env),d))
  +ev : P.Eval<r,out,Nat.mul(b,f0)> = value(r,cap,env,xs,f,pr,hf,d)
  +twice_h = Equal.trans(Nat,Nat.mul(model,v),Nat.mul(f0,v),h,
    Equal.cong(Nat,Nat,n => Nat.mul(n,v),model,f0,Equal.sym(Nat,f0,model,ef)),N.mul_comm(f0,v))
  +hhalf = Sub.le.right(r,Nat.mul(2n,Nat.mul(model,v)),Nat.mul(2n,h),Equal.cong(Nat,Nat,n => Nat.mul(2n,n),Nat.mul(model,v),h,twice_h),
    Factor.factor.half(r,half,v,even,vt_room,hv))
  +band : Band<r,p,y,h> = scale.band(r,p,b,v,f0,y,prefix(r,cap,env,xs,k,eq,pr,d),pf,factor_cap,K.value(r,out,Nat.mul(b,f0),ev))
  scaled.cert(r,cap,k,env,h,out,pr,Prefix.product.pos(v,f0,hv,pf),hhalf,K.digits(r,out,Nat.mul(b,f0),ev),
    Scale.mul.top(r,cap,env,xs,f,0,pr,hf,pf,pr,d,t),band)
