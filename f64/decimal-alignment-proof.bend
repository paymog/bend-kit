import Base
import ./round-remainder-proof.bend as Round
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-quotient-word-proof.bend as Word
import ./decimal-restoring-proof.bend as Restore
import ./decimal-reader-ratio-proof.bend as Reader
import ./decimal-order-proof.bend as Canon
import ./decimal-sub-proof.bend as Sub
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def mul_lt_pow(+a: Nat,+b: Nat,+k: Nat,h: N.lt(a,b)) -> N.lt(Nat.mul(a,L.pow2(k)),Nat.mul(b,L.pow2(k))):
  +m = L.pow2(k)
  %N.add_zero(Nat.mul(a,m)) : N.lt(_,Nat.mul(b,m))
  Round.rem_lt(m,a,0n,b,h,Field.pow2_pos(k))

def scaled_interval(+value: Nat,+shifted: Nat,+at: Nat,+k: Nat,
    +e: {shifted == Nat.mul(value,L.pow2(k)) : Nat},lo: N.le(L.pow2(at),value),hi: N.lt(value,L.pow2(1n+at))) ->
    N.le(L.pow2(Nat.add(at,k)),shifted) & N.lt(shifted,L.pow2(1n+Nat.add(at,k))):
  +m = L.pow2(k)
  +x = L.pow2(Nat.add(at,k))
  +y = L.pow2(Nat.add(1n+at,k))
  ((%Equal.sym(Nat,x,Nat.mul(L.pow2(at),m),Field.pow2_add(at,k)) : N.le(_,shifted)
    %Equal.sym(Nat,shifted,Nat.mul(value,m),e) : N.le(Nat.mul(L.pow2(at),m),_)
    N.mul_le_mul_right(L.pow2(at),value,m,lo)),
   (%Equal.sym(Nat,y,Nat.mul(L.pow2(1n+at),m),Field.pow2_add(1n+at,k)) : N.lt(shifted,_)
    %Equal.sym(Nat,shifted,Nat.mul(value,m),e) : N.lt(_,Nat.mul(L.pow2(1n+at),m))
    mul_lt_pow(value,L.pow2(1n+at),k,hi)))

def two_more(+e: Nat,+k: Nat) -> {Nat.add(e,2n+k) == 2n+Nat.add(e,k) : Nat}:
  Equal.trans(Nat,Nat.add(e,2n+k),1n+Nat.add(e,1n+k),2n+Nat.add(e,k),N.add_succ(e,1n+k),
    Equal.cong(Nat,Nat,n => 1n+n,Nat.add(e,1n+k),1n+Nat.add(e,k),N.add_succ(e,k)))

# A numerator whose leading bit is k+1 places above the denominator's has quotient in [2^k, 2^(k+2)).
def aligned_interval(+num: Nat,+den: Nat,+e: Nat,+k: Nat,
    lo_n: N.le(L.pow2(1n+Nat.add(e,k)),num),hi_n: N.lt(num,L.pow2(2n+Nat.add(e,k))),
    lo_d: N.le(L.pow2(e),den),hi_d: N.lt(den,L.pow2(1n+e))) ->
    N.le(Nat.mul(den,L.pow2(k)),num) & N.lt(num,Nat.mul(den,L.pow2(2n+k))):
  +p = Nat.mul(den,L.pow2(k))
  +s = L.pow2(Nat.add(1n+e,k))
  +b = L.pow2(Nat.add(e,2n+k))
  +q = Nat.mul(den,L.pow2(2n+k))
  +low : N.le(p,s) =
    (%Equal.sym(Nat,s,Nat.mul(L.pow2(1n+e),L.pow2(k)),Field.pow2_add(1n+e,k)) : N.le(p,_);
     N.mul_le_mul_right(den,L.pow2(1n+e),L.pow2(k),N.le_of_lt(den,L.pow2(1n+e),hi_d)))
  +high : N.le(b,q) =
    (%Equal.sym(Nat,b,Nat.mul(L.pow2(e),L.pow2(2n+k)),Field.pow2_add(e,2n+k)) : N.le(_,q);
     N.mul_le_mul_right(L.pow2(e),den,L.pow2(2n+k),lo_d))
  (N.le_trans(p,s,num,low,lo_n),
    N.lt_of_lt_of_le(num,b,q,(%Equal.sym(Nat,Nat.add(e,2n+k),2n+Nat.add(e,k),two_more(e,k)) : N.lt(num,L.pow2(_)); hi_n),high))

def lower_quotient(short: Bool,+q: Nat,+r: Nat,+n: Nat,+d: Nat,+lo: Nat,e: {Nat.is_lt(q,lo) == short : Bool},
    band: N.le(Nat.mul(lo,d),n),fit: N.lt(r,d),balance: {Nat.add(Nat.mul(q,d),r) == n : Nat}) -> N.le(lo,q):
  match short:
    case False{}: N.le_of_not_lt(q,lo,e)
    case True{}:
      +below = Round.rem_lt(d,q,r,lo,e,fit)
      +bad : N.lt(n,Nat.mul(lo,d)) = (%balance : N.lt(_,Nat.mul(lo,d)); below)
      Empty.absurd(N.le(lo,q),N.lt_irrefl(n)(N.lt_of_lt_of_le(n,Nat.mul(lo,d),n,bad,band)))

def upper_quotient(+q: Nat,+r: Nat,+n: Nat,+d: Nat,+hi: Nat,
    band: N.lt(n,Nat.mul(hi,d)),balance: {Nat.add(Nat.mul(q,d),r) == n : Nat}) -> N.lt(q,hi):
  +p = Nat.mul(q,d)
  +less : N.le(p,n) = (%balance : N.le(p,_); N.le_add_right(p,r))
  N.lt_of_mul_lt_mul_right(q,hi,d,N.lt_of_le_of_lt(p,n,Nat.mul(hi,d),less,band))

def scaled_lower(+v: Nat,+d: Nat,+f: Nat,+k: Nat,h: N.le(Nat.mul(d,L.pow2(k)),v)) ->
    N.le(Nat.mul(Nat.mul(d,L.pow2(f)),L.pow2(k)),Nat.mul(L.pow2(f),v)):
  +s = L.pow2(f)
  +w = L.pow2(k)
  %Big.product_order(d,w,s) : N.le(_,Nat.mul(s,v))
  %N.mul_comm(v,s) : N.le(Nat.mul(Nat.mul(d,w),s),_)
  N.mul_le_mul_right(Nat.mul(d,w),v,s,h)

def scaled_upper(+v: Nat,+d: Nat,+f: Nat,+k: Nat,h: N.lt(v,Nat.mul(d,L.pow2(k)))) ->
    N.lt(Nat.mul(L.pow2(f),v),Nat.mul(Nat.mul(d,L.pow2(f)),L.pow2(k))):
  +s = L.pow2(f)
  +w = L.pow2(k)
  %Big.product_order(d,w,s) : N.lt(Nat.mul(s,v),_)
  %N.mul_comm(v,s) : N.lt(_,Nat.mul(Nat.mul(d,w),s))
  mul_lt_pow(v,Nat.mul(d,w),f,h)

def Width(+wb: Nat,+k: Nat,out: F.W4 & Bool) -> Type:
  (+q,s) = out
  N.le(L.pow2(k),Word.rank(q,wb)) & N.lt(Word.rank(q,wb),L.pow2(2n+k))

type Quotient<-wb: Nat,-k: Nat,-target: Nat,-den: Nat,-q: F.W4,-sticky: Bool> is Type:
  Quotient{low: N.le(L.pow2(k),Word.rank(q,wb)),high: N.lt(Word.rank(q,wb),L.pow2(2n+k)),
    r: Nat,balance: {Nat.add(Nat.mul(Word.rank(q,wb),den),r) == target : Nat},
    fit: N.lt(r,den),loss: {sticky == Nat.is_lt(0n,r) : Bool}}

def Division(+wb: Nat,+f: Nat,+k: Nat,+n: Nat,+d: Nat,out: F.W4 & Bool) -> Type:
  (q,sticky) = out
  Quotient<wb,k,Nat.mul(L.pow2(f),n),Nat.mul(d,L.pow2(f)),q,sticky>

def save_remainder(+wb: Nat,+f: Nat,+k: Nat,+n: Nat,+d: Nat,out: F.W4 & Bool,
    low: N.le(Nat.mul(L.pow2(k),Nat.mul(d,L.pow2(f))),Nat.mul(L.pow2(f),n)),
    high: N.lt(Nat.mul(L.pow2(f),n),Nat.mul(L.pow2(2n+k),Nat.mul(d,L.pow2(f)))),
    result: Restore.Restored(wb,Nat.mul(L.pow2(f),n),Nat.mul(d,L.pow2(f)),out)) -> Division(wb,f,k,n,d,out):
  (+q,+sticky) = out
  (+r,(+balance,+fit,loss)) = result
  +v = Word.rank(q,wb)
  +target = Nat.mul(L.pow2(f),n)
  +den = Nat.mul(d,L.pow2(f))
  Quotient{lower_quotient(Nat.is_lt(v,L.pow2(k)),v,r,target,den,L.pow2(k),{==},low,fit,balance),
    upper_quotient(v,r,target,den,L.pow2(2n+k),high,balance),r,balance,fit,loss}

def quotient_interval(+wb: Nat,+f: Nat,+k: Nat,+n: Nat,+d: Nat,out: F.W4 & Bool,
    limits: N.le(Nat.mul(d,L.pow2(k)),n) & N.lt(n,Nat.mul(d,L.pow2(2n+k))),
    result: Restore.Restored(wb,Nat.mul(L.pow2(f),n),Nat.mul(d,L.pow2(f)),out)) -> Division(wb,f,k,n,d,out):
  (lo,hi) = limits
  +v = Nat.mul(L.pow2(f),n)
  +den = Nat.mul(d,L.pow2(f))
  save_remainder(wb,f,k,n,d,out,
    (%Equal.sym(Nat,Nat.mul(L.pow2(k),den),Nat.mul(den,L.pow2(k)),N.mul_comm(L.pow2(k),den)) : N.le(_,v); scaled_lower(n,d,f,k,lo)),
    (%Equal.sym(Nat,Nat.mul(L.pow2(2n+k),den),Nat.mul(den,L.pow2(2n+k)),N.mul_comm(L.pow2(2n+k),den)) : N.lt(v,_); scaled_upper(n,d,f,2n+k,hi)),
    result)

def reader_window(+u: List<&2,U32>,+v: List<&2,U32>,+base: Nat,+wb: Nat,+half: Nat,+k: Nat,radix: Sub.Radix<base,wb>,
    word: {L.pow2(32n) == wb : Nat},half_word: {L.pow2(31n) == half : Nat},radix_word: {L.pow2(16n) == base : Nat},
    square: {wb == Nat.mul(base,base) : Nat},pos: N.lt(0n,base),k_fit: N.lt(2n+k,68n),
    low: N.le(Nat.mul(Big.value(base,v),L.pow2(k)),Big.value(base,u)),
    +high: N.lt(Big.value(base,u),Nat.mul(Big.value(base,v),L.pow2(2n+k))),
    cu: Canon.canonical(u,base),cv: Canon.canonical(v,base),vl: Big.limbs(v,base)) ->
    Division(wb,68n,k,Big.value(base,u),Big.value(base,v),F.Div.go(68n,F.Big.shl(v,67),u,F.W4{0,0,0,0})):
  +n = Big.value(base,u)
  +d = Big.value(base,v)
  +a = Nat.mul(d,L.pow2(2n+k))
  +cap = Nat.mul(d,L.pow2(68n))
  +pow_fit = N.le_of_lt(L.pow2(2n+k),L.pow2(68n),Field.pow2_lt(2n+k,68n,k_fit))
  +fits = N.lt_of_lt_of_le(n,a,cap,high,N.mul_le_mul_left(L.pow2(2n+k),L.pow2(68n),d,pow_fit))
  quotient_interval(wb,68n,k,n,d,F.Div.go(68n,F.Big.shl(v,67),u,F.W4{0,0,0,0}),(low,high),
    Reader.denominator(v,u,base,wb,half,radix,word,half_word,radix_word,square,pos,fits,cu,cv,vl))
