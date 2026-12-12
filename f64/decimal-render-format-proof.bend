import Base
import ./f64.bend as F
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-fix-proof.bend as Fix
import ./decimal-positive-cut-proof.bend as Cut
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-render-biased-proof.bend as Bias
import ./decimal-render-coefficient-proof.bend as Coeff
import ./decimal-render-entry-proof.bend as Entry
import ./decimal-render-fixed-proof.bend as Fixed
import ./decimal-render-scan-proof.bend as Scan
import ./decimal-render-shape-proof.bend as Shape
import ./decimal-render-scanner-width-proof.bend as Width
import ./decimal-fast-order-proof.bend as WordOrder
import ./trunc-proof.bend as Trunc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def SignedLedger(+sgn: Bool,+k: U32,+ds: List<&2,U32>) -> Type:
  +e = Scan.magnitude(k)
  +y = U32.to_nat(e)
  +f = Shape.len(ds)
  Shape.Ledger(0n,Bias.prefix(sgn,e),Bool.pick(Nat,sgn,Nat.add(f,y),f),1n+f,U32.to_nat(k)) & N.le(y,714n)

def negative_rank(+a: Nat,+b: Nat,+x: Nat,+n: Nat,ledger: {Nat.add(a,401n) == Nat.add(b,x) : Nat},
    plus: {a == 0n : Nat},minus: {b == n : Nat}) -> {Nat.add(n,x) == 401n : Nat}:
  +p = Nat.add(n,x)
  +q = Nat.add(b,x)
  +r = Nat.add(a,401n)
  Equal.trans(Nat,p,q,401n,Equal.cong(Nat,Nat,j => Nat.add(j,x),n,b,Equal.sym(Nat,b,n,minus)),
    Equal.trans(Nat,q,r,401n,Equal.sym(Nat,r,q,ledger),Equal.cong(Nat,Nat,j => Nat.add(j,401n),a,0n,plus)))

def positive_rank(+a: Nat,+b: Nat,+x: Nat,+n: Nat,ledger: {Nat.add(a,401n) == Nat.add(b,x) : Nat},
    plus: {a == n : Nat},minus: {b == 0n : Nat}) -> {Nat.add(n,401n) == x : Nat}:
  +p = Nat.add(n,401n)
  +q = Nat.add(a,401n)
  +r = Nat.add(b,x)
  Equal.trans(Nat,p,q,x,Equal.cong(Nat,Nat,j => Nat.add(j,401n),n,a,Equal.sym(Nat,a,n,plus)),
    Equal.trans(Nat,q,r,x,ledger,Equal.cong(Nat,Nat,j => Nat.add(j,x),b,0n,minus)))

def signed_ledger(neg: Bool,+k: U32,+ds: List<&2,U32>,high: N.le(U32.to_nat(k),714n),off: Offset.Offset<k,401,Bool.not(neg)>) -> SignedLedger(neg,k,ds):
  match neg:
    case True{}:
      Offset.Offset{split,dp,dn} = off
      +a = Offset.plus(k,401)
      +b = Offset.minus(k,401)
      +x = U32.to_nat(k)
      +n = U32.to_nat(Scan.magnitude(k))
      +f = Shape.len(ds)
      +rank = negative_rank(a,b,x,n,split,dp,dn)
      (Shape.sci_neg(n,f,x,rank),N.le_trans(n,Nat.add(n,x),714n,N.le_add_right(n,x),Fixed.le_at(Nat.add(n,x),401n,714n,rank,{==})))
    case False{}:
      Offset.Offset{split,dp,dn} = off
      +a = Offset.plus(k,401)
      +b = Offset.minus(k,401)
      +x = U32.to_nat(k)
      +n = U32.to_nat(Scan.magnitude(k))
      +f = Shape.len(ds)
      +rank = positive_rank(a,b,x,n,split,dp,dn)
      (Shape.sci_pos(n,f,x,rank),N.le_trans(n,Nat.add(n,401n),714n,N.le_add_right(n,401n),Fixed.le_at(Nat.add(n,401n),x,714n,rank,high)))

def offset(+k: U32) -> Offset.Offset<k,401,Bool.not(U32.is_lt(k,401))>:
  %Offset.not_ge(U32.cmp(k,401)) : Offset.Offset<k,401,_>
  Offset.exact(k,401)

def science_at(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+d: U32,+ds: List<&2,U32>,+k: U32,+p: Nat,+q: Nat,
    +word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),+radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    +len: N.le(Shape.len(d <> ds),20n),power: {Nat.add(q,400n) == Nat.add(p,U32.to_nat(k)) : Nat},
    wit: SignedLedger(U32.is_lt(k,401),k,ds),valid: Replay.digits(d <> ds) & Replay.digits(d <> ds) & Replay.digits(d <> ds)) ->
    Entry.Entry<base,sign,F.Sh.sci(F.Sh.chars(d <> ds),k),d <> ds,p,q>:
  (layout,+e_fit) = wit
  ((a,tail),(b0,rest),counted) = valid
  +whole : List<&2,U32> = d <> Nil{}
  +digits : List<&2,U32> = d <> ds
  +m = Scan.magnitude(k)
  +e = U32.to_nat(m)
  +f = Shape.len(ds)
  +limit = N.le_trans(1n+f,20n,2099n,len,{==})
  +f_fit = N.le_trans(f,1n+f,20n,N.le_add_left(f,1n),len)
  +fit = N.le_trans(Nat.add(f,e),734n,2099n,N.add_le_add(f,e,20n,714n,f_fit,e_fit),{==})
  +fuel = N.lt_of_lt_of_le(e,Nat.pow(10n,3n),Nat.pow(10n,10n),N.lt_of_le_of_lt(e,714n,1000n,e_fit,{==}),Cut.power_mono(3n,10n,10n,{==},{==}))
  +e_room : N.lt(e,U32.to_nat(999999)) = N.lt_of_le_of_lt(e,714n,U32.to_nat(999999),e_fit,
    Equal.sym(Bool,U32.is_lt(714,999999),Nat.is_lt(714n,U32.to_nat(999999)),L.u32_is_lt_nat(714,999999)))
  +text = F.Sh.sci(F.Sh.chars(digits),k)
  Entry.replay(base,cap,b,sign,text,U32.is_lt(k,401),m,digits,0n,p,q,U32.to_nat(k),whole,ds,word,bias,{==},fit,limit,power,layout,
    Fixed.zero_scale(base,Scan.frac_acc(whole,ds),digits,Coeff.replay(base,cap,radix,ten,whole,ds,(a,Unit{}),tail)),
    eq => Width.science(base,cap,d,ds,word,len,eq,counted),
    Scan.scientific_exact(sign,d,ds,k,cap,word,ascii,b0,rest,fuel,e_room))

def copy_three(+ds: List<&2,U32>,two: Replay.digits(ds) & Replay.digits(ds)) -> Replay.digits(ds) & Replay.digits(ds) & Replay.digits(ds):
  (left,right) = two
  (left,Fixed.copy(ds,right))

def false_second(lo: Bool,+hi: Bool,flag: {Bool.or(lo,hi) == False{} : Bool}) -> {hi == False{} : Bool}:
  match lo:
    case False{}: flag
    case True{}: Empty.absurd({hi == False{} : Bool},Trunc.false_true(Equal.sym(Bool,True{},False{},flag)))

def fixed_limit(+k: U32,flag: {Bool.or(U32.is_lt(k,397),U32.is_ge(k,417)) == False{} : Bool}) -> N.le(U32.to_nat(k),416n):
  +p = U32.to_nat(k)
  +closed = Equal.trans(Bool,Nat.is_le(417n,p),U32.is_ge(k,417),False{},
    Equal.sym(Bool,U32.is_ge(k,417),Nat.is_le(417n,p),WordOrder.natural_ge(k,417)),false_second(U32.is_lt(k,397),U32.is_ge(k,417),flag))
  N.le_of_lt_succ(p,416n,N.lt_of_not_le(417n,p,closed))

def renderer(sci: Bool,+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+d: U32,+ds: List<&2,U32>,+k: U32,+p: Nat,+q: Nat,
    word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),+radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    len: N.le(Shape.len(d <> ds),20n),hi: N.le(U32.to_nat(k),714n),power: {Nat.add(q,400n) == Nat.add(p,U32.to_nat(k)) : Nat},
    range: {Bool.or(U32.is_lt(k,397),U32.is_ge(k,417)) == sci : Bool},valid: Replay.digits(d <> ds)) ->
    Entry.Entry<base,sign,F.Sh.show.if(sci,F.Sh.chars(d <> ds),k),d <> ds,p,q>:
  match sci:
    case True{}:
      science_at(base,cap,b,sign,d,ds,k,p,q,word,bias,ascii,radix,ten,len,power,signed_ledger(U32.is_lt(k,401),k,ds,hi,offset(k)),copy_three(d <> ds,Fixed.copy(d <> ds,valid)))
    case False{}:
      Fixed.fixed(U32.is_gt(k,400),base,cap,b,sign,d,ds,k,p,q,word,bias,ascii,radix,ten,len,fixed_limit(k,range),{==},power,valid)
