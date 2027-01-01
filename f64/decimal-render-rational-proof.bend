import Base
import ./f64.bend as F
import ./decimal-generator-proof.bend as Gen
import ./decimal-order-proof.bend as Canon
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-read-proof.bend as Read
import ./decimal-render-balance-proof.bend as Balance
import ./decimal-render-biased-proof.bend as Bias
import ./decimal-render-coefficient-proof.bend as Coeff
import ./decimal-render-count-proof.bend as Count
import bend-mathlib@0.8.0.0/nat.bend as N

def sum_at(+j: Nat,+a: Nat,+len: Nat,+bias: Nat) ->
  {Nat.add(Nat.add(Nat.add(j,a),len),bias) == Nat.add(Nat.add(Nat.add(j,len),bias),a) : Nat}:
  +s = Nat.add(j,a)
  +t = Nat.add(j,len)
  +u = Nat.add(Nat.add(s,len),bias)
  +v = Nat.add(t,a)
  +w = Nat.add(t,bias)
  +x = Nat.add(w,a)
  +swap = Equal.trans(Nat,Nat.add(s,len),Nat.add(j,Nat.add(a,len)),v,N.add_assoc(j,a,len),
    Equal.trans(Nat,Nat.add(j,Nat.add(a,len)),Nat.add(j,Nat.add(len,a)),v,
      Equal.cong(Nat,Nat,k => Nat.add(j,k),Nat.add(a,len),Nat.add(len,a),N.add_comm(a,len)),
      Equal.sym(Nat,v,Nat.add(j,Nat.add(len,a)),N.add_assoc(j,len,a))))
  Equal.trans(Nat,u,Nat.add(v,bias),x,
    Equal.cong(Nat,Nat,k => Nat.add(k,bias),Nat.add(s,len),v,swap),
    Equal.trans(Nat,Nat.add(v,bias),Nat.add(t,Nat.add(a,bias)),x,N.add_assoc(t,a,bias),
      Equal.trans(Nat,Nat.add(t,Nat.add(a,bias)),Nat.add(t,Nat.add(bias,a)),x,
        Equal.cong(Nat,Nat,k => Nat.add(t,k),Nat.add(a,bias),Nat.add(bias,a),N.add_comm(a,bias)),
        Equal.sym(Nat,x,Nat.add(t,Nat.add(bias,a)),N.add_assoc(t,bias,a)))))

def adjust(+j: Nat,+scanned_pos: Nat,+scanned_neg: Nat,+pos: Nat,+neg: Nat,+len: Nat,+k: Nat,+bias: Nat,
    layout: {Nat.add(Nat.add(Nat.add(j,scanned_pos),len),bias) == Nat.add(scanned_neg,k) : Nat},
    exponent: {Nat.add(pos,scanned_neg) == Nat.add(scanned_pos,neg) : Nat}) ->
    {Nat.add(Nat.add(Nat.add(j,pos),len),bias) == Nat.add(neg,k) : Nat}:
  +p = Nat.add(Nat.add(j,len),bias)
  +r = Nat.add(Nat.add(Nat.add(j,scanned_pos),len),bias)
  +s = Nat.add(scanned_neg,k)
  +x = Nat.add(k,scanned_neg)
  +y = Nat.add(p,scanned_pos)
  +seed = Equal.trans(Nat,x,r,y,Equal.trans(Nat,x,s,r,N.add_comm(k,scanned_neg),Equal.sym(Nat,r,s,layout)),sum_at(j,scanned_pos,len,bias))
  Equal.trans(Nat,Nat.add(Nat.add(Nat.add(j,pos),len),bias),Nat.add(p,pos),Nat.add(neg,k),sum_at(j,pos,len,bias),
    Balance.balance_at(p,k,pos,neg,scanned_pos,scanned_neg,seed,
      Equal.trans(Nat,Nat.add(pos,scanned_neg),Nat.add(scanned_pos,neg),Nat.add(neg,scanned_pos),exponent,N.add_comm(scanned_pos,neg))))

def num(+base: Nat,+dec: F.Dec,+eb: U32) -> Nat:
  Nat.mul(Read.magnitude(base,dec),Balance.power(Offset.plus(eb,1073741824)))

def den(+eb: U32) -> Nat: Balance.power(Offset.minus(eb,1073741824))

def source_num(+ds: List<&2,U32>,+q: Nat) -> Nat: Nat.mul(Gen.digits(ds),Balance.power(q))
def source_den(+ds: List<&2,U32>,+p: Nat) -> Nat: Nat.mul(Balance.power(p),Gen.grid(ds))

def Exact(+base: Nat,+dec: F.Dec,+eb: U32,+ds: List<&2,U32>,+p: Nat,+q: Nat) -> Type:
  {Nat.mul(num(base,dec,eb),source_den(ds,p)) == Nat.mul(source_num(ds,q),den(eb)) : Nat} &
  Canon.canonical(Read.coefficient(dec),base)

def exact_at(+base: Nat,+dec: F.Dec,+eb: U32,+ds: List<&2,U32>,+z: Nat,+p: Nat,+q: Nat,+k: Nat,
    read_rank: Coeff.Exact(base,dec,Nat.mul(Gen.digits(ds),Balance.power(z))),
    length: {Gen.grid(ds) == Balance.power(List.length(&2,U32,ds)) : Nat},
    printer: {Nat.add(q,400n) == Nat.add(p,k) : Nat},
    reader: {Nat.add(Nat.add(Nat.add(z,Offset.plus(eb,1073741824)),List.length(&2,U32,ds)),400n) == Nat.add(Offset.minus(eb,1073741824),k) : Nat}) ->
  Exact(base,dec,eb,ds,p,q):
  (rank,canonical) = read_rank
  +a = Offset.plus(eb,1073741824)
  +b = Offset.minus(eb,1073741824)
  +n = List.length(&2,U32,ds)
  +v = Gen.digits(ds)
  +g = Gen.grid(ds)
  +coef = Nat.mul(v,Balance.power(z))
  +power_a = Balance.power(a)
  +power_p = Balance.power(p)
  +current = Read.magnitude(base,dec)
  +out = Nat.mul(source_num(ds,q),den(eb))
  +step = Nat.mul(Nat.mul(coef,power_a),Nat.mul(power_p,g))
  +ref = Nat.mul(Nat.mul(coef,power_a),Nat.mul(power_p,Balance.power(n)))
  (Equal.trans(Nat,Nat.mul(num(base,dec,eb),source_den(ds,p)),step,out,
    Equal.cong(Nat,Nat,x => Nat.mul(Nat.mul(x,power_a),Nat.mul(power_p,g)),current,coef,rank),
    Equal.trans(Nat,step,ref,out,
      Equal.cong(Nat,Nat,x => Nat.mul(Nat.mul(coef,power_a),Nat.mul(power_p,x)),g,Balance.power(n),length),
      Balance.exact(v,z,a,b,p,q,n,k,400n,printer,reader))),canonical)

def scanned(+base: Nat,+dec: F.Dec,+neg: Bool,+n: U32,+ds: List<&2,U32>,+z: Nat,+p: Nat,+q: Nat,+k: Nat,
    read_rank: Coeff.Exact(base,dec,Nat.mul(Gen.digits(ds),Balance.power(z))),
    length: {Gen.grid(ds) == Balance.power(List.length(&2,U32,ds)) : Nat},
    printer: {Nat.add(q,400n) == Nat.add(p,k) : Nat},
    layout: {Nat.add(Nat.add(Nat.add(z,Bias.prefix(neg,n)),List.length(&2,U32,ds)),400n) == Nat.add(Bias.suffix(neg,n,Count.frac(dec)),k) : Nat},
    biased: {Nat.add(U32.to_nat(F.Rd.done.eb(neg,n,Count.frac(dec))),Bias.suffix(neg,n,Count.frac(dec))) == Nat.add(U32.to_nat(1073741824),Bias.prefix(neg,n)) : Nat}) ->
  Exact(base,dec,F.Rd.done.eb(neg,n,Count.frac(dec)),ds,p,q):
  +e = F.Rd.done.eb(neg,n,Count.frac(dec))
  +a = Bias.prefix(neg,n)
  +b = Bias.suffix(neg,n,Count.frac(dec))
  +pos = Offset.plus(e,1073741824)
  +neg0 = Offset.minus(e,1073741824)
  exact_at(base,dec,e,ds,z,p,q,k,read_rank,length,printer,
    adjust(z,a,b,pos,neg0,List.length(&2,U32,ds),k,400n,layout,Bias.above(e,1073741824,a,b,biased,Offset.exact(e,1073741824))))
