import Base
import ./f64.bend as F
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-fix-proof.bend as Fix
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-printer-start-proof.bend as Start
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./round-significand-proof.bend as Sig
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-render-balance-proof.bend as Balance
import ./decimal-read-proof.bend as Read
import ./decimal-render-count-proof.bend as Count
import ./decimal-render-cursor-proof.bend as Cursor
import ./decimal-render-entry-proof.bend as Entry
import ./decimal-render-format-proof.bend as Format
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-render-rational-proof.bend as Rat
import ./decimal-render-shape-proof.bend as Shape
import ./decimal-midpoint-transfer-proof.bend as Transfer
import ./decimal-order-proof.bend as Canon
import ./decimal-generator-proof.bend as Gen
import ./decimal-positive-cut-proof.bend as Cut
import ./decimal-render-value-proof.bend as Value
import ./decimal-render-scanner-width-proof.bend as Width
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def render(+ds: List<&2,U32>,+k: U32) -> String:
  F.Sh.show.if(Bool.or(U32.is_lt(k,397),U32.is_ge(k,417)),F.Sh.chars(ds),k)

def length(f: Nat,+even: Bool,dig: F.Dig) -> N.le(Shape.len(F.Sh.gen(f,even,dig)),f):
  match f dig:
    case 0n _: {==}
    case 1n+ +g F.Last{d}: N.succ_le_succ(0n,g,N.zero_le(g))
    case 1n+ +g F.More{d,+st}:
      +next = F.Sh.digit(even,st)
      N.succ_le_succ(Shape.len(F.Sh.gen(g,even,next)),g,length(g,even,next))

def generated(f: Nat,+even: Bool,dig: F.Dig) -> N.lt(0n,Shape.len(F.Sh.gen(1n+f,even,dig))):
  match dig:
    case F.Last{d}: {==}
    case F.More{d,st}: {==}

def entry(ds: List<&2,U32>,+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+k: U32,+p: Nat,+q: Nat,
    word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    pos: N.lt(0n,Shape.len(ds)),len: N.le(Shape.len(ds),20n),hi: N.le(U32.to_nat(k),714n),
    power: {Nat.add(q,400n) == Nat.add(p,U32.to_nat(k)) : Nat},valid: Replay.digits(ds)) -> Entry.Entry<base,sign,render(ds,k),ds,p,q>:
  match ds:
    case Nil{}: Empty.absurd(Entry.Entry<base,sign,render(Nil{},k),Nil{},p,q>,N.lt_irrefl(0n)(pos))
    case Con{d,t}: Format.renderer(Bool.or(U32.is_lt(k,397),U32.is_ge(k,417)),base,cap,b,sign,d,t,k,p,q,word,bias,ascii,radix,ten,len,hi,power,{==},valid)

def power_pos(+k: Nat) -> N.lt(0n,Nat.pow(10n,k)):
  Cut.power_pos(k,10n,{==})

def source_pos(+ds: List<&2,U32>,+p: Nat) -> N.lt(0n,Rat.source_den(ds,p)):
  +k = Shape.len(ds)
  +g = Gen.grid(ds)
  +h = Nat.pow(10n,k)
  +positive : N.lt(0n,g) = (%Equal.sym(Nat,g,h,Value.grid_length(ds)) : N.lt(0n,_); power_pos(k))
  Transfer.lift(False{},0n,Nat.pow(10n,p),g,positive,power_pos(p))

type Reader<-base: Nat,-sign: Bool,-text: String,-even: Bool,-v: Sc.Ratio> is Type:
  Reader{acc: F.Dec,eb: U32,
    read: {F.F64.read(F.Sh.sign(sign,text)) == Some{F.Rd.value(F.u01(sign),Read.coefficient(acc),Count.nd(acc),eb)} : Maybe<&2,F.F64>},
    canonical: Canon.canonical(Read.coefficient(acc),base),
    inside: Mid.rational_at(even,v,Rat.num(base,acc,eb),Rat.den(eb)),width: Width.Width(base,acc)}

def in_cell(v: Sc.Ratio,+even: Bool,+old: Nat,+od: Nat,+next: Nat,+nd: Nat,opos: N.lt(0n,od),npos: N.lt(0n,nd),
    exact: {Nat.mul(next,od) == Nat.mul(old,nd) : Nat},inside: Mid.rational_at(even,v,old,od)) -> Mid.rational_at(even,v,next,nd):
  match v:
    case Sc.Ratio{r,s,mp,mm}: Transfer.exact(even,r,s,mm,mp,old,od,next,nd,opos,npos,exact,inside)

def reader_exact(+base: Nat,+sign: Bool,+text: String,+ds: List<&2,U32>,+p: Nat,+q: Nat,+even: Bool,+v: Sc.Ratio,+acc: F.Dec,+eb: U32,
    read: {F.F64.read(F.Sh.sign(sign,text)) == Some{F.Rd.value(F.u01(sign),Read.coefficient(acc),Count.nd(acc),eb)} : Maybe<&2,F.F64>},
    exact: Rat.Exact(base,acc,eb,ds,p,q),width: Width.Width(base,acc),inside: Mid.rational_at(even,v,Rat.source_num(ds,q),Rat.source_den(ds,p))) -> Reader<base,sign,text,even,v>:
  (eq,canonical) = exact
  Reader{acc,eb,read,canonical,in_cell(v,even,Rat.source_num(ds,q),Rat.source_den(ds,p),Rat.num(base,acc,eb),Rat.den(eb),
    source_pos(ds,p),power_pos(Offset.minus(eb,1073741824)),eq,inside),width}

def reader(+base: Nat,+sign: Bool,+text: String,+ds: List<&2,U32>,+p: Nat,+q: Nat,+even: Bool,+v: Sc.Ratio,
    printed: Entry.Entry<base,sign,text,ds,p,q>,inside: Mid.rational_at(even,v,Rat.source_num(ds,q),Rat.source_den(ds,p))) -> Reader<base,sign,text,even,v>:
  Entry.Entry{acc,eb,read,exact,width} = printed
  reader_exact(base,sign,text,ds,p,q,even,v,acc,eb,read,exact,width,inside)

def spelling(+base: Nat,+sign: Bool,+a: String,+b: String,+even: Bool,+v: Sc.Ratio,
    eq: {a == b : String},proof: Reader<base,sign,b,even,v>) -> Reader<base,sign,a,even,v>:
  %Equal.sym(String,a,b,eq) : Reader<base,sign,_,even,v>
  proof

def output_digits(+even: Bool,+st: F.St) -> List<&2,U32>:
  F.Sh.gen(17n,even,F.Sh.digit(even,st))

def ratio_at(+v: Sc.Ratio,+even: Bool,+a: Nat,+b: Nat,+c: Nat,+d: Nat,
    left: {a == c : Nat},right: {b == d : Nat},proof: Mid.rational_at(even,v,a,b)) -> Mid.rational_at(even,v,c,d):
  %left : Mid.rational_at(even,v,_,d)
  %right : Mid.rational_at(even,v,a,_)
  proof

def power_pair(+ds: List<&2,U32>,+k: U32,+u: Nat,+d: Nat,+v: Sc.Ratio,+even: Bool,
    proof: Mid.rational_at(even,v,Print.numerator(ds,k,u),Print.denominator(ds,k,d))) ->
    Mid.rational_at(even,v,Rat.source_num(ds,Nat.add(Offset.plus(k,400),u)),Rat.source_den(ds,Nat.add(Offset.minus(k,400),d))):
  +p0 = Offset.minus(k,400)
  +q0 = Offset.plus(k,400)
  +p = Nat.add(p0,d)
  +q = Nat.add(q0,u)
  +c = Gen.digits(ds)
  +g = Gen.grid(ds)
  +pp = Nat.mul(Balance.power(p0),Balance.power(d))
  +qq = Nat.mul(Balance.power(q0),Balance.power(u))
  ratio_at(v,even,Print.numerator(ds,k,u),Print.denominator(ds,k,d),Rat.source_num(ds,q),Rat.source_den(ds,p),
    Equal.cong(Nat,Nat,j => Nat.mul(c,j),qq,Balance.power(q),Equal.sym(Nat,Balance.power(q),qq,Balance.power_add(q0,u))),
    Equal.cong(Nat,Nat,j => Nat.mul(j,g),pp,Balance.power(p),Equal.sym(Nat,Balance.power(p),pp,Balance.power_add(p0,d))),proof)

def positioned(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+even: Bool,+v: Sc.Ratio,+k0: U32,+u: Nat,+d: Nat,out: F.St & U32,
    word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    pos: Cursor.Position<k0,Fix.cursor(out),u,d>,
    inside: Mid.rational_at(even,v,Print.numerator(output_digits(even,Fix.state(out)),k0,u),Print.denominator(output_digits(even,Fix.state(out)),k0,d)),
    valid: Replay.digits(output_digits(even,Fix.state(out)))) -> Reader<base,sign,F.Sh.fin(even,out),even,v>:
  (+st,+k) = out
  Cursor.Position{move,_,high} = pos
  +p = Nat.add(Offset.minus(k0,400),d)
  +q = Nat.add(Offset.plus(k0,400),u)
  +dig = F.Sh.digit(even,st)
  +ds = output_digits(even,st)
  +ledger = Cursor.decimal_balance(k0,k,u,d,move,Offset.exact(k0,400))
  reader(base,sign,render(ds,k),ds,p,q,even,v,entry(ds,base,cap,b,sign,k,p,q,word,bias,ascii,radix,ten,
    generated(16n,even,dig),N.le_trans(Shape.len(ds),17n,20n,length(17n,even,dig),{==}),high,ledger,valid),power_pair(ds,k0,u,d,v,even,inside))

def fallback(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+f: List<&2,U32>,+be: U32,+t: U32,+even: Bool,
    +word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    lo: N.le(70n,U32.to_nat(Print.kword(f,be))),hi: N.le(U32.to_nat(Print.kword(f,be)),710n),
    candidate: Print.Candidate<base,f,be,t,even,16n>) -> Reader<base,sign,F.Sh.finite.go(f,be,t,even),even,Print.seed(base,f,be,t)>:
  Print.Candidate{+u,+d,ur,dr,move,inside,valid} = candidate
  +k0 = Print.kword(f,be)
  +v = Print.seed(base,f,be,t)
  spelling(base,sign,F.Sh.finite.go(f,be,t,even),F.Sh.fin(even,Start.finished(f,be,t,even)),even,v,Start.actual_render(f,be,t,even),
    positioned(base,cap,b,sign,even,v,k0,u,d,Start.finished(f,be,t,even),word,bias,ascii,radix,ten,
      Cursor.moved(k0,Fix.cursor(Start.finished(f,be,t,even)),u,d,cap,word,lo,hi,ur,dr,move),inside,valid))

def packed(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+hi: U32,+lo: U32,
    word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    proof: Print.PackedPrint<base,hi,lo>) ->
    Reader<base,sign,F.Sh.finite(Fields.exponent(hi),Sig.fraction(hi),lo),Packed.parity(lo),
      Print.seed(base,Packed.coeff(hi,lo),Fields.biased(hi),Packed.adjust(hi,lo))>:
  Print.PackedPrint{lower,upper,certificate} = proof
  fallback(base,cap,b,sign,Packed.coeff(hi,lo),Fields.biased(hi),Packed.adjust(hi,lo),Packed.parity(lo),word,bias,ascii,radix,ten,lower,upper,certificate)
