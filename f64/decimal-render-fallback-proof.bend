import Base
import ./f64.bend as F
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-fix-proof.bend as Fix
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-printer-start-proof.bend as Start
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-print-scale-proof.bend as Sc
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
    case Con{d,t}: Format.renderer(Bool.or(U32.is_lt(k,397),U32.is_ge(k,417)),base,cap,b,sign,d,t,k,p,q,word,bias,ascii,radix,ten,len,hi,power,valid)

def power_pos(+k: Nat) -> N.lt(0n,Nat.pow(10n,k)):
  Cut.power_pos(k,10n,{==})

def source_pos(+ds: List<&2,U32>,+p: Nat) -> N.lt(0n,Rat.source_den(ds,p)):
  +k = Shape.len(ds)
  +g = Gen.grid(ds)
  +h = Nat.pow(10n,k)
  +positive : N.lt(0n,g) = (%Equal.sym(Nat,g,h,Value.grid_length(ds)) : N.lt(0n,_); power_pos(k))
  N.mul_pos(Nat.pow(10n,p),g,power_pos(p),positive)

type Reader<-base: Nat,-sign: Bool,-text: String,-even: Bool,-v: Sc.Ratio> is Type:
  Reader{acc: F.Dec,eb: U32,
    read: {F.F64.read(F.Sh.sign(sign,text)) == Some{F.Rd.value(F.u01(sign),Read.coefficient(acc),Count.nd(acc),eb)} : Maybe<&2,F.F64>},
    canonical: Canon.canonical(Read.coefficient(acc),base),
    inside: Mid.rational_at(even,v,Rat.num(base,acc,eb),Rat.den(eb))}

def in_cell(v: Sc.Ratio,+even: Bool,+old: Nat,+od: Nat,+next: Nat,+nd: Nat,opos: N.lt(0n,od),npos: N.lt(0n,nd),
    exact: {Nat.mul(next,od) == Nat.mul(old,nd) : Nat},inside: Mid.rational_at(even,v,old,od)) -> Mid.rational_at(even,v,next,nd):
  match v:
    case Sc.Ratio{r,s,mp,mm}: Transfer.exact(even,r,s,mm,mp,old,od,next,nd,opos,npos,exact,inside)

def reader_exact(+base: Nat,+sign: Bool,+text: String,+ds: List<&2,U32>,+p: Nat,+q: Nat,+even: Bool,+v: Sc.Ratio,+acc: F.Dec,+eb: U32,
    read: {F.F64.read(F.Sh.sign(sign,text)) == Some{F.Rd.value(F.u01(sign),Read.coefficient(acc),Count.nd(acc),eb)} : Maybe<&2,F.F64>},
    exact: Rat.Exact(base,acc,eb,ds,p,q),inside: Mid.rational_at(even,v,Rat.source_num(ds,q),Rat.source_den(ds,p))) -> Reader<base,sign,text,even,v>:
  (eq,canonical) = exact
  Reader{acc,eb,read,canonical,in_cell(v,even,Rat.source_num(ds,q),Rat.source_den(ds,p),Rat.num(base,acc,eb),Rat.den(eb),
    source_pos(ds,p),power_pos(Offset.minus(eb,1073741824)),eq,inside)}

def reader(+base: Nat,+sign: Bool,+text: String,+ds: List<&2,U32>,+p: Nat,+q: Nat,+even: Bool,+v: Sc.Ratio,
    printed: Entry.Entry<base,sign,text,ds,p,q>,inside: Mid.rational_at(even,v,Rat.source_num(ds,q),Rat.source_den(ds,p))) -> Reader<base,sign,text,even,v>:
  Entry.Entry{acc,eb,read,exact} = printed
  reader_exact(base,sign,text,ds,p,q,even,v,acc,eb,read,exact,inside)

def spelling(+base: Nat,+sign: Bool,+a: String,+b: String,+even: Bool,+v: Sc.Ratio,
    eq: {a == b : String},proof: Reader<base,sign,b,even,v>) -> Reader<base,sign,a,even,v>:
  %Equal.sym(String,a,b,eq) : Reader<base,sign,_,even,v>
  proof

def positioned(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+f: List<&2,U32>,+be: U32,+t: U32,+even: Bool,+u: Nat,+d: Nat,
    word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    pos: Cursor.Position<Print.kword(f,be),Fix.cursor(Start.finished(f,be,t,even)),u,d>,
    inside: Mid.rational_at(even,Print.seed(base,f,be,t),Print.numerator(Print.emitted(16n,f,be,t,even),Print.kword(f,be),u),
      Print.denominator(Print.emitted(16n,f,be,t,even),Print.kword(f,be),d)),
    valid: Replay.digits(Print.emitted(16n,f,be,t,even))) ->
    Reader<base,sign,F.Sh.finite.go(f,be,t,even),even,Print.seed(base,f,be,t)>:
  Cursor.Position{move,_,high} = pos
  +out = Start.finished(f,be,t,even)
  +k = Fix.cursor(out)
  +k0 = Print.kword(f,be)
  +p = Nat.add(Offset.minus(k0,400),d)
  +q = Nat.add(Offset.plus(k0,400),u)
  +dig = F.Sh.digit(even,Fix.state(out))
  +ds = Print.emitted(16n,f,be,t,even)
  +v = Print.seed(base,f,be,t)
  +ledger = Cursor.decimal_balance(k0,k,u,d,move,Offset.exact(k0,400))
  spelling(base,sign,F.Sh.finite.go(f,be,t,even),render(ds,k),even,v,Start.actual_render(f,be,t,even),
    reader(base,sign,render(ds,k),ds,p,q,even,v,entry(ds,base,cap,b,sign,k,p,q,word,bias,ascii,radix,ten,
      generated(16n,even,dig),N.le_trans(Shape.len(ds),17n,20n,length(17n,even,dig),{==}),high,ledger,valid),inside))

def fallback(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+f: List<&2,U32>,+be: U32,+t: U32,+even: Bool,
    +word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    lo: N.le(70n,U32.to_nat(Print.kword(f,be))),hi: N.le(U32.to_nat(Print.kword(f,be)),710n),
    candidate: Print.Candidate<base,f,be,t,even,16n>) -> Reader<base,sign,F.Sh.finite.go(f,be,t,even),even,Print.seed(base,f,be,t)>:
  Print.Candidate{+u,+d,ur,dr,move,inside,valid} = candidate
  positioned(base,cap,b,sign,f,be,t,even,u,d,word,bias,ascii,radix,ten,
    Cursor.moved(Print.kword(f,be),Fix.cursor(Start.finished(f,be,t,even)),u,d,cap,word,lo,hi,ur,dr,move),inside,valid)
