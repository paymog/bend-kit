import Base
import ./f64.bend as F
import ./decimal-render-balance-proof.bend as Balance
import ./decimal-printer-band-proof.bend as Index
import ./decimal-generator-proof.bend as Gen
import ./decimal-read-proof.bend as Read
import ./decimal-render-biased-proof.bend as Bias
import ./decimal-render-coefficient-proof.bend as Coeff
import ./decimal-render-count-proof.bend as Count
import ./decimal-render-extent-proof.bend as Extent
import ./decimal-render-rational-proof.bend as Rat
import ./decimal-render-scan-proof.bend as Scan
import ./decimal-render-shape-proof.bend as Shape
import ./decimal-render-value-proof.bend as Value
import ./decimal-render-scanner-width-proof.bend as Width
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def nonzero(z: Bool,+s: U32,test: {U32.is_zero(s) == z : Bool},pos: N.lt(0n,U32.to_nat(s))) -> {U32.is_zero(s) == False{} : Bool}:
  match z:
    case False{}: test
    case True{}:
      +eq = Equal.cong(U32,Nat,U32.to_nat,s,0,Packed.u32_eq_true(s,0,test))
      Empty.absurd({U32.is_zero(s) == False{} : Bool},N.lt_irrefl(0n)((%eq : N.lt(0n,_); pos)))

type Entry<-base: Nat,-neg: Bool,-text: String,-ds: List<&2,U32>,-p: Nat,-q: Nat> is Type:
  Entry{acc: F.Dec,eb: U32,
    read: {F.F64.read(F.Sh.sign(neg,text)) == Some{F.Rd.value(F.u01(neg),Read.coefficient(acc),Count.nd(acc),eb)} : Maybe<&2,F.F64>},
    value: Rat.Exact(base,acc,eb,ds,p,q),width: Width.Width(base,acc)}

def enter(+base: Nat,+sign: Bool,+text: String,+acc: F.Dec,+exneg: Bool,+n: U32,+ds: List<&2,U32>,+p: Nat,+q: Nat,
    nonempty: N.lt(0n,U32.to_nat(Count.seen(acc))),
    scanned: {F.F64.read(F.Sh.sign(sign,text)) == F.Rd.done(F.u01(sign),acc,exneg,n) : Maybe<&2,F.F64>},
    exact: Rat.Exact(base,acc,F.Rd.done.eb(exneg,n,Count.frac(acc)),ds,p,q),width: Width.Width(base,acc)) -> Entry<base,sign,text,ds,p,q>:
  +s = Count.seen(acc)
  +eb = F.Rd.done.eb(exneg,n,Count.frac(acc))
  +w = F.u01(sign)
  Entry{acc,eb,Equal.trans(Maybe<&2,F.F64>,F.F64.read(F.Sh.sign(sign,text)),F.Rd.done(w,acc,exneg,n),
    Some{F.Rd.value(w,Read.coefficient(acc),Count.nd(acc),eb)},scanned,Count.done(w,acc,exneg,n,nonzero(U32.is_zero(s),s,{==},nonempty))),exact,width}

def ledger(neg: Bool,+n: U32,+frac: U32,+f: Nat,+z: Nat,+l: Nat,+k: Nat,rank: {U32.to_nat(frac) == f : Nat},
    exact: Shape.Ledger(z,Bias.prefix(neg,n),Bool.pick(Nat,neg,Nat.add(f,U32.to_nat(n)),f),l,k)) ->
    Shape.Ledger(z,Bias.prefix(neg,n),Bias.suffix(neg,n,frac),l,k):
  match neg:
    case True{}:
      %Equal.sym(Nat,U32.to_nat(frac),f,rank) : Shape.Ledger(z,0n,Nat.add(_,U32.to_nat(n)),l,k)
      exact
    case False{}:
      %Equal.sym(Nat,U32.to_nat(frac),f,rank) : Shape.Ledger(z,U32.to_nat(n),_,l,k)
      exact

def certify(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+text: String,+exneg: Bool,+n: U32,+ds: List<&2,U32>,
    +z: Nat,+p: Nat,+q: Nat,+k: Nat,+whole: List<&2,U32>,+frac: List<&2,U32>,
    word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},
    nonempty: N.lt(0n,Nat.add(Shape.len(whole),Shape.len(frac))),
    fit: N.le(Nat.add(Shape.len(frac),U32.to_nat(n)),2099n),
    power: {Nat.add(q,400n) == Nat.add(p,k) : Nat},
    layout: Shape.Ledger(z,Bias.prefix(exneg,n),Bool.pick(Nat,exneg,Nat.add(Shape.len(frac),U32.to_nat(n)),Shape.len(frac)),Shape.len(ds),k),
    extent: Extent.Extent<whole,frac>,
    coefficients: Coeff.Exact(base,Scan.frac_acc(whole,frac),Nat.mul(Gen.digits(ds),Balance.power(z))),
    counted: {Read.magnitude(base,Scan.frac_acc(whole,frac)) == Nat.mul(Gen.digits(ds),Balance.power(z)) : Nat} -> Width.Width(base,Scan.frac_acc(whole,frac)),
    scan: {F.F64.read(F.Sh.sign(sign,text)) == F.Rd.done(F.u01(sign),Scan.frac_acc(whole,frac),exneg,n) : Maybe<&2,F.F64>}) -> Entry<base,sign,text,ds,p,q>:
  Extent.Extent{+nf,ns} = extent
  (+coefficient,canonical) = coefficients
  +a = Scan.frac_acc(whole,frac)
  +f = Count.frac(a)
  +s = Count.seen(a)
  +read_pos : N.lt(0n,U32.to_nat(s)) = (%Equal.sym(Nat,U32.to_nat(s),Nat.add(Shape.len(whole),Shape.len(frac)),ns) : N.lt(0n,_); nonempty)
  +fit0 : N.le(Nat.add(U32.to_nat(f),U32.to_nat(n)),2099n) =
    (%Equal.sym(Nat,U32.to_nat(f),Shape.len(frac),nf) : N.le(Nat.add(_,U32.to_nat(n)),2099n); fit)
  enter(base,sign,text,a,exneg,n,ds,p,q,read_pos,scan,
    Rat.scanned(base,a,exneg,n,ds,z,p,q,k,(coefficient,canonical),Value.grid_length(ds),power,
      ledger(exneg,n,f,Shape.len(frac),z,Shape.len(ds),k,nf,layout),Bias.checked(exneg,n,f,b,cap,word,bias,fit0)),counted(coefficient))

def replay(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+text: String,+exneg: Bool,+n: U32,+ds: List<&2,U32>,
    +z: Nat,+p: Nat,+q: Nat,+k: Nat,+whole: List<&2,U32>,+frac: List<&2,U32>,
    +word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},
    nonempty: N.lt(0n,Nat.add(Shape.len(whole),Shape.len(frac))),
    fit: N.le(Nat.add(Shape.len(frac),U32.to_nat(n)),2099n),total: N.le(Nat.add(Shape.len(whole),Shape.len(frac)),2099n),
    power: {Nat.add(q,400n) == Nat.add(p,k) : Nat},
    layout: Shape.Ledger(z,Bias.prefix(exneg,n),Bool.pick(Nat,exneg,Nat.add(Shape.len(frac),U32.to_nat(n)),Shape.len(frac)),Shape.len(ds),k),
    coefficients: Coeff.Exact(base,Scan.frac_acc(whole,frac),Nat.mul(Gen.digits(ds),Balance.power(z))),
    counted: {Read.magnitude(base,Scan.frac_acc(whole,frac)) == Nat.mul(Gen.digits(ds),Balance.power(z)) : Nat} -> Width.Width(base,Scan.frac_acc(whole,frac)),
    scan: {F.F64.read(F.Sh.sign(sign,text)) == F.Rd.done(F.u01(sign),Scan.frac_acc(whole,frac),exneg,n) : Maybe<&2,F.F64>}) -> Entry<base,sign,text,ds,p,q>:
  certify(base,cap,b,sign,text,exneg,n,ds,z,p,q,k,whole,frac,word,bias,nonempty,fit,power,layout,
    Extent.exact(whole,frac,cap,word,Index.word_fit(Nat.add(Shape.len(whole),Shape.len(frac)),cap,word,total)),coefficients,counted,scan)

def spelling(+base: Nat,+sign: Bool,+a: String,+b: String,+ds: List<&2,U32>,+p: Nat,+q: Nat,
    layout: {a == b : String},proof: Entry<base,sign,b,ds,p,q>) -> Entry<base,sign,a,ds,p,q>:
  %Equal.sym(String,a,b,layout) : Entry<base,sign,_,ds,p,q>
  proof

def fixed(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+text: String,+ds: List<&2,U32>,+z: Nat,+p: Nat,+q: Nat,+k: Nat,
    +whole: List<&2,U32>,+frac: List<&2,U32>,word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},
    nonempty: N.lt(0n,Nat.add(Shape.len(whole),Shape.len(frac))),+total: N.le(Nat.add(Shape.len(whole),Shape.len(frac)),2099n),
    power: {Nat.add(q,400n) == Nat.add(p,k) : Nat},layout: Shape.Ledger(z,0n,Shape.len(frac),Shape.len(ds),k),
    coefficients: Coeff.Exact(base,Scan.frac_acc(whole,frac),Nat.mul(Gen.digits(ds),Balance.power(z))),
    counted: {Read.magnitude(base,Scan.frac_acc(whole,frac)) == Nat.mul(Gen.digits(ds),Balance.power(z)) : Nat} -> Width.Width(base,Scan.frac_acc(whole,frac)),
    scan: {F.F64.read(F.Sh.sign(sign,text)) == F.Rd.done(F.u01(sign),Scan.frac_acc(whole,frac),False{},0) : Maybe<&2,F.F64>}) ->
    Entry<base,sign,text,ds,p,q>:
  +h = Shape.len(whole)
  +f = Shape.len(frac)
  +fit : N.le(Nat.add(f,0n),2099n) =
    (%Equal.sym(Nat,Nat.add(f,0n),f,N.add_zero(f)) : N.le(_,2099n); N.le_trans(f,Nat.add(h,f),2099n,N.le_add_left(f,h),total))
  replay(base,cap,b,sign,text,False{},0,ds,z,p,q,k,whole,frac,word,bias,nonempty,fit,total,power,layout,coefficients,counted,scan)
