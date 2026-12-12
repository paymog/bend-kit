import Base
import ./f64.bend as F
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-generator-proof.bend as Gen
import ./decimal-read-proof.bend as Read
import ./decimal-render-count-proof.bend as Count
import ./decimal-render-layout-proof.bend as Layout
import ./decimal-render-scan-proof.bend as Scan
import ./decimal-render-significant-proof.bend as Sig
import bend-mathlib@0.8.0.0/nat.bend as N
import ./decimal-render-value-proof.bend as Value
import ./decimal-render-coefficient-proof.bend as Coeff
import ./decimal-render-balance-proof.bend as Balance
import ./decimal-render-shape-proof.bend as Shape
import ./decimal-cache-product-interval-proof.bend as Cell
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def append(whole: List<&2,U32>,+frac: List<&2,U32>,+n: U32) ->
    {Count.count(Layout.append(whole,frac),n) == Count.count(frac,Count.count(whole,n)) : U32}:
  match whole:
    case Nil{}: {==}
    case Con{+d,+t}: append(t,frac,U32.add(n,F.u01(Count.sig(U32.is_zero(n),d))))

def zero_prefix(pad: Nat,+ds: List<&2,U32>) -> {Count.count(Layout.append(Layout.zeros(pad),ds),0) == Count.count(ds,0) : U32}:
  match pad:
    case 0n: {==}
    case 1n+n: zero_prefix(n,ds)

def count_at(+whole: List<&2,U32>,+frac: List<&2,U32>,+first: F.Dec,+acc: F.Dec,
    w: {Count.nd(first) == Count.count(whole,0) : U32},f: {Count.nd(acc) == Count.count(frac,Count.nd(first)) : U32}) ->
    {Count.nd(acc) == Count.count(Layout.append(whole,frac),0) : U32}:
  +x = Count.nd(first)
  +y = Count.count(whole,0)
  +z = Count.count(Layout.append(whole,frac),0)
  Equal.trans(U32,Count.nd(acc),Count.count(frac,x),z,f,
    Equal.trans(U32,Count.count(frac,x),Count.count(frac,y),z,
      Equal.cong(U32,U32,j => Count.count(frac,j),x,y,w),Equal.sym(U32,z,Count.count(frac,y),append(whole,frac,0))))

def count_parts(+whole: List<&2,U32>,+frac: List<&2,U32>,first: Count.Counts<whole,False{},Scan.empty()>,
    second: Count.Counts<frac,True{},Replay.push_all(whole,False{},Scan.empty())>) ->
    {Count.nd(Scan.frac_acc(whole,frac)) == Count.count(Layout.append(whole,frac),0) : U32}:
  Count.Counts{n,_,_} = first
  Count.Counts{m,_,_} = second
  count_at(whole,frac,Replay.push_all(whole,False{},Scan.empty()),Scan.frac_acc(whole,frac),n,m)

def native(+whole: List<&2,U32>,+frac: List<&2,U32>) -> {Count.nd(Scan.frac_acc(whole,frac)) == Count.count(Layout.append(whole,frac),0) : U32}:
  +first = Replay.push_all(whole,False{},Scan.empty())
  count_parts(whole,frac,Count.exact(whole,False{},Scan.empty()),Count.exact(frac,True{},first))

def retarget(+v: Nat,+w: Nat,+n: U32,+m: U32,+a: Nat,+b: Nat,value: {v == w : Nat},word: {n == m : U32},fit: N.le(a,b),
    witness: Sig.Counted<w,m,a>) -> Sig.Counted<v,n,b>:
  Sig.Counted{+k,rank,room,band} = witness
  Sig.Counted{k,Equal.trans(Nat,U32.to_nat(n),U32.to_nat(m),k,Equal.cong(U32,Nat,U32.to_nat,n,m,word),rank),
    N.le_trans(k,a,b,room,fit),(%Equal.sym(Nat,v,w,value) : Sig.width(k,_); band)}

def scanner(+base: Nat,+whole: List<&2,U32>,+frac: List<&2,U32>,+digits: List<&2,U32>,+budget: Nat,
    rank: {Read.magnitude(base,Scan.frac_acc(whole,frac)) == Gen.digits(digits) : Nat},
    layout: {Count.count(Layout.append(whole,frac),0) == Count.count(digits,0) : U32},
    bound: N.le(Sig.len(digits),budget),checked: Sig.Counted<Gen.digits(digits),Count.count(digits,0),Sig.len(digits)>) ->
    Sig.Counted<Read.magnitude(base,Scan.frac_acc(whole,frac)),Count.nd(Scan.frac_acc(whole,frac)),budget>:
  +acc = Scan.frac_acc(whole,frac)
  +ct = Count.count(Layout.append(whole,frac),0)
  retarget(Read.magnitude(base,acc),Gen.digits(digits),Count.nd(acc),Count.count(digits,0),Sig.len(digits),budget,rank,
    Equal.trans(U32,Count.nd(acc),ct,Count.count(digits,0),native(whole,frac),layout),bound,checked)

def Width(+base: Nat,+acc: F.Dec) -> Type:
  Sig.Counted<Read.magnitude(base,acc),Count.nd(acc),20n>

def scan_layout(+base: Nat,+cap: Nat,+whole: List<&2,U32>,+frac: List<&2,U32>,+digits: List<&2,U32>,
    word: {L.pow2(32n) == cap : Nat},+fit: N.le(Sig.len(digits),20n),
    rank: {Read.magnitude(base,Scan.frac_acc(whole,frac)) == Gen.digits(digits) : Nat},
    layout: {Count.count(Layout.append(whole,frac),0) == Count.count(digits,0) : U32},valid: Replay.digits(digits)) ->
    Width(base,Scan.frac_acc(whole,frac)):
  scanner(base,whole,frac,digits,20n,rank,layout,fit,
    Sig.trimmed(digits,cap,word,N.le_trans(Sig.len(digits),20n,2099n,fit,{==}),valid))

def scanned_rank(+base: Nat,+acc: F.Dec,+digits: List<&2,U32>,
    eq: {Read.magnitude(base,acc) == Nat.mul(Gen.digits(digits),1n) : Nat}) -> {Read.magnitude(base,acc) == Gen.digits(digits) : Nat}:
  +n = Gen.digits(digits)
  Equal.trans(Nat,Read.magnitude(base,acc),Nat.mul(n,1n),n,eq,N.mul_one(n))

def partition(+ds: List<&2,U32>,+n: Nat) ->
    {Count.count(Layout.append(Layout.take(n,ds),Layout.drop(n,ds)),0) == Count.count(ds,0) : U32}:
  +all = Layout.append(Layout.take(n,ds),Layout.drop(n,ds))
  Equal.cong(List<&2,U32>,U32,j => Count.count(j,0),all,ds,Value.same_digits(n,ds))

def science(+base: Nat,+cap: Nat,+d: U32,+tail: List<&2,U32>,word: {L.pow2(32n) == cap : Nat},fit: N.le(Sig.len(d <> tail),20n),
    eq: {Read.magnitude(base,Scan.frac_acc(d <> Nil{},tail)) == Nat.mul(Gen.digits(d <> tail),1n) : Nat},valid: Replay.digits(d <> tail)) ->
    Width(base,Scan.frac_acc(d <> Nil{},tail)):
  scan_layout(base,cap,d <> Nil{},tail,d <> tail,word,fit,scanned_rank(base,Scan.frac_acc(d <> Nil{},tail),d <> tail,eq),{==},valid)

def leading(+base: Nat,+cap: Nat,+ds: List<&2,U32>,+pad: Nat,word: {L.pow2(32n) == cap : Nat},fit: N.le(Sig.len(ds),20n),
    eq: {Read.magnitude(base,Scan.frac_acc(0 <> Nil{},Layout.append(Layout.zeros(pad),ds))) == Nat.mul(Gen.digits(ds),1n) : Nat},
    valid: Replay.digits(ds)) -> Width(base,Scan.frac_acc(0 <> Nil{},Layout.append(Layout.zeros(pad),ds))):
  +whole : List<&2,U32> = 0 <> Nil{}
  +frac = Layout.append(Layout.zeros(pad),ds)
  scan_layout(base,cap,whole,frac,ds,word,fit,scanned_rank(base,Scan.frac_acc(whole,frac),ds,eq),zero_prefix(pad,ds),valid)

def split(+base: Nat,+cap: Nat,+ds: List<&2,U32>,+n: Nat,word: {L.pow2(32n) == cap : Nat},fit: N.le(Sig.len(ds),20n),
    eq: {Read.magnitude(base,Scan.frac_acc(Layout.take(n,ds),Layout.drop(n,ds))) == Nat.mul(Gen.digits(ds),1n) : Nat},
    valid: Replay.digits(ds)) -> Width(base,Scan.frac_acc(Layout.take(n,ds),Layout.drop(n,ds))):
  +whole = Layout.take(n,ds)
  +frac = Layout.drop(n,ds)
  scan_layout(base,cap,whole,frac,ds,word,fit,scanned_rank(base,Scan.frac_acc(whole,frac),ds,eq),partition(ds,n),valid)

def padded(+base: Nat,+cap: Nat,+ds: List<&2,U32>,+pad: Nat,+n: Nat,word: {L.pow2(32n) == cap : Nat},fit: N.le(n,16n),
    extent: {Sig.len(Layout.append(ds,Layout.zeros(pad))) == n : Nat},
    rank: {Read.magnitude(base,Scan.frac_acc(Layout.append(ds,Layout.zeros(pad)),0 <> Nil{})) == Nat.mul(Gen.digits(ds),Balance.power(1n+pad)) : Nat},
    valid: Replay.digits(ds)) -> Width(base,Scan.frac_acc(Layout.append(ds,Layout.zeros(pad)),0 <> Nil{})):
  +whole = Layout.append(ds,Layout.zeros(pad))
  +frac : List<&2,U32> = 0 <> Nil{}
  +digits = Layout.append(whole,frac)
  +x = Sig.len(whole)
  +y = Sig.len(digits)
  +acc = Scan.frac_acc(whole,frac)
  +q = Gen.digits(digits)
  +v = Nat.mul(Gen.digits(ds),Balance.power(1n+pad))
  +l = Equal.trans(Nat,y,Nat.add(x,1n),Nat.add(n,1n),Shape.append(whole,frac),Equal.cong(Nat,Nat,j => Nat.add(j,1n),x,n,extent))
  scan_layout(base,cap,whole,frac,digits,word,
    Cell.le_left_at(y,Nat.add(n,1n),20n,l,N.le_trans(Nat.add(n,1n),17n,20n,N.add_le_add_right(n,16n,1n,fit),{==})),
    Equal.trans(Nat,Read.magnitude(base,acc),v,q,rank,Equal.sym(Nat,q,v,Coeff.padding_value(ds,pad))),{==},
    Layout.valid_append(whole,frac,Layout.valid_append(ds,Layout.zeros(pad),valid,Layout.zero_digits(pad)),({==},Unit{})))
