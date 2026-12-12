import Base
import ./f64.bend as F
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-fix-proof.bend as Fix
import ./decimal-generator-proof.bend as Gen
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-render-coefficient-proof.bend as Coeff
import ./decimal-render-entry-proof.bend as Entry
import ./decimal-render-layout-proof.bend as Layout
import ./decimal-render-scan-proof.bend as Scan
import ./decimal-render-shape-proof.bend as Shape
import ./decimal-div-proof.bend as Digit
import ./decimal-render-scanner-width-proof.bend as Width
import ./decimal-estimate-signed-proof.bend as Signed
import ./decimal-neighbors-proof.bend as Neighbors
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def copy_step(+x: U32,+xs: List<&2,U32>,+fits: N.lt(U32.to_nat(x),10n),pair: Replay.digits(xs) & Replay.digits(xs)) ->
    Replay.digits(x <> xs) & Replay.digits(x <> xs):
  (a,b) = pair
  ((fits,a),(fits,b))

def copy(ds: List<&2,U32>,valid: Replay.digits(ds)) -> Replay.digits(ds) & Replay.digits(ds):
  match ds:
    case Nil{}: (Unit{},Unit{})
    case Con{+x,+t}:
      (fits,tail) = valid
      copy_step(x,t,fits,copy(t,tail))

def zero_scale(+base: Nat,+acc: F.Dec,+ds: List<&2,U32>,proof: Coeff.Exact(base,acc,Gen.digits(ds))) ->
    Coeff.Exact(base,acc,Nat.mul(Gen.digits(ds),1n)):
  +n = Gen.digits(ds)
  Coeff.replace(base,acc,n,Nat.mul(n,1n),Equal.sym(Nat,Nat.mul(n,1n),n,N.mul_one(n)),proof)

def pre_length(+pad: Nat,+ds: List<&2,U32>) -> {Shape.len(Layout.append(Layout.zeros(pad),ds)) == Nat.add(pad,Shape.len(ds)) : Nat}:
  +z = Layout.zeros(pad)
  +a = Shape.len(z)
  +b = Shape.len(ds)
  Equal.trans(Nat,Shape.len(Layout.append(z,ds)),Nat.add(a,b),Nat.add(pad,b),Shape.append(z,ds),
    Equal.cong(Nat,Nat,j => Nat.add(j,b),a,pad,Shape.zeros(pad)))

def post_length(+pad: Nat,+ds: List<&2,U32>) -> {Shape.len(Layout.append(ds,Layout.zeros(pad))) == Nat.add(Shape.len(ds),pad) : Nat}:
  +z = Layout.zeros(pad)
  +a = Shape.len(ds)
  +b = Shape.len(z)
  Equal.trans(Nat,Shape.len(Layout.append(ds,z)),Nat.add(a,b),Nat.add(a,pad),Shape.append(ds,z),
    Equal.cong(Nat,Nat,j => Nat.add(a,j),b,pad,Shape.zeros(pad)))

def le_at(+a: Nat,+b: Nat,+c: Nat,e: {a == b : Nat},h: N.le(b,c)) -> N.le(a,c):
  %Equal.sym(Nat,a,b,e) : N.le(_,c)
  h

def small_ledger(+l: Nat,+k: Nat,+x: Nat,+f: Nat,length: {x == f : Nat},ledger: {l == Nat.add(f,k) : Nat}) ->
    {l == Nat.add(x,k) : Nat}:
  Equal.trans(Nat,l,Nat.add(f,k),Nat.add(x,k),ledger,
    Equal.cong(Nat,Nat,j => Nat.add(j,k),f,x,Equal.sym(Nat,x,f,length)))

def small_layout(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+ds: List<&2,U32>,+k: U32,+m: Nat,+p: Nat,+q: Nat,+pad: Nat,+f: Nat,
    +word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    fit: N.le(f,420n),len: N.le(Shape.len(ds),20n),+length: {Shape.len(Layout.append(Layout.zeros(pad),ds)) == f : Nat},
    power: {Nat.add(q,400n) == Nat.add(p,m) : Nat},ledger: {Nat.add(Shape.len(ds),400n) == Nat.add(f,m) : Nat},
    valid: Replay.digits(ds) & Replay.digits(ds),scan: {F.F64.read(F.Sh.sign(sign,F.Sh.fixed(False{},F.Sh.chars(ds),k))) ==
      F.Rd.done(F.u01(sign),Scan.frac_acc(0 <> Nil{},Layout.append(Layout.zeros(pad),ds)),False{},0) : Maybe<&2,F.F64>}) ->
    Entry.Entry<base,sign,F.Sh.fixed(False{},F.Sh.chars(ds),k),ds,p,q>:
  (coeff,counted) = valid
  +whole : List<&2,U32> = 0 <> Nil{}
  +frac = Layout.append(Layout.zeros(pad),ds)
  +x = Shape.len(frac)
  +l = Shape.len(ds)
  at : {Nat.add(l,400n) == Nat.add(x,m) : Nat} = small_ledger(Nat.add(l,400n),m,x,f,length,ledger)
  fr = le_at(x,f,420n,length,fit)
  Entry.fixed(base,cap,b,sign,F.Sh.fixed(False{},F.Sh.chars(ds),k),ds,0n,p,q,m,whole,frac,word,bias,{==},
    N.le_trans(1n+x,421n,2099n,N.succ_le_succ(x,420n,fr),{==}),power,at,
    zero_scale(base,Scan.frac_acc(whole,frac),ds,Coeff.leading(base,cap,radix,ten,ds,pad,coeff)),
    eq => Width.leading(base,cap,ds,pad,word,len,eq,counted),scan)

def small_at(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+ds: List<&2,U32>,+k: U32,+p: Nat,+q: Nat,
    +word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    +len: N.le(Shape.len(ds),20n),limit: N.le(U32.to_nat(k),400n),power: {Nat.add(q,400n) == Nat.add(p,U32.to_nat(k)) : Nat},
    valid: Replay.digits(ds) & Replay.digits(ds)) -> Entry.Entry<base,sign,F.Sh.fixed(False{},F.Sh.chars(ds),k),ds,p,q>:
  (a,b0) = valid
  +pad = U32.to_nat(U32.sub(400,k))
  +l = Shape.len(ds)
  +place = Offset.difference(400,k,limit)
  +pad_fit = N.le_trans(pad,Nat.add(pad,U32.to_nat(k)),400n,N.le_add_right(pad,U32.to_nat(k)),
    le_at(Nat.add(pad,U32.to_nat(k)),400n,400n,place,N.le_refl(400n)))
  small_layout(base,cap,b,sign,ds,k,U32.to_nat(k),p,q,pad,Nat.add(pad,l),word,bias,radix,ten,N.add_le_add(pad,l,400n,20n,pad_fit,len),
    len,pre_length(pad,ds),power,Shape.small(l,pad,U32.to_nat(k),place),copy(ds,a),Scan.small(sign,ds,k,cap,word,ascii,b0))

def small(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+ds: List<&2,U32>,+k: U32,+p: Nat,+q: Nat,
    +word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},+ascii: N.lt(58n,cap),+radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    len: N.le(Shape.len(ds),20n),limit: N.le(U32.to_nat(k),400n),power: {Nat.add(q,400n) == Nat.add(p,U32.to_nat(k)) : Nat},
    valid: Replay.digits(ds)) -> Entry.Entry<base,sign,F.Sh.fixed(False{},F.Sh.chars(ds),k),ds,p,q>:
  small_at(base,cap,b,sign,ds,k,p,q,word,bias,ascii,radix,ten,len,limit,power,copy(ds,valid))

def after_one(+n: Nat) -> N.lt(0n,Nat.add(n,1n)):
  Equal.trans(Bool,Nat.is_lt(0n,Nat.add(n,1n)),Nat.is_lt(0n,1n+n),True{},
    Equal.cong(Nat,Bool,j => Nat.is_lt(0n,j),Nat.add(n,1n),1n+n,N.add_comm(n,1n)),{==})

def padded_at(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+d: U32,+ds: List<&2,U32>,+n: Nat,+k: Nat,+p: Nat,+q: Nat,
    +word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},+ascii: N.lt(58n,cap),+radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    enough: N.le(Shape.len(d <> ds),n),+n_fit: N.le(n,16n),place: {Nat.add(n,400n) == k : Nat},power: {Nat.add(q,400n) == Nat.add(p,k) : Nat},
    checked: Replay.digits(d <> ds) & Replay.digits(d <> ds),show: Replay.digits(d <> ds)) -> Entry.Entry<base,sign,F.Sh.fixed.big(True{},F.Sh.chars(d <> ds),n),d <> ds,p,q>:
  (coeff,counted) = checked
  (head,tail) = show
  +letters : List<&2,U32> = d <> ds
  +l = Shape.len(letters)
  +pad = Nat.sub(n,l)
  +whole = Layout.append(letters,Layout.zeros(pad))
  +frac : List<&2,U32> = 0 <> Nil{}
  +pad_rank : {Nat.add(pad,l) == n : Nat} = N.sub_add_cancel(n,l,enough)
  +length : {Shape.len(whole) == n : Nat} = Equal.trans(Nat,Shape.len(whole),Nat.add(l,pad),n,post_length(pad,letters),
    Equal.trans(Nat,Nat.add(l,pad),Nat.add(pad,l),n,N.add_comm(l,pad),pad_rank))
  +fit = le_at(Nat.add(Shape.len(whole),1n),Nat.add(n,1n),2099n,
    Equal.cong(Nat,Nat,j => Nat.add(j,1n),Shape.len(whole),n,length),
    N.le_trans(Nat.add(n,1n),17n,2099n,N.add_le_add_right(n,16n,1n,n_fit),{==}))
  +text = F.Sh.fixed.big(True{},F.Sh.chars(letters),n)
  +pad_text = Equal.cong(Nat,Nat,j => Nat.sub(n,j),l,String.length(F.Sh.chars(letters)),
    Equal.sym(Nat,String.length(F.Sh.chars(letters)),l,Layout.chars_length(letters)))
  Entry.fixed(base,cap,b,sign,text,letters,1n+pad,p,q,k,whole,frac,word,bias,after_one(Shape.len(whole)),fit,power,
    Shape.padded(l,pad,n,k,pad_rank,place),Coeff.padding(base,cap,radix,ten,letters,pad,coeff),
    eq => Width.padded(base,cap,letters,pad,n,word,n_fit,length,eq,counted),
    Scan.padded(sign,d,ds,n,pad,cap,word,ascii,pad_text,head,tail))

def split_at(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+d: U32,+ds: List<&2,U32>,+n: Nat,+k: Nat,+p: Nat,+q: Nat,
    +word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},+ascii: N.lt(58n,cap),+radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    +enough: N.le(1n+n,Shape.len(d <> ds)),+len: N.le(Shape.len(d <> ds),20n),
    place: {Nat.add(1n+n,400n) == k : Nat},power: {Nat.add(q,400n) == Nat.add(p,k) : Nat},
    checked: Replay.digits(d <> ds) & Replay.digits(d <> ds),show: Replay.digits(d <> ds)) -> Entry.Entry<base,sign,F.Sh.fixed.big(False{},F.Sh.chars(d <> ds),1n+n),d <> ds,p,q>:
  (coeff,counted) = checked
  (head,tail) = show
  +letters : List<&2,U32> = d <> ds
  +l = Shape.len(letters)
  +whole = Layout.take(1n+n,letters)
  +frac = Layout.drop(1n+n,letters)
  +h = Shape.len(whole)
  +f = Shape.len(frac)
  +t = Nat.add(h,f)
  +start = Nat.add(1n+n,f)
  +rank = Shape.drop_after(1n+n,letters,enough)
  +total : {t == l : Nat} = Equal.trans(Nat,t,start,l,
    Equal.cong(Nat,Nat,j => Nat.add(j,f),h,1n+n,Shape.take(1n+n,letters,enough)),rank)
  +fit = le_at(t,l,2099n,total,N.le_trans(l,20n,2099n,len,{==}))
  +text = F.Sh.fixed.big(False{},F.Sh.chars(letters),1n+n)
  Entry.fixed(base,cap,b,sign,text,letters,0n,p,q,k,whole,frac,word,bias,{==},fit,power,
    Shape.split(l,1n+n,f,k,rank,place),
    zero_scale(base,Scan.frac_acc(whole,frac),letters,Coeff.split(base,cap,radix,ten,letters,1n+n,coeff)),
    eq => Width.split(base,cap,letters,1n+n,word,len,eq,counted),Scan.split(sign,d,ds,n,cap,word,ascii,head,tail))

def split_positive(n: Nat,+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+d: U32,+ds: List<&2,U32>,+k: Nat,+p: Nat,+q: Nat,
    word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    len: N.le(Shape.len(d <> ds),20n),pos: N.lt(0n,n),enough: N.le(n,Shape.len(d <> ds)),place: {Nat.add(n,400n) == k : Nat},
    power: {Nat.add(q,400n) == Nat.add(p,k) : Nat},valid: Replay.digits(d <> ds) & Replay.digits(d <> ds)) ->
    Entry.Entry<base,sign,F.Sh.fixed.big(False{},F.Sh.chars(d <> ds),n),d <> ds,p,q>:
  match n:
    case 0n:
      Empty.absurd(Entry.Entry<base,sign,F.Sh.fixed.big(False{},F.Sh.chars(d <> ds),0n),d <> ds,p,q>,N.lt_irrefl(0n)(pos))
    case 1n+ +m:
      (left,right) = valid
      split_at(base,cap,b,sign,d,ds,m,k,p,q,word,bias,ascii,radix,ten,enough,len,place,power,copy(d <> ds,left),right)

def select_big(ge: Bool,+n: Nat,+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+d: U32,+ds: List<&2,U32>,+k: Nat,+p: Nat,+q: Nat,
    +word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),+radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    len: N.le(Shape.len(d <> ds),20n),n_fit: N.le(n,16n),pos: N.lt(0n,n),
    cmp: {Cmp.is_ge(Nat.cmp(n,Shape.len(d <> ds))) == ge : Bool},place: {Nat.add(n,400n) == k : Nat},
    power: {Nat.add(q,400n) == Nat.add(p,k) : Nat},valid: Replay.digits(d <> ds) & Replay.digits(d <> ds)) ->
    Entry.Entry<base,sign,F.Sh.fixed.big(ge,F.Sh.chars(d <> ds),n),d <> ds,p,q>:
  match ge:
    case True{}:
      (left,right) = valid
      +l = Shape.len(d <> ds)
      +room = N.le_of_not_lt(n,l,Digit.ge_case(Nat.cmp(n,l),cmp))
      padded_at(base,cap,b,sign,d,ds,n,k,p,q,word,bias,ascii,radix,ten,room,n_fit,place,power,copy(d <> ds,left),right)
    case False{}:
      +l = Shape.len(d <> ds)
      split_positive(n,base,cap,b,sign,d,ds,k,p,q,word,bias,ascii,radix,ten,len,pos,
        N.le_of_lt(n,l,Digit.lt_case(Nat.cmp(n,l),cmp)),place,power,valid)

def compare_len(+ds: List<&2,U32>,+n: Nat) ->
    {Nat.is_ge(n,String.length(F.Sh.chars(ds))) == Nat.is_ge(n,Shape.len(ds)) : Bool}:
  Equal.cong(Nat,Bool,j => Nat.is_ge(n,j),String.length(F.Sh.chars(ds)),Shape.len(ds),Layout.chars_length(ds))

def big(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+d: U32,+ds: List<&2,U32>,+k: U32,+p: Nat,+q: Nat,
    +word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),+radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    len: N.le(Shape.len(d <> ds),20n),hi: N.le(U32.to_nat(k),416n),+kpos: N.lt(400n,U32.to_nat(k)),
    power: {Nat.add(q,400n) == Nat.add(p,U32.to_nat(k)) : Nat},valid: Replay.digits(d <> ds)) ->
    Entry.Entry<base,sign,F.Sh.fixed(True{},F.Sh.chars(d <> ds),k),d <> ds,p,q>:
  +letters : List<&2,U32> = d <> ds
  +n = U32.to_nat(U32.sub(k,400))
  +x = U32.to_nat(k)
  +place = Offset.difference(k,400,N.le_of_lt(400n,x,kpos))
  +a = Nat.add(n,400n)
  +n_fit = Signed.cancel(n,16n,400n,le_at(a,x,416n,place,hi))
  +inside : N.lt(400n,a) = (%Equal.sym(Nat,a,x,place) : N.lt(400n,_); kpos)
  +n_pos = N.lt_of_add_lt_add_right(0n,n,400n,inside)
  +text = F.Sh.chars(letters)
  +g = Nat.is_ge(n,Shape.len(letters))
  Entry.spelling(base,sign,F.Sh.fixed(True{},text,k),F.Sh.fixed.big(g,text,n),letters,p,q,
    Equal.cong(Bool,String,t => F.Sh.fixed.big(t,text,n),Nat.is_ge(n,String.length(text)),g,compare_len(letters,n)),
    select_big(g,n,base,cap,b,sign,d,ds,x,p,q,word,bias,ascii,radix,ten,len,n_fit,n_pos,{==},place,power,copy(letters,valid)))

def natural_gt(+a: U32,+b: U32) -> {U32.is_gt(a,b) == Nat.is_lt(U32.to_nat(b),U32.to_nat(a)) : Bool}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +c = Nat.cmp(x,y)
  Equal.trans(Bool,U32.is_gt(a,b),Cmp.is_gt(c),Nat.is_lt(y,x),
    Equal.cong(Cmp,Bool,Cmp.is_gt,U32.cmp(a,b),c,L.u32_cmp_nat(a,b)),Neighbors.reversed(x,y,False{}))

def fixed(pos: Bool,+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+d: U32,+ds: List<&2,U32>,+k: U32,+p: Nat,+q: Nat,
    word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),+radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    len: N.le(Shape.len(d <> ds),20n),hi: N.le(U32.to_nat(k),416n),check: {U32.is_gt(k,400) == pos : Bool},
    power: {Nat.add(q,400n) == Nat.add(p,U32.to_nat(k)) : Nat},valid: Replay.digits(d <> ds)) ->
    Entry.Entry<base,sign,F.Sh.fixed(pos,F.Sh.chars(d <> ds),k),d <> ds,p,q>:
  match pos:
    case False{}:
      +le = Equal.trans(Bool,Nat.is_lt(400n,U32.to_nat(k)),U32.is_gt(k,400),False{},
        Equal.sym(Bool,U32.is_gt(k,400),Nat.is_lt(400n,U32.to_nat(k)),natural_gt(k,400)),check)
      small(base,cap,b,sign,d <> ds,k,p,q,word,bias,ascii,radix,ten,len,N.le_of_not_lt(400n,U32.to_nat(k),le),power,valid)
    case True{}:
      +lt = Equal.trans(Bool,Nat.is_lt(400n,U32.to_nat(k)),U32.is_gt(k,400),True{},
        Equal.sym(Bool,U32.is_gt(k,400),Nat.is_lt(400n,U32.to_nat(k)),natural_gt(k,400)),check)
      big(base,cap,b,sign,d,ds,k,p,q,word,bias,ascii,radix,ten,len,hi,lt,power,valid)
