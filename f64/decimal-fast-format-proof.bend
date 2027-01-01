import Base
import ./f64.bend as F
import ./decimal-add-proof.bend as Add
import ./decimal-estimate-word-proof.bend as Estimate
import ./decimal-fast-digits-proof.bend as Digits
import ./decimal-fix-proof.bend as Fix
import ./decimal-generator-proof.bend as Gen
import ./decimal-limb-proof.bend as Big
import ./decimal-nearest-proof.bend as W
import ./decimal-printer-band-proof.bend as Index
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-render-balance-proof.bend as Balance
import ./decimal-render-fallback-proof.bend as Render
import ./decimal-render-fixed-proof.bend as Fixed
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-render-rational-proof.bend as Rat
import ./decimal-render-shape-proof.bend as Shape
import ./decimal-render-value-proof.bend as Value
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-midpoint-transfer-proof.bend as Transfer
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def words(+len: Nat,+ix: U32) -> U32: U32.sub(U32.add(U32.from_nat(len),750),ix)
def digits(+w: F.W2) -> List<&2,U32>: F.Fast.digits(20n,F.Fast.div10(w),Nil{})
def plus(+i: U32) -> Nat: Offset.plus(i,350)
def minus(+i: U32) -> Nat: Offset.minus(i,350)
def ratio_num(+i: U32,+v: Nat) -> Nat: Nat.mul(v,Balance.power(minus(i)))
def ratio_den(+i: U32) -> Nat: Balance.power(plus(i))

def add_known(+w: U32,+before: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},+input: {U32.to_nat(w) == before : Nat},
    room: N.lt(Nat.add(before,750n),cap)) -> {U32.to_nat(U32.add(w,750)) == Nat.add(before,750n) : Nat}:
  +x = U32.to_nat(w)
  +y = Nat.add(x,750n)
  +z = Nat.add(before,750n)
  +fit : N.lt(y,cap) = (%Equal.sym(Nat,x,before,input) : N.lt(Nat.add(_,750n),cap); room)
  Equal.trans(Nat,U32.to_nat(U32.add(w,750)),y,z,Estimate.add_rank(w,750,750n,cap,word,{==},fit),
    Equal.cong(Nat,Nat,j => Nat.add(j,750n),x,before,input))

def subtract_at(+i: U32,+sum: U32,+n: Nat,+rank: {U32.to_nat(sum) == Nat.add(n,750n) : Nat},
    room: N.le(U32.to_nat(i),750n)) -> {Nat.add(U32.to_nat(U32.sub(sum,i)),U32.to_nat(i)) == Nat.add(n,750n) : Nat}:
  +x = U32.to_nat(sum)
  +y = Nat.add(n,750n)
  +v = U32.to_nat(i)
  +fit : N.le(v,x) = (%Equal.sym(Nat,x,y,rank) : N.le(v,_); N.le_trans(v,750n,y,room,N.le_add_left(750n,n)))
  Equal.trans(Nat,Nat.add(U32.to_nat(U32.sub(sum,i)),v),x,y,Offset.difference(sum,i,fit),rank)

def cursor_rank(+n: Nat,+i: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+len: N.le(n,20n),room: N.le(U32.to_nat(i),750n)) ->
    {Nat.add(U32.to_nat(words(n,i)),U32.to_nat(i)) == Nat.add(n,750n) : Nat}:
  +w = U32.from_nat(n)
  +fit = Index.word_fit(n,cap,word,N.le_trans(n,20n,2099n,len,{==}))
  +sum = Nat.add(n,750n)
  subtract_at(i,U32.add(w,750),n,add_known(w,n,cap,word,L.u32_to_from_nat(n,Big.below_word(n,cap,word,fit)),
    Index.word_fit(sum,cap,word,N.le_trans(sum,770n,2099n,N.add_le_add_right(n,20n,750n,len),{==}))),room)

def cursor_high(+k: Nat,+i: Nat,+n: Nat,rank: {Nat.add(k,i) == Nat.add(n,750n) : Nat},
    room: N.le(Nat.add(n,750n),Nat.add(714n,i))) -> N.le(k,714n):
  Equal.trans(Bool,Nat.is_le(k,714n),Nat.is_le(Nat.add(k,i),Nat.add(714n,i)),True{},N.add_le_add_iff_right(k,714n,i),
    Fixed.le_at(Nat.add(k,i),Nat.add(n,750n),Nat.add(714n,i),rank,room))

def ledger(+a: Nat,+b: Nat,+k: Nat,+i: Nat,+n: Nat,offset: {Nat.add(a,350n) == Nat.add(b,i) : Nat},
    moved: {Nat.add(k,i) == Nat.add(n,750n) : Nat}) -> {Nat.add(Nat.add(b,n),400n) == Nat.add(a,k) : Nat}:
  +s = Nat.add(n,400n)
  +x = Nat.add(Nat.add(b,n),400n)
  +y = Nat.add(b,s)
  +z = Nat.add(s,b)
  +out = Nat.add(a,k)
  +r = Nat.add(b,i)
  +p = Nat.add(a,350n)
  +t = Nat.add(k,i)
  +r0 = Nat.add(s,350n)
  +end = Equal.trans(Nat,t,Nat.add(n,750n),r0,moved,Equal.sym(Nat,r0,Nat.add(n,Nat.add(400n,350n)),N.add_assoc(n,400n,350n)))
  Equal.trans(Nat,x,y,out,N.add_assoc(b,n,400n),Equal.trans(Nat,y,z,out,N.add_comm(b,s),
    Equal.sym(Nat,out,z,Balance.balance_at(a,b,k,s,350n,i,Equal.sym(Nat,p,r,offset),end))))

def power_ledger(+n: Nat,+i: U32,+k: U32,offset: Offset.Offset<i,350,U32.is_ge(i,350)>,
    rank: {Nat.add(U32.to_nat(k),U32.to_nat(i)) == Nat.add(n,750n) : Nat}) ->
    {Nat.add(Nat.add(minus(i),n),400n) == Nat.add(plus(i),U32.to_nat(k)) : Nat}:
  Offset.Offset{split,_,_} = offset
  ledger(plus(i),minus(i),U32.to_nat(k),U32.to_nat(i),n,split,rank)

def positive(ds: List<&2,U32>,+v: Nat,rank: {Gen.digits(ds) == v : Nat},nonzero: N.lt(0n,v)) -> N.lt(0n,Shape.len(ds)):
  match ds:
    case Nil{}: %Equal.sym(Nat,0n,v,rank) : N.lt(0n,_); nonzero
    case Con{_,_}: {==}

def numerator_rank(+ds: List<&2,U32>,+a: Nat,+v: Nat,rank: {Gen.digits(ds) == v : Nat}) ->
    {Rat.source_num(ds,Nat.add(a,Shape.len(ds))) == Nat.mul(Nat.mul(v,Balance.power(a)),Gen.grid(ds)) : Nat}:
  +c = Gen.digits(ds)
  +n = Shape.len(ds)
  +g = Gen.grid(ds)
  +f = Balance.power(a)
  +h = Balance.power(n)
  +start = Rat.source_num(ds,Nat.add(a,n))
  +x = Nat.mul(Nat.mul(c,f),h)
  +y = Nat.mul(Nat.mul(v,f),h)
  +out = Nat.mul(Nat.mul(v,f),g)
  Equal.trans(Nat,start,x,out,Equal.sym(Nat,x,start,Balance.times(c,a,n)),
    Equal.trans(Nat,x,y,out,Equal.cong(Nat,Nat,j => Nat.mul(Nat.mul(j,f),h),c,v,rank),
      Equal.cong(Nat,Nat,j => Nat.mul(Nat.mul(v,f),j),h,g,Equal.sym(Nat,g,h,Value.grid_length(ds)))))

def cross(+a: Nat,+b: Nat,+c: Nat,+g: Nat,eq: {c == Nat.mul(a,g) : Nat}) ->
    {Nat.mul(c,b) == Nat.mul(a,Nat.mul(b,g)) : Nat}:
  +x = Nat.mul(Nat.mul(a,g),b)
  +y = Nat.mul(Nat.mul(a,b),g)
  +out = Nat.mul(a,Nat.mul(b,g))
  Equal.trans(Nat,Nat.mul(c,b),x,out,Equal.cong(Nat,Nat,j => Nat.mul(j,b),c,Nat.mul(a,g),eq),
    Equal.trans(Nat,x,y,out,Transfer.swap(a,g,b),N.mul_assoc(a,b,g)))

def source(+i: U32,+ds: List<&2,U32>,+v: Nat,+even: Bool,+cell: Sc.Ratio,
    rank: {Gen.digits(ds) == v : Nat},inside: Mid.rational_at(even,cell,ratio_num(i,v),ratio_den(i))) ->
    Mid.rational_at(even,cell,Rat.source_num(ds,Nat.add(minus(i),Shape.len(ds))),Rat.source_den(ds,plus(i))):
  +p = plus(i)
  +q = Nat.add(minus(i),Shape.len(ds))
  +new_n = Rat.source_num(ds,q)
  Render.in_cell(cell,even,ratio_num(i,v),ratio_den(i),new_n,Rat.source_den(ds,p),Render.power_pos(p),Render.source_pos(ds,p),
    cross(ratio_num(i,v),ratio_den(i),new_n,Gen.grid(ds),numerator_rank(ds,minus(i),v,rank)),inside)

def rendered(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+i: U32,+ds: List<&2,U32>,+v: Nat,+even: Bool,+cell: Sc.Ratio,
    +word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),radix: Fix.Radix<base,cap>,ten: N.le(10n,base),
    lo: N.le(U32.to_nat(i),750n),hi: N.le(Nat.add(Shape.len(ds),750n),Nat.add(714n,U32.to_nat(i))),
    pos: N.lt(0n,v),printed: Digits.Digits<20n,v,ds>,inside: Mid.rational_at(even,cell,ratio_num(i,v),ratio_den(i))) ->
    Render.Reader<base,sign,Render.render(ds,words(Shape.len(ds),i)),even,cell>:
  Digits.Digits{+rank,+len,valid} = printed
  +n = Shape.len(ds)
  +k = words(n,i)
  +p = plus(i)
  +q = Nat.add(minus(i),n)
  +exact = cursor_rank(n,i,cap,word,len,lo)
  Render.reader(base,sign,Render.render(ds,k),ds,p,q,even,cell,
    Render.entry(ds,base,cap,b,sign,k,p,q,word,bias,ascii,radix,ten,positive(ds,v,rank,pos),len,
      cursor_high(U32.to_nat(k),U32.to_nat(i),n,exact,hi),power_ledger(n,i,k,Offset.exact(i,350),exact),valid),source(i,ds,v,even,cell,rank,inside))

def exact(+base: Nat,+cap: Nat,+b: Nat,+sign: Bool,+i: U32,+w: F.W2,+even: Bool,+cell: Sc.Ratio,
    word: {L.pow2(32n) == cap : Nat},bias: {L.pow2(30n) == b : Nat},ascii: N.lt(58n,cap),+radix: Fix.Radix<base,cap>,add: Add.Radix<base,cap>,+ten: N.le(10n,base),
    lo: N.le(U32.to_nat(i),750n),hi: N.le(Nat.add(Shape.len(digits(w)),750n),Nat.add(714n,U32.to_nat(i))),
    pos: N.lt(0n,W.rank(cap,w)),inside: Mid.rational_at(even,cell,ratio_num(i,W.rank(cap,w)),ratio_den(i))) ->
    Render.Reader<base,sign,F.Fast.format(w,i),even,cell>:
  rendered(base,cap,b,sign,i,digits(w),W.rank(cap,w),even,cell,word,bias,ascii,radix,ten,lo,hi,pos,Digits.exact(base,cap,w,radix,add,ten),inside)
