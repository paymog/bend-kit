import Base
import ./f64.bend as F
import ./add-limb-sub-proof.bend as Limb
import ./add-sub-balance-proof.bend as B
import ./decimal-quotient-word-proof.bend as W
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-large-shift-proof.bend as Large
import ./decimal-wide-add-proof.bend as Wide
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def rank3(+base: Nat,+a: U32,+b: U32,+c: U32) -> Nat:
  W.push(base,W.push(base,U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c))

def rank2(+base: Nat,+a: U32,+b: U32) -> Nat:
  W.push(base,U32.to_nat(a),U32.to_nat(b))

def block(+base: Nat) -> Nat: Nat.mul(base,base)
def cube(+base: Nat) -> Nat: Nat.mul(block(base),base)

def transport(+x: Nat,+y: Nat,+z: Nat,+X: Nat,+Y: Nat,+Z: Nat,+b: Nat,+small: Nat,+cap: Nat,
    ex: {x == X : Nat},ey: {y == Y : Nat},ez: {z == Z : Nat},radix: {small == cap : Nat},cert: B.Relation(x,y,z,b,small)) -> B.Relation(X,Y,Z,b,cap):
  %radix : B.Relation(X,Y,Z,b,_)
  %ex : B.Relation(_,Y,Z,b,small)
  %ey : B.Relation(x,_,Z,b,small)
  %ez : B.Relation(x,y,_,b,small)
  cert

def third(+base: Nat,+x: U32,+y: U32,+z: U32,+a: U32,+b: U32,+c: U32,+d: U32,+e: U32,+f: U32,+in: Nat,+out: Nat,
    hi: {Nat.add(U32.to_nat(x),Nat.mul(out,base)) == Nat.add(Nat.add(U32.to_nat(y),in),U32.to_nat(z)) : Nat},
    lo: B.Relation(rank2(base,a,b),rank2(base,c,d),rank2(base,e,f),in,block(base))) ->
    B.Relation(rank3(base,x,a,b),rank3(base,y,c,d),rank3(base,z,e,f),out,cube(base)):
  +ax = U32.to_nat(x)
  +ay = U32.to_nat(y)
  +az = U32.to_nat(z)
  +p = block(base)
  +lx = rank2(base,a,b)
  +ly = rank2(base,c,d)
  +lz = rank2(base,e,f)
  transport(Nat.add(Nat.mul(ax,p),lx),Nat.add(Nat.mul(ay,p),ly),Nat.add(Nat.mul(az,p),lz),rank3(base,x,a,b),rank3(base,y,c,d),rank3(base,z,e,f),out,Nat.mul(base,p),cube(base),
    Equal.sym(Nat,rank3(base,x,a,b),Nat.add(Nat.mul(ax,p),lx),Whole.group_two(base,ax,U32.to_nat(a),U32.to_nat(b))),
    Equal.sym(Nat,rank3(base,y,c,d),Nat.add(Nat.mul(ay,p),ly),Whole.group_two(base,ay,U32.to_nat(c),U32.to_nat(d))),
    Equal.sym(Nat,rank3(base,z,e,f),Nat.add(Nat.mul(az,p),lz),Whole.group_two(base,az,U32.to_nat(e),U32.to_nat(f))),
    N.mul_comm(base,p),B.lift(base,p,ax,ay,az,lx,ly,lz,in,out,hi,lo))

def fourth(+base: Nat,+x: U32,+y: U32,+z: U32,+a: U32,+b: U32,+c: U32,+d: U32,+e: U32,+f: U32,+g: U32,+h: U32,+i: U32,+in: Nat,+out: Nat,
    hi: {Nat.add(U32.to_nat(x),Nat.mul(out,base)) == Nat.add(Nat.add(U32.to_nat(y),in),U32.to_nat(z)) : Nat},
    lo: B.Relation(rank3(base,a,b,c),rank3(base,d,e,f),rank3(base,g,h,i),in,cube(base))) ->
    B.Relation(W.rank(F.W4{x,a,b,c},base),W.rank(F.W4{y,d,e,f},base),W.rank(F.W4{z,g,h,i},base),out,Wide.capacity(base)):
  +ax = U32.to_nat(x)
  +ay = U32.to_nat(y)
  +az = U32.to_nat(z)
  +p = cube(base)
  +lx = rank3(base,a,b,c)
  +ly = rank3(base,d,e,f)
  +lz = rank3(base,g,h,i)
  transport(Nat.add(Nat.mul(ax,p),lx),Nat.add(Nat.mul(ay,p),ly),Nat.add(Nat.mul(az,p),lz),W.rank(F.W4{x,a,b,c},base),W.rank(F.W4{y,d,e,f},base),W.rank(F.W4{z,g,h,i},base),out,Nat.mul(base,p),Wide.capacity(base),
    Equal.sym(Nat,W.rank(F.W4{x,a,b,c},base),Nat.add(Nat.mul(ax,p),lx),Large.group_three(base,ax,U32.to_nat(a),U32.to_nat(b),U32.to_nat(c))),
    Equal.sym(Nat,W.rank(F.W4{y,d,e,f},base),Nat.add(Nat.mul(ay,p),ly),Large.group_three(base,ay,U32.to_nat(d),U32.to_nat(e),U32.to_nat(f))),
    Equal.sym(Nat,W.rank(F.W4{z,g,h,i},base),Nat.add(Nat.mul(az,p),lz),Large.group_three(base,az,U32.to_nat(g),U32.to_nat(h),U32.to_nat(i))),
    {==},B.lift(base,p,ax,ay,az,lx,ly,lz,in,out,hi,lo))

def rank_fit(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,word: {L.pow2(32n) == base : Nat}) ->
    N.lt(W.rank(F.W4{a,b,c,d},base),Wide.capacity(base)):
  +s = block(base)
  +x = Nat.mul(s,s)
  +y = Nat.mul(cube(base),base)
  +eq = Equal.trans(Nat,x,y,Wide.capacity(base),Equal.sym(Nat,y,x,N.mul_assoc(s,base,base)),N.mul_comm(cube(base),base))
  %eq : N.lt(W.rank(F.W4{a,b,c,d},base),_)
  Large.rank_bound(base,a,b,c,d,word)

def OrderedDifference(+base: Nat,+x: F.W4,+y: F.W4,+r: F.W4) -> Type:
  N.le(W.rank(y,base),W.rank(x,base)) -> {W.rank(x,base) == Nat.add(W.rank(y,base),W.rank(r,base)) : Nat}

def finish(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,+e: U32,+f: U32,+g: U32,+h: U32,+rb: U32,+rc: U32,+rd: U32,+carry: U32,+limb: F.Limb,
    word: {L.pow2(32n) == base : Nat},low: B.Relation(rank3(base,b,c,d),rank3(base,f,g,h),rank3(base,rb,rc,rd),U32.to_nat(carry),cube(base)),
    high: Limb.Diff<base,U32.to_nat(a),U32.to_nat(e),U32.to_nat(carry),limb>) -> OrderedDifference(base,F.W4{a,b,c,d},F.W4{e,f,g,h},F.W4.sub.a(rd,rc,rb,limb)):
  Limb.Diff{+ra,+borrow,same,bit,bal} = high
  %Equal.sym(F.Limb,limb,F.Limb{ra,borrow},same) : OrderedDifference(base,F.W4{a,b,c,d},F.W4{e,f,g,h},F.W4.sub.a(rd,rc,rb,_))
  order => B.no_wrap(W.rank(F.W4{a,b,c,d},base),W.rank(F.W4{e,f,g,h},base),W.rank(F.W4{ra,rb,rc,rd},base),Wide.capacity(base),U32.to_nat(borrow),bit,order,
    rank_fit(base,ra,rb,rc,rd,word),fourth(base,a,e,ra,b,c,d,f,g,h,rb,rc,rd,U32.to_nat(carry),U32.to_nat(borrow),bal,low))

def second(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,+e: U32,+f: U32,+g: U32,+h: U32,+rc: U32,+rd: U32,+carry: U32,+limb: F.Limb,
    +word: {L.pow2(32n) == base : Nat},low: B.Relation(rank2(base,c,d),rank2(base,g,h),rank2(base,rc,rd),U32.to_nat(carry),block(base)),
    high: Limb.Diff<base,U32.to_nat(b),U32.to_nat(f),U32.to_nat(carry),limb>) -> OrderedDifference(base,F.W4{a,b,c,d},F.W4{e,f,g,h},F.W4.sub.b(a,e,rd,rc,limb)):
  Limb.Diff{+rb,+borrow,same,bit,bal} = high
  %Equal.sym(F.Limb,limb,F.Limb{rb,borrow},same) : OrderedDifference(base,F.W4{a,b,c,d},F.W4{e,f,g,h},F.W4.sub.b(a,e,rd,rc,_))
  finish(base,a,b,c,d,e,f,g,h,rb,rc,rd,borrow,F.Limb.sub(a,e,borrow),word,
    third(base,b,f,rb,c,d,g,h,rc,rd,U32.to_nat(carry),U32.to_nat(borrow),bal,low),Limb.exact(base,a,e,borrow,word,bit))

def third_word(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,+e: U32,+f: U32,+g: U32,+h: U32,+rd: U32,+carry: U32,+limb: F.Limb,
    +word: {L.pow2(32n) == base : Nat},low: B.Relation(U32.to_nat(d),U32.to_nat(h),U32.to_nat(rd),U32.to_nat(carry),base),
    high: Limb.Diff<base,U32.to_nat(c),U32.to_nat(g),U32.to_nat(carry),limb>) -> OrderedDifference(base,F.W4{a,b,c,d},F.W4{e,f,g,h},F.W4.sub.c(a,b,e,f,rd,limb)):
  Limb.Diff{+rc,+borrow,same,bit,bal} = high
  %Equal.sym(F.Limb,limb,F.Limb{rc,borrow},same) : OrderedDifference(base,F.W4{a,b,c,d},F.W4{e,f,g,h},F.W4.sub.c(a,b,e,f,rd,_))
  second(base,a,b,c,d,e,f,g,h,rc,rd,borrow,F.Limb.sub(b,f,borrow),word,
    B.lift(base,base,U32.to_nat(c),U32.to_nat(g),U32.to_nat(rc),U32.to_nat(d),U32.to_nat(h),U32.to_nat(rd),U32.to_nat(carry),U32.to_nat(borrow),bal,low),Limb.exact(base,b,f,borrow,word,bit))

def entry(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,+e: U32,+f: U32,+g: U32,+h: U32,+limb: F.Limb,
    +word: {L.pow2(32n) == base : Nat},low: Limb.Diff<base,U32.to_nat(d),U32.to_nat(h),0n,limb>) -> OrderedDifference(base,F.W4{a,b,c,d},F.W4{e,f,g,h},F.W4.sub.d(a,b,c,e,f,g,limb)):
  Limb.Diff{+rd,+borrow,same,bit,bal} = low
  %Equal.sym(F.Limb,limb,F.Limb{rd,borrow},same) : OrderedDifference(base,F.W4{a,b,c,d},F.W4{e,f,g,h},F.W4.sub.d(a,b,c,e,f,g,_))
  third_word(base,a,b,c,d,e,f,g,h,rd,borrow,F.Limb.sub(c,g,borrow),word,
    (%N.add_zero(U32.to_nat(h)) : {Nat.add(U32.to_nat(d),Nat.mul(U32.to_nat(borrow),base)) == Nat.add(_,U32.to_nat(rd)) : Nat}; bal),
    Limb.exact(base,c,g,borrow,word,bit))

def exact(+base: Nat,+x: F.W4,+y: F.W4,+word: {L.pow2(32n) == base : Nat}) -> OrderedDifference(base,x,y,F.W4.sub(x,y)):
  match x y:
    case F.W4{+a,+b,+c,+d} F.W4{+e,+f,+g,+h}:
      entry(base,a,b,c,d,e,f,g,h,F.Limb.sub(d,h,0),word,Limb.exact(base,d,h,0,word,{==}))
