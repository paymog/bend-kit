import Base
import ./f64.bend as F
import ./decimal-carry-chain-proof.bend as Carry
import ./decimal-add-proof.bend as Add
import ./decimal-large-shift-proof.bend as Width
import ./decimal-mul32-proof.bend as Mul
import ./decimal-fast-div10-proof.bend as D
import ./decimal-mul-columns-proof.bend as Col
import ./decimal-mul-word-proof.bend as Word
import ./decimal-nearest-proof.bend as W2
import ./decimal-quotient-word-proof.bend as W4
import ./decimal-whole-shift-proof.bend as Whole
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def upper(+cap: Nat,+h: Nat,+l: Nat,+x: Nat,+y: Nat,+c: Nat,+bc: Nat,+b: Nat,
    prior: {D.push(cap,bc,b) == Nat.add(Nat.add(Nat.add(l,x),y),c) : Nat}) ->
    {D.push(cap,Nat.add(h,bc),b) == Col.high_word(D.push(cap,h,l),x,y,c) : Nat}:
  +m = Nat.mul(h,cap)
  +v = Nat.add(Nat.add(l,x),y)
  +s = Nat.add(v,c)
  +first = Nat.add(m,D.push(cap,bc,b))
  +r = Nat.add(m,v)
  +q = Nat.add(m,Nat.add(l,x))
  +p = Nat.add(Nat.add(m,l),x)
  +out = Col.high_word(D.push(cap,h,l),x,y,c)
  +step = Equal.trans(Nat,r,Nat.add(q,y),Nat.add(p,y),Equal.sym(Nat,Nat.add(q,y),r,N.add_assoc(m,Nat.add(l,x),y)),
    Equal.cong(Nat,Nat,j => Nat.add(j,y),q,p,Equal.sym(Nat,p,q,N.add_assoc(m,l,x))))
  Equal.trans(Nat,D.push(cap,Nat.add(h,bc),b),first,out,Equal.sym(Nat,first,D.push(cap,Nat.add(h,bc),b),Col.prepend(cap,h,bc,b)),
    Equal.trans(Nat,first,Nat.add(m,s),out,Equal.cong(Nat,Nat,j => Nat.add(m,j),D.push(cap,bc,b),s,prior),
      Equal.trans(Nat,Nat.add(m,s),Nat.add(r,c),out,Equal.sym(Nat,Nat.add(r,c),Nat.add(m,s),N.add_assoc(m,v,c)),
        Equal.cong(Nat,Nat,j => Nat.add(j,c),r,Nat.add(p,y),step))))

def group(+cap: Nat,+a: U32,+b: U32,+c: U32,+d: U32) ->
    {W4.rank(F.W4{a,b,c,d},cap) == D.push(Nat.mul(cap,cap),W2.rank(cap,F.W2{a,b}),W2.rank(cap,F.W2{c,d})) : Nat}:
  Whole.group_two(cap,W2.rank(cap,F.W2{a,b}),U32.to_nat(c),U32.to_nat(d))

def packed(+cap: Nat,+h11: U32,+bc: U32,+b: U32,+c: U32,+d: U32,+hi: Nat,+value: Nat,
    word: {L.pow2(32n) == cap : Nat},+pair: {D.push(cap,Nat.add(U32.to_nat(h11),U32.to_nat(bc)),U32.to_nat(b)) == hi : Nat},
    +col: {value == D.push(Nat.mul(cap,cap),hi,W2.rank(cap,F.W2{c,d})) : Nat},limit: N.lt(value,Nat.mul(Nat.mul(cap,cap),Nat.mul(cap,cap)))) ->
    {W4.rank(F.W4{U32.add(h11,bc),b,c,d},cap) == value : Nat}:
  +wide = Nat.mul(cap,cap)
  +low = W2.rank(cap,F.W2{c,d})
  +out = D.push(wide,hi,low)
  +p = U32.to_nat(h11)
  +q = U32.to_nat(bc)
  +s = Nat.add(p,q)
  +h = U32.add(h11,bc)
  +pure = D.push(cap,s,U32.to_nat(b))
  +upper_ok = Word.high_fit(hi,low,wide,value,Equal.sym(Nat,value,out,col),limit)
  +room = Word.high_fit(s,U32.to_nat(b),cap,hi,pair,upper_ok)
  +sum = Word.plus(h11,bc,p,q,cap,word,{==},{==},room)
  +rank_hi = Equal.trans(Nat,W2.rank(cap,F.W2{h,b}),pure,hi,
    Equal.cong(Nat,Nat,j => D.push(cap,j,U32.to_nat(b)),U32.to_nat(h),s,sum),pair)
  Equal.trans(Nat,W4.rank(F.W4{h,b,c,d},cap),D.push(wide,W2.rank(cap,F.W2{h,b}),low),value,group(cap,h,b,c,d),
    Equal.trans(Nat,D.push(wide,W2.rank(cap,F.W2{h,b}),low),out,value,
      Equal.cong(Nat,Nat,j => D.push(wide,j,low),W2.rank(cap,F.W2{h,b}),hi,rank_hi),Equal.sym(Nat,value,out,col)))

def total(+cap: Nat,+h00: U32,+d: U32,+h01: U32,+l01: U32,+h10: U32,+l10: U32,+h11: U32,+l11: U32) -> Nat:
  Col.column(cap,Nat.mul(cap,cap),W2.rank(cap,F.W2{h00,d}),W2.rank(cap,F.W2{h01,l01}),W2.rank(cap,F.W2{h10,l10}),W2.rank(cap,F.W2{h11,l11}))

def final(+cap: Nat,+h00: U32,+d: U32,+h01: U32,+l01: U32,+h10: U32,+l10: U32,+h11: U32,+l11: U32,
    +c: U32,+cc: U32,+b12: U32,last: F.Limb,word: {L.pow2(32n) == cap : Nat},
    low_rank: {Carry.rank(cap,cc,c) == Col.middle(U32.to_nat(h00),U32.to_nat(l01),U32.to_nat(l10)) : Nat},
    high_rank: {Carry.rank(cap,U32.add(b12,Carry.carry(last)),Carry.digit(last)) == Nat.add(Nat.add(Nat.add(U32.to_nat(l11),U32.to_nat(h01)),U32.to_nat(h10)),U32.to_nat(cc)) : Nat},
    fit: N.lt(total(cap,h00,d,h01,l01,h10,l10,h11,l11),Nat.mul(Nat.mul(cap,cap),Nat.mul(cap,cap)))) ->
    {W4.rank(F.mul.sum6(d,c,h11,b12,last),cap) == total(cap,h00,d,h01,l01,h10,l10,h11,l11) : Nat}:
  F.Limb{+b,+b3} = last
  +s = U32.add(b12,b3)
  +p11 = W2.rank(cap,F.W2{h11,l11})
  +hi = Col.high_word(p11,U32.to_nat(h01),U32.to_nat(h10),U32.to_nat(cc))
  +res = total(cap,h00,d,h01,l01,h10,l10,h11,l11)
  +pair = upper(cap,U32.to_nat(h11),U32.to_nat(l11),U32.to_nat(h01),U32.to_nat(h10),U32.to_nat(cc),U32.to_nat(s),U32.to_nat(b),high_rank)
  +eq = Col.accumulate(cap,Nat.mul(cap,cap),W2.rank(cap,F.W2{h00,d}),W2.rank(cap,F.W2{h01,l01}),W2.rank(cap,F.W2{h10,l10}),p11,
    U32.to_nat(h00),U32.to_nat(d),U32.to_nat(h01),U32.to_nat(l01),U32.to_nat(h10),U32.to_nat(l10),U32.to_nat(cc),U32.to_nat(c),{==},{==},{==},{==},low_rank)
  packed(cap,h11,s,b,c,d,hi,res,word,pair,eq,fit)

def exact_words(+cap: Nat,+h00: U32,+d: U32,+h01: U32,+l01: U32,+h10: U32,+l10: U32,+h11: U32,+l11: U32,
    +word: {L.pow2(32n) == cap : Nat},fit: N.lt(total(cap,h00,d,h01,l01,h10,l10,h11,l11),Nat.mul(Nat.mul(cap,cap),Nat.mul(cap,cap)))) ->
    {W4.rank(F.mul.acc(F.W2{h00,d},F.W2{h01,l01},F.W2{h10,l10},F.W2{h11,l11}),cap) == total(cap,h00,d,h01,l01,h10,l10,h11,l11) : Nat}:
  +lo = F.Limb.add(h00,l01,0)
  +ls = Carry.digit(lo)
  +lc = Carry.carry(lo)
  +lo2 = F.Limb.add(ls,l10,0)
  +cc = U32.add(lc,Carry.carry(lo2))
  +c = Carry.digit(lo2)
  +low_rank = Carry.step(cap,ls,lc,Nat.add(U32.to_nat(h00),U32.to_nat(l01)),l10,1n,word,Carry.root(cap,h00,l01,word),Carry.carry_fit(h00,l01),{==})
  +hi = F.Limb.add(l11,h01,0)
  +hs = Carry.digit(hi)
  +hc = Carry.carry(hi)
  +hi2 = F.Limb.add(hs,h10,0)
  +bs = Carry.digit(hi2)
  +bc = U32.add(hc,Carry.carry(hi2))
  +first = Nat.add(U32.to_nat(l11),U32.to_nat(h01))
  +prev = Nat.add(first,U32.to_nat(h10))
  +pre_rank = Carry.step(cap,hs,hc,first,h10,1n,word,Carry.root(cap,l11,h01,word),Carry.carry_fit(l11,h01),{==})
  +pre_fit = Carry.step_bound(cap,hs,hc,h10,1n,word,Carry.carry_fit(l11,h01),{==})
  +high_rank = Carry.step(cap,bs,bc,prev,cc,2n,word,pre_rank,pre_fit,{==})
  final(cap,h00,d,h01,l01,h10,l10,h11,l11,c,cc,bc,F.Limb.add(bs,cc,0),word,low_rank,high_rank,fit)

def exact(+cap: Nat,p00: F.W2,p01: F.W2,p10: F.W2,p11: F.W2,word: {L.pow2(32n) == cap : Nat},
    fit: N.lt(Col.column(cap,Nat.mul(cap,cap),W2.rank(cap,p00),W2.rank(cap,p01),W2.rank(cap,p10),W2.rank(cap,p11)),Nat.mul(Nat.mul(cap,cap),Nat.mul(cap,cap)))) ->
    {W4.rank(F.mul.acc(p00,p01,p10,p11),cap) == Col.column(cap,Nat.mul(cap,cap),W2.rank(cap,p00),W2.rank(cap,p01),W2.rank(cap,p10),W2.rank(cap,p11)) : Nat}:
  match p00 p01 p10 p11:
    case F.W2{h00,d} F.W2{h01,l01} F.W2{h10,l10} F.W2{h11,l11}: exact_words(cap,h00,d,h01,l01,h10,l10,h11,l11,word,fit)

def wide(+half: Nat,+cap: Nat,+xh: U32,+xl: U32,+yh: U32,+yl: U32,+radix: Add.Radix<half,cap>) ->
    {W4.rank(F.mul.wide(xh,xl,yh,yl),cap) == Nat.mul(W2.rank(cap,F.W2{xh,xl}),W2.rank(cap,F.W2{yh,yl})) : Nat}:
  Add.Radix{_,+word,_,_} = radix
  +a = U32.to_nat(xh)
  +b = U32.to_nat(xl)
  +c = U32.to_nat(yh)
  +d = U32.to_nat(yl)
  +w = Nat.mul(cap,cap)
  +p = F.mul32(xl,yl)
  +q = F.mul32(xl,yh)
  +r = F.mul32(xh,yl)
  +s = F.mul32(xh,yh)
  +p0 = Nat.mul(b,d)
  +q0 = Nat.mul(b,c)
  +r0 = Nat.mul(a,d)
  +s0 = Nat.mul(a,c)
  +value = Nat.mul(W2.rank(cap,F.W2{xh,xl}),W2.rank(cap,F.W2{yh,yl}))
  +left = Col.column(cap,w,W2.rank(cap,p),W2.rank(cap,q),W2.rank(cap,r),W2.rank(cap,s))
  +right = Col.column(cap,w,p0,q0,r0,s0)
  +substitute = Mul.col_cong(cap,w,W2.rank(cap,p),W2.rank(cap,q),W2.rank(cap,r),W2.rank(cap,s),p0,q0,r0,s0,
    Mul.exact(half,cap,xl,yl,radix),Mul.exact(half,cap,xl,yh,radix),Mul.exact(half,cap,xh,yl,radix),Mul.exact(half,cap,xh,yh,radix))
  +rank = Equal.trans(Nat,left,right,value,substitute,Equal.sym(Nat,value,right,Mul.ordered_product(cap,w,a,b,c,d,{==})))
  +fit = D.lt_at(left,value,Nat.mul(w,w),rank,
    Word.product_fit(W2.rank(cap,F.W2{xh,xl}),W2.rank(cap,F.W2{yh,yl}),w,Width.push_room(cap,xh,xl,word),Width.push_room(cap,yh,yl,word)))
  Equal.trans(Nat,W4.rank(F.mul.wide(xh,xl,yh,yl),cap),left,value,exact(cap,p,q,r,s,word,fit),rank)
