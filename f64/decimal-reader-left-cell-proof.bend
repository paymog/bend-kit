import Base
import ./f64.bend as F
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-round-cell-proof.bend as Native
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-retained-proof.bend as Scale
import ./decimal-reader-finish-proof.bend as Finish
import ./decimal-nearest-proof.bend as Near
import ./decimal-quotient-word-proof.bend as W
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-large-shift-proof.bend as Large
import ./round-increment-proof.bend as Inc
import ./round-even-proof.bend as Even
import ./round-remainder-proof.bend as Rem
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def compare_at(c: Cmp,+a: Nat,+b: Nat,+f: Nat,pos: N.lt(0n,f),cmp: {Nat.cmp(a,b) == c : Cmp}) ->
    {Nat.cmp(Nat.mul(a,f),Nat.mul(b,f)) == c : Cmp}:
  match c:
    case LT{}:
      +p = Nat.mul(a,f)
      +q = Nat.mul(b,f)
      Rem.lt_tag(Nat.cmp(p,q),Scale.scale_strict(a,b,f,pos,Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(a,b),LT{},cmp)))
    case EQ{}:
      %Equal.sym(Nat,a,b,Rem.eq_cmp(a,b,cmp)) : {Nat.cmp(Nat.mul(_,f),Nat.mul(b,f)) == EQ{} : Cmp}
      Rem.reflex(Nat.mul(b,f))
    case GT{}:
      Rem.gt_rev(Nat.mul(b,f),Nat.mul(a,f),Scale.scale_strict(b,a,f,pos,Rem.reverse_lt(a,b,cmp)))

def compare(+a: Nat,+b: Nat,+f: Nat,pos: N.lt(0n,f)) ->
    {Nat.cmp(Nat.mul(a,f),Nat.mul(b,f)) == Nat.cmp(a,b) : Cmp}:
  compare_at(Nat.cmp(a,b),a,b,f,pos,{==})

def exact(+q: Nat,+m: Nat,+lo: Nat,+half: Nat,+factor: Nat,+d: Nat,+r: Nat,+sticky: Bool,
    +fp: N.lt(0n,factor),dp: N.lt(0n,d),hp: N.lt(0n,half),small: N.lt(lo,Nat.double(half)),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    cell: Cell.Cell(Bool.not(Cell.odd(m)),m,
      Nat.double(Nat.add(Nat.mul(q,Nat.double(Nat.mul(half,d))),Nat.add(Nat.mul(lo,d),r))),Nat.double(Nat.mul(half,d)))) ->
    {Nat.add(q,L.scale(Even.nearest(Nat.cmp(Nat.mul(lo,factor),Nat.mul(half,factor)),False{},Cell.odd(q),sticky),1n)) == m : Nat}:
  %Equal.sym(Cmp,Nat.cmp(Nat.mul(lo,factor),Nat.mul(half,factor)),Nat.cmp(lo,half),compare(lo,half,factor,fp)) :
    {Nat.add(q,L.scale(Even.nearest(_,False{},Cell.odd(q),sticky),1n)) == m : Nat}
  Grid.exact(q,m,lo,half,d,r,sticky,dp,hp,small,fit,loss,cell)

def scaled_split(+q: Nat,+z: Nat,+r: Nat,+f: Nat) ->
    {Nat.mul(Nat.add(Nat.mul(q,z),r),f) == Nat.add(Nat.mul(q,Nat.mul(z,f)),Nat.mul(r,f)) : Nat}:
  +p = Nat.mul(q,z)
  %N.mul_assoc(q,z,f) :
    {Nat.mul(Nat.add(p,r),f) == Nat.add(_,Nat.mul(r,f)) : Nat}
  N.add_mul(p,r,f)

def with_divisor(+p: Nat,+a: Nat) ->
    &q: Nat -> &r: Nat -> {Nat.add(Nat.mul(q,1n+p),r) == a : Nat} & N.lt(r,1n+p):
  +q = Nat.div(a,1n+p)
  +r = Nat.mod(a,1n+p)
  +balance : {Nat.add(Nat.mul(q,1n+p),r) == a : Nat} = (
    %Equal.sym(Nat,Nat.mul(q,1n+p),Nat.mul(1n+p,q),N.mul_comm(q,1n+p)) : {Nat.add(_,r) == a : Nat}
    N.div_add_mod(a,1n+p))
  (q,r,balance,N.mod_lt(a,p))

def split_at(z: Nat,+a: Nat,pos: N.lt(0n,z)) ->
    &q: Nat -> &r: Nat -> {Nat.add(Nat.mul(q,z),r) == a : Nat} & N.lt(r,z):
  match z:
    case 0n: Empty.absurd((&q: Nat -> &r: Nat -> {Nat.add(Nat.mul(q,0n),r) == a : Nat} & N.lt(r,0n)),N.lt_zero(0n,pos))
    case 1n+p: with_divisor(p,a)

type Matched<-q: Nat,-low: Nat,-n: Nat,-half: Nat,-factor: Nat> is Type:
  Matched{lo: Nat,restored: {Nat.mul(lo,factor) == low : Nat},fit: N.lt(lo,Nat.double(half)),
    split: {Nat.add(Nat.mul(q,Nat.double(half)),lo) == n : Nat}}

def pair_at(+q: Nat,+l: Nat,+n: Nat,+half: Nat,+f: Nat,+k: Nat,+r: Nat,+positive: N.lt(0n,Nat.mul(Nat.double(half),f)),
    +lf: N.lt(l,Nat.mul(Nat.double(half),f)),+bound: N.lt(r,Nat.double(half)),+scaled_bound: N.lt(Nat.mul(r,f),Nat.mul(Nat.double(half),f)),
    +pair: {Nat.add(Nat.mul(q,Nat.mul(Nat.double(half),f)),l) == Nat.mul(n,f) : Nat},
    +scale: {Nat.add(Nat.mul(k,Nat.mul(Nat.double(half),f)),Nat.mul(r,f)) == Nat.mul(n,f) : Nat},
    split: {Nat.add(Nat.mul(k,Nat.double(half)),r) == n : Nat}) -> Matched<q,l,n,half,f>:
  +span = Nat.mul(Nat.double(half),f)
  +v = Nat.mul(n,f)
  +dq = Nat.div(v,span)
  +dr = Nat.mod(v,span)
  +q_eq = Equal.trans(Nat,q,dq,k,L.div_unique(span,q,l,v,positive,lf,pair),
    Equal.sym(Nat,k,dq,L.div_unique(span,k,Nat.mul(r,f),v,positive,scaled_bound,scale)))
  +r_eq = Equal.trans(Nat,Nat.mul(r,f),dr,l,L.mod_unique(k,Nat.mul(r,f),v,span,scaled_bound,scale),
    Equal.sym(Nat,l,dr,L.mod_unique(q,l,v,span,lf,pair)))
  Matched{r,r_eq,bound,(%Equal.sym(Nat,q,k,q_eq) : {Nat.add(Nat.mul(_,Nat.double(half)),r) == n : Nat}; split)}

def from_small(+q: Nat,+l: Nat,+n: Nat,+half: Nat,+f: Nat,+hp: N.lt(0n,half),+fp: N.lt(0n,f),
    +lf: N.lt(l,Nat.mul(Nat.double(half),f)),pair: {Nat.add(Nat.mul(q,Nat.mul(Nat.double(half),f)),l) == Nat.mul(n,f) : Nat},
    small: (&k: Nat -> &r: Nat -> {Nat.add(Nat.mul(k,Nat.double(half)),r) == n : Nat} & N.lt(r,Nat.double(half)))) ->
    Matched<q,l,n,half,f>:
  (+k,t) = small
  (+r,s) = t
  (+split,+bound) = s
  +z = Nat.double(half)
  +u = Nat.mul(Nat.add(Nat.mul(k,z),r),f)
  +v = Nat.add(Nat.mul(k,Nat.mul(z,f)),Nat.mul(r,f))
  +eq = Equal.trans(Nat,v,u,Nat.mul(n,f),Equal.sym(Nat,u,v,scaled_split(k,z,r,f)),
    Equal.cong(Nat,Nat,t => Nat.mul(t,f),Nat.add(Nat.mul(k,z),r),n,split))
  pair_at(q,l,n,half,f,k,r,Grid.mul_pos(z,f,N.double_lt_double(0n,half,hp),fp),
    lf,bound,Scale.scale_strict(r,z,f,fp,bound),pair,eq,split)

def unscale(+q: Nat,+l: Nat,+n: Nat,+half: Nat,+f: Nat,+hp: N.lt(0n,half),fp: N.lt(0n,f),
    lf: N.lt(l,Nat.mul(Nat.double(half),f)),pair: {Nat.add(Nat.mul(q,Nat.mul(Nat.double(half),f)),l) == Nat.mul(n,f) : Nat}) ->
    Matched<q,l,n,half,f>:
  from_small(q,l,n,half,f,hp,fp,lf,pair,split_at(Nat.double(half),n,N.double_lt_double(0n,half,hp)))

def finish_cell(+q: Nat,+low: Nat,+n: Nat,+half: Nat,+f: Nat,+m: Nat,+d: Nat,+r: Nat,+sticky: Bool,
    hp: N.lt(0n,half),fp: N.lt(0n,f),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    cell: Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(Nat.add(Nat.mul(n,d),r)),Nat.double(Nat.mul(half,d))),
    matched: Matched<q,low,n,half,f>) ->
    {Nat.add(q,L.scale(Even.nearest(Nat.cmp(low,Nat.mul(half,f)),False{},Cell.odd(q),sticky),1n)) == m : Nat}:
  Matched{+lo,restored,small,split} = matched
  +h = Nat.double(Nat.mul(half,d))
  +amount = Nat.add(Nat.mul(q,h),Nat.add(Nat.mul(lo,d),r))
  +inside : Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(amount),h) = (
    %Native.rebase(q,lo,half,d,r) : Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(_),h)
    %Equal.sym(Nat,Nat.add(Nat.mul(q,Nat.double(half)),lo),n,split) :
      Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(Nat.add(Nat.mul(_,d),r)),h)
    cell)
  %restored : {Nat.add(q,L.scale(Even.nearest(Nat.cmp(_,Nat.mul(half,f)),False{},Cell.odd(q),sticky),1n)) == m : Nat}
  exact(q,m,lo,half,f,d,r,sticky,fp,dp,hp,small,fit,loss,inside)

def aligned_grid(+base: Nat,+half_word: Nat,+top: U32,+bottom: U32,+rem_hi: U32,+rem_lo: U32,+sticky: Bool,
    +m: Nat,+n: Nat,+h: Nat,+f: Nat,+d: Nat,+r: Nat,+word: {L.pow2(32n) == base : Nat},radix: {Nat.double(half_word) == base : Nat},
    +scale: {Nat.mul(h,f) == Nat.mul(half_word,base) : Nat},rank: {W.rank(F.W4{top,bottom,rem_hi,rem_lo},base) == Nat.mul(n,f) : Nat},
    +hp: N.lt(0n,h),+fp: N.lt(0n,f),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    cell: Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(Nat.add(Nat.mul(n,d),r)),Nat.double(Nat.mul(h,d)))) ->
    {Nat.add(Inc.decode(base,F.W2{top,bottom}),L.scale(Even.nearest(Nat.cmp(Rem.value(base,U32.to_nat(rem_hi),U32.to_nat(rem_lo)),
      Nat.mul(half_word,base)),False{},Cell.odd(Inc.decode(base,F.W2{top,bottom})),sticky),1n)) == m : Nat}:
  +q = Inc.decode(base,F.W2{top,bottom})
  +low = Rem.value(base,U32.to_nat(rem_hi),U32.to_nat(rem_lo))
  +full = W.rank(F.W4{top,bottom,rem_hi,rem_lo},base)
  +half = Nat.mul(half_word,base)
  +span = Nat.mul(base,base)
  +pow = Nat.mul(Nat.double(h),f)
  +sized : {span == pow : Nat} =
    Equal.trans(Nat,span,Nat.double(half),pow,Equal.sym(Nat,Nat.double(half),span,Native.rest_span(base,half_word,radix)),
      Equal.trans(Nat,Nat.double(half),Nat.double(Nat.mul(h,f)),pow,
        Equal.cong(Nat,Nat,Nat.double,half,Nat.mul(h,f),Equal.sym(Nat,Nat.mul(h,f),half,scale)),N.double_mul(h,f)))
  +bound : N.lt(low,pow) = (%sized : N.lt(low,_); Large.push_room(base,rem_hi,rem_lo,word))
  +pair : {Nat.add(Nat.mul(q,pow),low) == Nat.mul(n,f) : Nat} = (
    %sized : {Nat.add(Nat.mul(q,_),low) == Nat.mul(n,f) : Nat}
    Equal.trans(Nat,Nat.add(Nat.mul(q,span),low),full,Nat.mul(n,f),
      Equal.sym(Nat,full,Nat.add(Nat.mul(q,span),low),Whole.group_two(base,q,U32.to_nat(rem_hi),U32.to_nat(rem_lo))),rank))
  %scale : {Nat.add(q,L.scale(Even.nearest(Nat.cmp(low,_),False{},Cell.odd(q),sticky),1n)) == m : Nat}
  finish_cell(q,low,n,h,f,m,d,r,sticky,hp,fp,dp,fit,loss,cell,unscale(q,low,n,h,f,hp,fp,bound,pair))

def packed(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+target: F.W2,w: F.W4,+sticky: Bool,
    +n: Nat,+h: Nat,+f: Nat,+d: Nat,+r: Nat,+word: {L.pow2(32n) == base : Nat},+radix: {Nat.double(half) == base : Nat},
    half_cert: Native.Half<half>,scaled_half: {Nat.mul(h,f) == Nat.mul(half,base) : Nat},rank: {W.rank(w,base) == Nat.mul(n,f) : Nat},
    hp: N.lt(0n,h),fp: N.lt(0n,f),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    cell: Cell.Cell(Bool.not(Cell.odd(Inc.decode(base,target))),Inc.decode(base,target),Nat.double(Nat.add(Nat.mul(n,d),r)),Nat.double(Nat.mul(h,d))),
    rounded: Scale.Rounded(s,e,sticky,base,lim,w)) ->
    {F.round.go(s,e,w,sticky) == Near.carry_of(s,e,target,Nat.is_lt(Inc.decode(base,target),Nat.mul(lim,base))) : F.F64}:
  match w:
    case F.W4{+a,+b,+c,+l}:
      Finish.packed(base,lim,s,e,target,w,sticky,word,
        Native.replay_bits(base,half,lim,s,e,a,b,c,l,sticky,Inc.decode(base,target),half_cert,Native.parity(base,half,a,b,radix),rounded,
          aligned_grid(base,half,a,b,c,l,sticky,Inc.decode(base,target),n,h,f,d,r,word,radix,scaled_half,rank,hp,fp,dp,fit,loss,cell)))
