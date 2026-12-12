import Base
import ./f64.bend as F
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-nearest-proof.bend as Near
import ./decimal-quotient-word-proof.bend as W
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-large-shift-proof.bend as Large
import ./round-increment-proof.bend as Inc
import ./round-remainder-proof.bend as Rem
import ./round-even-proof.bend as Even
import ../bits/field-proof.bend as Field
import ../lemmas/lemmas.bend as Local
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def twice(+n: Nat) -> {Nat.mul(2n,n) == Nat.double(n) : Nat}:
  Equal.trans(Nat,Nat.mul(2n,n),Nat.double(Nat.mul(1n,n)),Nat.double(n),
    Equal.sym(Nat,Nat.double(Nat.mul(1n,n)),Nat.mul(2n,n),N.double_mul(1n,n)),
    Equal.cong(Nat,Nat,Nat.double,Nat.mul(1n,n),n,N.one_mul(n)))

def low_mod(+hi: Nat,+lo: Nat,+base: Nat,+half: Nat,radix: {Nat.double(half) == base : Nat}) ->
    {Nat.mod(Nat.add(Nat.mul(hi,base),lo),2n) == Nat.mod(lo,2n) : Nat}:
  %radix : {Nat.mod(Nat.add(Nat.mul(hi,_),lo),2n) == Nat.mod(lo,2n) : Nat}
  %twice(half) : {Nat.mod(Nat.add(Nat.mul(hi,_),lo),2n) == Nat.mod(lo,2n) : Nat}
  %Equal.sym(Nat,Nat.mul(hi,Nat.mul(2n,half)),Nat.mul(2n,Nat.mul(hi,half)),N.mul_left_comm(hi,2n,half)) :
    {Nat.mod(Nat.add(_,lo),2n) == Nat.mod(lo,2n) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.mul(2n,Nat.mul(hi,half)),lo),Nat.add(lo,Nat.mul(2n,Nat.mul(hi,half))),
    N.add_comm(Nat.mul(2n,Nat.mul(hi,half)),lo)) : {Nat.mod(_,2n) == Nat.mod(lo,2n) : Nat}
  N.add_mul_mod_self_left(lo,2n,Nat.mul(hi,half))

def parity(+base: Nat,+half: Nat,+a: U32,+b: U32,radix: {Nat.double(half) == base : Nat}) ->
    {Cell.odd(Inc.decode(base,F.W2{a,b})) == Cell.odd(U32.to_nat(b)) : Bool}:
  Equal.cong(Nat,Bool,x => Nat.is_eq(x,1n),Nat.mod(Inc.decode(base,F.W2{a,b}),2n),Nat.mod(U32.to_nat(b),2n),
    low_mod(U32.to_nat(a),U32.to_nat(b),base,half,radix))

def rebase(+q: Nat,+lo: Nat,+h: Nat,+d: Nat,+r: Nat) ->
    {Nat.add(Nat.mul(Nat.add(Nat.mul(q,Nat.double(h)),lo),d),r) ==
      Nat.add(Nat.mul(q,Nat.double(Nat.mul(h,d))),Nat.add(Nat.mul(lo,d),r)) : Nat}:
  +p = Nat.mul(q,Nat.double(h))
  +a = Nat.mul(p,d)
  +b = Nat.mul(lo,d)
  %Equal.sym(Nat,Nat.mul(Nat.add(p,lo),d),Nat.add(a,b),N.add_mul(p,lo,d)) :
    {Nat.add(_,r) == Nat.add(Nat.mul(q,Nat.double(Nat.mul(h,d))),Nat.add(b,r)) : Nat}
  %Equal.sym(Nat,a,Nat.mul(q,Nat.mul(Nat.double(h),d)),N.mul_assoc(q,Nat.double(h),d)) :
    {Nat.add(Nat.add(_,b),r) == Nat.add(Nat.mul(q,Nat.double(Nat.mul(h,d))),Nat.add(b,r)) : Nat}
  %N.double_mul(h,d) :
    {Nat.add(Nat.add(Nat.mul(q,_),b),r) == Nat.add(Nat.mul(q,Nat.double(Nat.mul(h,d))),Nat.add(b,r)) : Nat}
  N.add_assoc(Nat.mul(q,Nat.double(Nat.mul(h,d))),b,r)

def source(+base: Nat,+w: F.W4,+d: Nat,+r: Nat) -> Nat:
  Nat.add(Nat.mul(W.rank(w,base),d),r)

def Input(+base: Nat,+w: F.W4,+d: Nat,+r: Nat,+m: Nat) -> Data:
  Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(source(base,w,d,r)),Nat.mul(Nat.mul(base,base),d))

def rest_span(+base: Nat,+half: Nat,radix: {Nat.double(half) == base : Nat}) ->
    {Nat.double(Nat.mul(half,base)) == Nat.mul(base,base) : Nat}:
  Equal.trans(Nat,Nat.double(Nat.mul(half,base)),Nat.mul(Nat.double(half),base),Nat.mul(base,base),
    N.double_mul(half,base),
    Equal.cong(Nat,Nat,x => Nat.mul(x,base),Nat.double(half),base,radix))

def grid_input(+base: Nat,+half: Nat,+a: U32,+b: U32,+c: U32,+e: U32,+d: Nat,+r: Nat,+m: Nat,
    +radix: {Nat.double(half) == base : Nat},inside: Input(base,F.W4{a,b,c,e},d,r,m)) ->
    Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(Nat.add(Nat.mul(Inc.decode(base,F.W2{a,b}),Nat.double(Nat.mul(Nat.mul(half,base),d))),
      Nat.add(Nat.mul(Rem.value(base,U32.to_nat(c),U32.to_nat(e)),d),r))),Nat.double(Nat.mul(Nat.mul(half,base),d))):
  +q = Inc.decode(base,F.W2{a,b})
  +lo = Rem.value(base,U32.to_nat(c),U32.to_nat(e))
  +h = Nat.mul(half,base)
  +span = Nat.double(Nat.mul(h,d))
  +rest = Nat.add(Nat.mul(lo,d),r)
  +raw = source(base,F.W4{a,b,c,e},d,r)
  +n = Nat.add(Nat.mul(Nat.add(Nat.mul(q,Nat.double(h)),lo),d),r)
  +decomp : {raw == n : Nat} = (
    %Equal.sym(Nat,Nat.double(h),Nat.mul(base,base),rest_span(base,half,radix)) : {raw == Nat.add(Nat.mul(Nat.add(Nat.mul(q,_),lo),d),r) : Nat}
    Equal.cong(Nat,Nat,x => Nat.add(Nat.mul(x,d),r),W.rank(F.W4{a,b,c,e},base),Nat.add(Nat.mul(q,Nat.mul(base,base)),lo),
      Whole.group_two(base,q,U32.to_nat(c),U32.to_nat(e))))
  +sum = Equal.trans(Nat,raw,n,Nat.add(Nat.mul(q,span),rest),decomp,rebase(q,lo,h,d,r))
  %sum : Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(_),span)
  %Equal.sym(Nat,span,Nat.mul(Nat.double(h),d),N.double_mul(h,d)) : Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(raw),_)
  %Equal.sym(Nat,Nat.double(h),Nat.mul(base,base),rest_span(base,half,radix)) : Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(raw),Nat.mul(_,d))
  inside

def scale_same(z: Bool) -> {Local.scale(z,1n) == L.scale(z,1n) : Nat}:
  match z:
    case False{}: {==}
    case True{}: {==}

type Resolved<-base: Nat,-limit: Nat,-s: U32,-e: U32,-w: F.W4,-sticky: Bool,-m: Nat> is Type:
  Resolved{whole: F.W2,rank: {Inc.decode(base,whole) == m : Nat},
    packed: {F.round.go(s,e,w,sticky) == Near.carry_of(s,e,whole,Nat.is_lt(m,Nat.mul(limit,base))) : F.F64}}

def select_bits(+base: Nat,+lim: Nat,+s: U32,+e: U32,+a: U32,+b: U32,+c: U32,+l: U32,+sticky: Bool,
    +m: Nat,+half: Nat,+up: Bool,+actual: U32,half_eq: {U32.to_nat(actual) == half : Nat},odd_eq: {Cell.odd(Inc.decode(base,F.W2{a,b})) == Cell.odd(U32.to_nat(b)) : Bool},
    native: {Even.nearest(Nat.cmp(Rem.value(base,U32.to_nat(c),U32.to_nat(l)),Nat.mul(U32.to_nat(actual),base)),
      False{},Nat.is_eq(Nat.mod(U32.to_nat(b),2n),1n),sticky) == up : Bool},
    integer: {Inc.decode(base,Near.bumped(up,F.W2{a,b})) == Nat.add(Inc.decode(base,F.W2{a,b}),Local.scale(up,1n)) : Nat},
    packed: {F.round.go(s,e,F.W4{a,b,c,l},sticky) == Near.carry_of(s,e,Near.bumped(up,F.W2{a,b}),
      Nat.is_lt(Inc.decode(base,Near.bumped(up,F.W2{a,b})),Nat.mul(lim,base))) : F.F64},
    grid: {Nat.add(Inc.decode(base,F.W2{a,b}),L.scale(Even.nearest(Nat.cmp(Rem.value(base,U32.to_nat(c),U32.to_nat(l)),Nat.mul(half,base)),
      False{},Cell.odd(Inc.decode(base,F.W2{a,b})),sticky),1n)) == m : Nat}) ->
    Resolved<base,lim,s,e,F.W4{a,b,c,l},sticky,m>:
  +q = Inc.decode(base,F.W2{a,b})
  +lo = Rem.value(base,U32.to_nat(c),U32.to_nat(l))
  +h = Nat.mul(half,base)
  +w = Near.bumped(up,F.W2{a,b})
  +choose : {Even.nearest(Nat.cmp(lo,h),False{},Cell.odd(q),sticky) == up : Bool} = (
    %Equal.sym(Bool,Cell.odd(q),Cell.odd(U32.to_nat(b)),odd_eq) :
      {Even.nearest(Nat.cmp(lo,h),False{},_,sticky) == up : Bool}
    %half_eq : {Even.nearest(Nat.cmp(lo,Nat.mul(_,base)),False{},Nat.is_eq(Nat.mod(U32.to_nat(b),2n),1n),sticky) == up : Bool}
    native)
  +eq : {Inc.decode(base,w) == m : Nat} = (
    %Equal.sym(Nat,Inc.decode(base,w),Nat.add(q,Local.scale(up,1n)),integer) : {_ == m : Nat}
    %Equal.sym(Nat,Local.scale(up,1n),L.scale(up,1n),scale_same(up)) : {Nat.add(q,_) == m : Nat}
    %choose : {Nat.add(q,L.scale(_,1n)) == m : Nat}
    grid)
  Resolved{w,eq,(%eq : {F.round.go(s,e,F.W4{a,b,c,l},sticky) == Near.carry_of(s,e,w,Nat.is_lt(_,Nat.mul(lim,base))) : F.F64}; packed)}

def rank_grid(+base: Nat,+half: Nat,+a: U32,+b: U32,+c: U32,+l: U32,+sticky: Bool,+m: Nat,+d: Nat,+r: Nat,
    +word: {L.pow2(32n) == base : Nat},+radix: {Nat.double(half) == base : Nat},half_pos: N.lt(0n,half),
    d_pos: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},inside: Input(base,F.W4{a,b,c,l},d,r,m)) ->
    {Nat.add(Inc.decode(base,F.W2{a,b}),L.scale(Even.nearest(Nat.cmp(Rem.value(base,U32.to_nat(c),U32.to_nat(l)),Nat.mul(half,base)),
      False{},Cell.odd(Inc.decode(base,F.W2{a,b})),sticky),1n)) == m : Nat}:
  +q = Inc.decode(base,F.W2{a,b})
  +lo = Rem.value(base,U32.to_nat(c),U32.to_nat(l))
  +h = Nat.mul(half,base)
  +sm : N.lt(lo,Nat.double(h)) = (
    %Equal.sym(Nat,Nat.double(h),Nat.mul(base,base),rest_span(base,half,radix)) : N.lt(lo,_)
    Large.push_room(base,c,l,word))
  +bp : N.lt(0n,base) = (%word : N.lt(0n,_); Field.pow2_pos(32n))
  Grid.exact(q,m,lo,h,d,r,sticky,d_pos,Grid.mul_pos(half,base,half_pos,bp),sm,fit,loss,
    grid_input(base,half,a,b,c,l,d,r,m,radix,inside))

type Half<-h: Nat> is Data:
  Half{rank: {U32.to_nat(2147483648) == h : Nat}}

def replay_bits(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+a: U32,+b: U32,+c: U32,+l: U32,+sticky: Bool,+m: Nat,
    half_word: Half<half>,odd_eq: {Cell.odd(Inc.decode(base,F.W2{a,b})) == Cell.odd(U32.to_nat(b)) : Bool},
    replay: Near.Replay<s,e,a,b,c,l,sticky,base,lim>,
    grid: {Nat.add(Inc.decode(base,F.W2{a,b}),L.scale(Even.nearest(Nat.cmp(Rem.value(base,U32.to_nat(c),U32.to_nat(l)),Nat.mul(half,base)),
      False{},Cell.odd(Inc.decode(base,F.W2{a,b})),sticky),1n)) == m : Nat}) ->
    Resolved<base,lim,s,e,F.W4{a,b,c,l},sticky,m>:
  Half{rank} = half_word
  Near.Replay{+up,choice,integer,bound,packed} = replay
  select_bits(base,lim,s,e,a,b,c,l,sticky,m,half,up,2147483648,rank,odd_eq,choice,integer,packed,grid)

def from_replay(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+a: U32,+b: U32,+c: U32,+l: U32,+sticky: Bool,
    +m: Nat,+d: Nat,+r: Nat,+word: {L.pow2(32n) == base : Nat},+radix: {Nat.double(half) == base : Nat},
    half_word: Half<half>,half_pos: N.lt(0n,half),d_pos: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    inside: Input(base,F.W4{a,b,c,l},d,r,m),replay: Near.Replay<s,e,a,b,c,l,sticky,base,lim>) ->
    Resolved<base,lim,s,e,F.W4{a,b,c,l},sticky,m>:
  replay_bits(base,half,lim,s,e,a,b,c,l,sticky,m,half_word,parity(base,half,a,b,radix),replay,
    rank_grid(base,half,a,b,c,l,sticky,m,d,r,word,radix,half_pos,d_pos,fit,loss,inside))
