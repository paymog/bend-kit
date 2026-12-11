import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./trunc-mask-proof.bend as C
import ./trunc-integral-proof.bend as I
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def concat(+n: Nat, +m: Nat, lo: Word(n), hi: Word(m)) -> Word(Nat.add(n,m)):
  match n lo:
    case 0n WNil{}:
      hi
    case 1n+ +p WCon{b,t}:
      WCon{b,concat(p,m,t,hi)}

def value(+n: Nat, +m: Nat, +lo: Word(n), +hi: Word(m)) ->
    {Word.to_nat(Nat.add(n,m),concat(n,m,lo,hi)) == Nat.add(Nat.mul(Word.to_nat(m,hi),L.pow2(n)),Word.to_nat(n,lo)) : Nat}:
  match n lo:
    case 0n WNil{}:
      +x = Word.to_nat(m,hi)
      Equal.trans(Nat,x,Nat.mul(x,1n),Nat.add(Nat.mul(x,1n),0n),Equal.sym(Nat,Nat.mul(x,1n),x,N.mul_one(x)),N.add_zero_sym(Nat.mul(x,1n)))
    case 1n+ +p WCon{+b,+t}:
      +a = Nat.add(p,m)
      +q = Word.to_nat(m,hi)
      +r = Word.to_nat(p,t)
      +v = Word.to_nat(a,concat(p,m,t,hi))
      %L.to_nat_con(a,b,concat(p,m,t,hi)) : {_ == Nat.add(Nat.mul(q,L.pow2(1n+p)),Word.to_nat(1n+p,WCon{b,t})) : Nat}
      %L.to_nat_con(p,b,t) : {L.bit(b,v) == Nat.add(Nat.mul(q,L.pow2(1n+p)),_) : Nat}
      Equal.sym(Nat,Nat.add(Nat.mul(q,L.pow2(1n+p)),L.bit(b,r)),L.bit(b,v),
        W.split_step(b,q,r,L.pow2(p),v,Equal.sym(Nat,v,Nat.add(Nat.mul(q,L.pow2(p)),r),value(p,m,t,hi))))

def clear_zero(+n: Nat, w: Word(n)) -> {W.clear_low(n,0n,w) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{b,t}: {==}

def cut(+n: Nat, +m: Nat, k: Nat, +lo: Word(n), +hi: Word(m)) ->
    {W.clear_low(Nat.add(n,m),k,concat(n,m,lo,hi)) == concat(n,m,W.clear_low(n,k,lo),W.clear_low(m,Nat.sub(k,n),hi)) : Word(Nat.add(n,m))}:
  match n k lo:
    case 0n 0n WNil{}: {==}
    case 0n 1n+p WNil{}: {==}
    case 1n+ +p 0n WCon{+b,+t}:
      +w = {WCon{b,t} : Word(1n+p)}
      %clear_zero(Nat.add(1n+p,m),concat(1n+p,m,w,hi)) : {_ == concat(1n+p,m,w,W.clear_low(m,0n,hi)) : Word(Nat.add(1n+p,m))}
      Equal.cong(Word(m),Word(Nat.add(1n+p,m)),v => concat(1n+p,m,w,v),hi,W.clear_low(m,0n,hi),Equal.sym(Word(m),W.clear_low(m,0n,hi),hi,clear_zero(m,hi)))
    case 1n+ +p 1n+ +q WCon{b,+t}:
      +d = Nat.add(p,m)
      C.cons(d,False{},W.clear_low(d,q,concat(p,m,t,hi)),concat(p,m,W.clear_low(p,q,t),W.clear_low(m,Nat.sub(q,p),hi)),cut(p,m,q,t,hi))

def low_of_cut(+n: Nat, k: Nat, w: Word(n)) -> {W.low(n,k,W.clear_low(n,k,w)) == Word.zero(n) : Word(n)}:
  match n k w:
    case 0n _ WNil{}: {==}
    case 1n+p 0n WCon{b,t}: {==}
    case 1n+ +p 1n+ +q WCon{b,+t}:
      C.cons(p,False{},W.low(p,q,W.clear_low(p,q,t)),Word.zero(p),low_of_cut(p,q,t))

def cut_numeric(+n: Nat, +k: Nat, +w: Word(n)) -> {Word.to_nat(n,W.clear_low(n,k,w)) == Nat.mul(W.high(n,k,w),L.pow2(k)) : Nat}:
  +a = W.clear_low(n,k,w)
  +p = L.pow2(k)
  %W.low_high(n,k,a) : {_ == Nat.mul(W.high(n,k,w),p) : Nat}
  %Equal.sym(Nat,W.high(n,k,a),W.high(n,k,w),I.keep_high(n,k,k,w,N.le_refl(k))) :
    {Nat.add(Nat.mul(_,p),Word.to_nat(n,W.low(n,k,a))) == Nat.mul(W.high(n,k,w),p) : Nat}
  %Equal.sym(Word(n),W.low(n,k,a),Word.zero(n),low_of_cut(n,k,w)) :
    {Nat.add(Nat.mul(W.high(n,k,w),p),Word.to_nat(n,_)) == Nat.mul(W.high(n,k,w),p) : Nat}
  %Equal.sym(Nat,Word.to_nat(n,Word.zero(n)),0n,L.word_zero_nat(n)) :
    {Nat.add(Nat.mul(W.high(n,k,w),p),_) == Nat.mul(W.high(n,k,w),p) : Nat}
  N.add_zero(Nat.mul(W.high(n,k,w),p))

def packed(v: F.F64) -> Word(64n):
  match v:
    case F.F64{h,l}:
      concat(32n,32n,W.word(l),W.word(h))

def packed_cut(+k: Nat, +hi: U32, +lo: U32) ->
    {packed(M.cut(k,hi,lo)) == W.clear_low(64n,k,packed(F.F64{hi,lo})) : Word(64n)}:
  Equal.sym(Word(64n),W.clear_low(64n,k,packed(F.F64{hi,lo})),packed(M.cut(k,hi,lo)),cut(32n,32n,k,W.word(lo),W.word(hi)))

def chain(hi: Cmp, lo: Cmp) -> Cmp:
  match hi:
    case EQ{}: lo
    case LT{}: LT{}
    case GT{}: GT{}

def chain_refl(hi: Cmp) -> {hi == chain(hi,EQ{}) : Cmp}:
  match hi:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def cmp_bit(+a: Bool, +b: Bool, hi: Cmp, +lo: Cmp) ->
    {Word.cmp.fin(a,b,chain(hi,lo)) == chain(hi,Word.cmp.fin(a,b,lo)) : Cmp}:
  match hi:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def cmp_concat(+n: Nat, +m: Nat, +xl: Word(n), +xh: Word(m), +yl: Word(n), +yh: Word(m)) ->
    {Word.cmp(Nat.add(n,m),concat(n,m,xl,xh),concat(n,m,yl,yh)) == chain(Word.cmp(m,xh,yh),Word.cmp(n,xl,yl)) : Cmp}:
  match n xl yl:
    case 0n WNil{} WNil{}:
      chain_refl(Word.cmp(m,xh,yh))
    case 1n+ +p WCon{+a,+x} WCon{+b,+y}:
      +hc = Word.cmp(m,xh,yh)
      +lc = Word.cmp(p,x,y)
      +both = Word.cmp(Nat.add(p,m),concat(p,m,x,xh),concat(p,m,y,yh))
      %Equal.sym(Cmp,both,chain(hc,lc),cmp_concat(p,m,x,xh,y,yh)) :
        {Word.cmp.fin(a,b,_) == chain(hc,Word.cmp.fin(a,b,lc)) : Cmp}
      cmp_bit(a,b,hc,lc)

def mag_test(hi: Cmp, +al: U32, +bl: U32) ->
    {F.F64.lt.hi(Cmp.is_lt(hi),Cmp.is_eq(hi),al,bl) == Cmp.is_lt(chain(hi,U32.cmp(al,bl))) : Bool}:
  match hi:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def rank(v: F.F64) -> Nat:
  Word.to_nat(Nat.add(32n,32n),packed(v))

def ordered(+ah: U32, +al: U32, +bh: U32, +bl: U32) ->
    {F.F64.lt.mag(ah,al,bh,bl) == Nat.is_lt(rank(F.F64{ah,al}),rank(F.F64{bh,bl})) : Bool}:
  match ah al bh bl:
    case U32{+a} U32{+x} U32{+b} U32{+y}:
      +l = concat(32n,32n,x,a)
      +r = concat(32n,32n,y,b)
      +hc = Word.cmp(32n,a,b)
      +lc = Word.cmp(32n,x,y)
      %L.word_cmp_nat(64n,l,r) : {F.F64.lt.mag(U32{a},U32{x},U32{b},U32{y}) == Cmp.is_lt(_) : Bool}
      %Equal.sym(Cmp,Word.cmp(64n,l,r),chain(hc,lc),cmp_concat(32n,32n,x,a,y,b)) :
        {F.F64.lt.mag(U32{a},U32{x},U32{b},U32{y}) == Cmp.is_lt(_) : Bool}
      mag_test(hc,U32{x},U32{y})

def target(+k: Nat, +x: F.F64) -> Nat:
  Nat.mul(1n+W.high(64n,k,packed(x)),L.pow2(k))

def target_is_next(+k: Nat, +hi: U32, +lo: U32) ->
    {target(k,F.F64{hi,lo}) == Nat.add(rank(M.cut(k,hi,lo)),L.pow2(k)) : Nat}:
  +w = packed(F.F64{hi,lo})
  +c = packed(M.cut(k,hi,lo))
  +unit = L.pow2(k)
  +p = W.high(64n,k,w)
  %Equal.sym(Word(64n),c,W.clear_low(64n,k,w),packed_cut(k,hi,lo)) :
    {Nat.mul(1n+p,unit) == Nat.add(Word.to_nat(64n,_),unit) : Nat}
  %Equal.sym(Nat,Word.to_nat(64n,W.clear_low(64n,k,w)),Nat.mul(p,unit),cut_numeric(64n,k,w)) :
    {Nat.mul(1n+p,unit) == Nat.add(_,unit) : Nat}
  N.succ_mul(p,unit)

def next_bound(+p: Nat, +r: Nat, +m: Nat, +x: Nat, val: {Nat.add(Nat.mul(p,m),r) == x : Nat},
    h: N.lt(r,m)) -> N.lt(x,Nat.mul(1n+p,m)):
  %val : N.lt(_,Nat.mul(1n+p,m))
  %Equal.sym(Nat,Nat.mul(1n+p,m),Nat.add(Nat.mul(p,m),m),N.succ_mul(p,m)) : N.lt(Nat.add(Nat.mul(p,m),r),_)
  N.add_lt_add_left(r,m,Nat.mul(p,m),h)

def before_next(+k: Nat, +x: F.F64) -> N.lt(rank(x),target(k,x)):
  +w = packed(x)
  next_bound(W.high(64n,k,w),Word.to_nat(64n,W.low(64n,k,w)),L.pow2(k),rank(x),W.low_high(64n,k,w),W.low_lt(64n,k,w))

def head_bit(n: Nat, w: Word(1n+n)) -> Bool:
  match w:
    case WCon{b,t}: b

def tail_word(n: Nat, w: Word(1n+n)) -> Word(n):
  match w:
    case WCon{b,t}: t

def concat_step(+n: Nat, +m: Nat, +u: Bool, +v: Bool, +a: Word(n), +x: Word(n), +b: Word(m), +y: Word(m),
    h: {u == v : Bool}, q: {a == x : Word(n)} & {b == y : Word(m)}) ->
    {WCon{u,a} == WCon{v,x} : Word(1n+n)} & {b == y : Word(m)}:
  (ta, tb) = q
  %Equal.sym(Bool,u,v,h) : {WCon{_,a} == WCon{v,x} : Word(1n+n)} & {b == y : Word(m)}
  (C.cons(n,v,a,x,ta),tb)

def concat_same(+n: Nat, +m: Nat, +a: Word(n), +b: Word(m), +x: Word(n), +y: Word(m),
    +e: {concat(n,m,a,b) == concat(n,m,x,y) : Word(Nat.add(n,m))}) -> {a == x : Word(n)} & {b == y : Word(m)}:
  match n a x:
    case 0n WNil{} WNil{}:
      ({==},e)
    case 1n+ +p WCon{+u,+as} WCon{+v,+xs}:
      +d = Nat.add(p,m)
      +a = concat(p,m,as,b)
      +x = concat(p,m,xs,y)
      +h = Equal.cong(Word(1n+d),Bool,w => head_bit(d,w),WCon{u,a},WCon{v,x},e)
      +j = Equal.cong(Word(1n+d),Word(d),w => tail_word(d,w),WCon{u,a},WCon{v,x},e)
      concat_step(p,m,u,v,as,xs,b,y,h,concat_same(p,m,as,b,xs,y,j))

def rank_word_value(+hi: Word(32n), +lo: Word(32n)) ->
    {Word.to_nat(Nat.add(32n,32n),concat(32n,32n,lo,hi)) ==
      Nat.add(Nat.mul(Word.to_nat(32n,hi),L.pow2(32n)),Word.to_nat(32n,lo)) : Nat}:
  value(32n,32n,lo,hi)

def rank_words(+hi: U32, +lo: U32, +m: Nat, +x: Nat, +y: Nat, +v: Nat,
    h: {x == U32.to_nat(hi) : Nat}, l: {y == U32.to_nat(lo) : Nat},
    e: {v == Nat.add(Nat.mul(x,m),y) : Nat}) -> {v == Nat.add(Nat.mul(U32.to_nat(hi),m),U32.to_nat(lo)) : Nat}:
  %h : {v == Nat.add(Nat.mul(_,m),U32.to_nat(lo)) : Nat}
  %l : {v == Nat.add(Nat.mul(x,m),_) : Nat}
  e

def raw_rank_word(+h: Word(32n), +l: Word(32n)) ->
    {Word.to_nat(Nat.add(32n,32n),concat(32n,32n,l,h)) == Nat.add(Nat.mul(U32.to_nat(U32{h}),L.pow2(32n)),U32.to_nat(U32{l})) : Nat}:
  rank_words(U32{h},U32{l},L.pow2(32n),Word.to_nat(32n,h),Word.to_nat(32n,l),Word.to_nat(Nat.add(32n,32n),concat(32n,32n,l,h)),
    L.u32_to_nat_word(h),L.u32_to_nat_word(l),rank_word_value(h,l))

def rank_value(+hi: U32, +lo: U32) ->
    {rank(F.F64{hi,lo}) == Nat.add(Nat.mul(U32.to_nat(hi),L.pow2(32n)),U32.to_nat(lo)) : Nat}:
  match hi lo:
    case U32{+h} U32{+l}:
      %Equal.sym(Nat,rank(F.F64{U32{h},U32{l}}),Word.to_nat(Nat.add(32n,32n),concat(32n,32n,l,h)),{==}) :
        {_ == Nat.add(Nat.mul(U32.to_nat(U32{h}),L.pow2(32n)),U32.to_nat(U32{l})) : Nat}
      raw_rank_word(h,l)
