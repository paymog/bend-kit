import Base
import ./trunc-proof.bend as T
import ./trunc-model.bend as M
import ./trunc-order-bits.bend as B
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def low_ignored(+x: Bool, +y: Bool, +c: Cmp, h: {Cmp.is_eq(c) == False{} : Bool}) ->
    {Word.cmp.fin(x,y,c) == c : Cmp}:
  match c:
    case LT{}:
      {==}
    case GT{}:
      {==}
    case EQ{}:
      Empty.absurd({Word.cmp.fin(x,y,EQ{}) == EQ{} : Cmp},T.false_true(Equal.sym(Bool,True{},False{},h)))

def strict(+n: Nat, k: Nat, +x: Word(n), +y: Word(n),
    +h: {Cmp.is_eq(Nat.cmp(W.high(n,k,x),W.high(n,k,y))) == False{} : Bool}) ->
    {Word.cmp(n,x,y) == Nat.cmp(W.high(n,k,x),W.high(n,k,y)) : Cmp}:
  match n k x y:
    case 0n _ WNil{} WNil{}:
      {==}
    case 1n+ +p 0n WCon{+a,+xs} WCon{+b,+ys}:
      L.word_cmp_nat(1n+p,WCon{a,xs},WCon{b,ys})
    case 1n+ +p 1n+ +j WCon{+a,+xs} WCon{+b,+ys}:
      +c = Nat.cmp(W.high(p,j,xs),W.high(p,j,ys))
      %Equal.sym(Cmp,Word.cmp(p,xs,ys),c,strict(p,j,xs,ys,h)) :
        {Word.cmp.fin(a,b,_) == c : Cmp}
      low_ignored(a,b,c,h)

def lt_ne(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case GT{}:
      {==}
    case EQ{}:
      Empty.absurd({True{} == False{} : Bool},T.false_true(h))

def word_lt(+n: Nat, +k: Nat, +x: Word(n), +y: Word(n),
    +h: {Nat.is_lt(W.high(n,k,x),W.high(n,k,y)) == True{} : Bool}) ->
    {Cmp.is_lt(Word.cmp(n,x,y)) == True{} : Bool}:
  +c = Nat.cmp(W.high(n,k,x),W.high(n,k,y))
  %Equal.sym(Cmp,Word.cmp(n,x,y),c,strict(n,k,x,y,lt_ne(c,h))) : {Cmp.is_lt(_) == True{} : Bool}
  h

def u32_lt(+k: Nat, +x: U32, +y: U32,
    h: {Nat.is_lt(U32.to_nat(U32.shrn(x,k)),U32.to_nat(U32.shrn(y,k))) == True{} : Bool}) ->
    {U32.is_lt(x,y) == True{} : Bool}:
  match x y:
    case U32{+a} U32{+b}:
      +xx = U32.shrn(U32{a},k)
      word_lt(32n,k,a,b,
        (%W.shrn_high(k,U32{a}) : {Nat.is_lt(_,W.high(32n,k,b)) == True{} : Bool};
         %W.shrn_high(k,U32{b}) : {Nat.is_lt(U32.to_nat(xx),_) == True{} : Bool}; h))

def skip_after(+k: Nat, +j: Nat, +n: Nat, +w: Word(n)) ->
    {W.high(n,j,W.wshr(k,n,w)) == W.high(n,Nat.add(k,j),w) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+ +p:
      +t = W.wshr(p,n,w)
      %Equal.sym(Nat,W.high(n,j,Word.shr(n,t)),W.high(n,1n+j,t),W.high_shr(n,j,t)) : {_ == W.high(n,1n+Nat.add(p,j),w) : Nat}
      %N.add_succ(p,j) : {W.high(n,1n+j,t) == W.high(n,_,w) : Nat}
      skip_after(p,1n+j,n,w)

def sign_value(+n: Nat, w: Word(1n+n)) ->
    {W.high(1n+n,n,w) == L.scale(B.top(n,w),1n) : Nat}:
  match n w:
    case 0n WCon{False{},WNil{}}:
      {==}
    case 0n WCon{True{},WNil{}}:
      {==}
    case 1n+ +p WCon{b,+t}:
      sign_value(p,t)

def scale_sign(s: Bool, +m: Nat) -> {Nat.mul(L.scale(s,1n),m) == L.scale(s,m) : Nat}:
  match s:
    case False{}:
      {==}
    case True{}:
      N.add_zero(m)

def rank_split(+n: Nat, +k: Nat, +w: Word(n), +b: Bool,
    h: {W.high(n,k,w) == L.scale(b,1n) : Nat}) ->
    {Word.to_nat(n,w) == Nat.add(L.scale(b,L.pow2(k)),Word.to_nat(n,W.low(n,k,w))) : Nat}:
  %W.low_high(n,k,w) : {_ == Nat.add(L.scale(b,L.pow2(k)),Word.to_nat(n,W.low(n,k,w))) : Nat}
  %Equal.sym(Nat,W.high(n,k,w),L.scale(b,1n),h) :
    {Nat.add(Nat.mul(_,L.pow2(k)),Word.to_nat(n,W.low(n,k,w))) == Nat.add(L.scale(b,L.pow2(k)),Word.to_nat(n,W.low(n,k,w))) : Nat}
  Equal.cong(Nat,Nat,x => Nat.add(x,Word.to_nat(n,W.low(n,k,w))),Nat.mul(L.scale(b,1n),L.pow2(k)),L.scale(b,L.pow2(k)),scale_sign(b,L.pow2(k)))

def sign_shift(+word: Word(32n)) ->
    {W.high(32n,11n,W.word(U32.shrn(U32{word},20n))) == L.scale(B.top(31n,word),1n) : Nat}:
  %Equal.sym(Word(32n),W.word(U32.shrn(U32{word},20n)),W.wshr(20n,32n,word),W.word_shrn(20n,U32{word})) :
    {W.high(32n,11n,_) == L.scale(B.top(31n,word),1n) : Nat}
  %Equal.sym(Nat,W.high(32n,11n,W.wshr(20n,32n,word)),W.high(32n,31n,word),skip_after(20n,11n,32n,word)) :
    {_ == L.scale(B.top(31n,word),1n) : Nat}
  sign_value(31n,word)

def rank(+hi: U32) -> {U32.to_nat(U32.shrn(hi,20n)) == Nat.add(L.scale(U32.is_ge(hi,2147483648),L.pow2(11n)),M.exponent(hi)) : Nat}:
  match hi:
    case U32{+w}:
      +s = U32.shrn(U32{w},20n)
      +a = U32.and(s,2047)
      %Equal.sym(U32,a,U32{W.low(32n,11n,W.word(s))},W.and_mask_word(s,11)) :
        {U32.to_nat(s) == Nat.add(L.scale(U32.is_ge(U32{w},2147483648),L.pow2(11n)),U32.to_nat(_)) : Nat}
      %Equal.sym(Bool,U32.is_ge(U32{w},2147483648),U32.is_le(2147483648,U32{w}),B.ge_as_le(U32{w},2147483648)) :
        {U32.to_nat(s) == Nat.add(L.scale(_,L.pow2(11n)),Word.to_nat(32n,W.low(32n,11n,W.word(s)))) : Nat}
      %Equal.sym(Bool,U32.is_le(2147483648,U32{w}),B.top(31n,w),B.sign_ge(31n,w)) :
        {U32.to_nat(s) == Nat.add(L.scale(_,L.pow2(11n)),Word.to_nat(32n,W.low(32n,11n,W.word(s)))) : Nat}
      %L.u32_to_nat_word(W.word(s)) : {_ == Nat.add(L.scale(B.top(31n,w),L.pow2(11n)),Word.to_nat(32n,W.low(32n,11n,W.word(s)))) : Nat}
      rank_split(32n,11n,W.word(s),B.top(31n,w),sign_shift(w))

def shifted_lt(+x: Nat, +y: Nat, +same: Nat, +a: Nat, +b: Nat,
    ex: {x == Nat.add(same,a) : Nat}, ey: {y == Nat.add(same,b) : Nat}, lt: N.lt(a,b)) -> N.lt(x,y):
  %Equal.sym(Nat,x,Nat.add(same,a),ex) : N.lt(_,y)
  %Equal.sym(Nat,y,Nat.add(same,b),ey) : N.lt(Nat.add(same,a),_)
  N.add_lt_add_left(a,b,same,lt)

def lt_exp(+x: U32, +y: U32, sign: {U32.is_ge(x,2147483648) == U32.is_ge(y,2147483648) : Bool},
    lt: N.lt(M.exponent(x),M.exponent(y))) -> {U32.is_lt(x,y) == True{} : Bool}:
  +sx = U32.to_nat(U32.shrn(x,20n))
  +sy = U32.to_nat(U32.shrn(y,20n))
  +s = U32.is_ge(x,2147483648)
  +base = L.pow2(11n)
  +b = M.exponent(y)
  u32_lt(20n,x,y,shifted_lt(sx,sy,L.scale(s,base),M.exponent(x),b,rank(x),
    (%Equal.sym(Bool,s,U32.is_ge(y,2147483648),sign) : {sy == Nat.add(L.scale(_,base),b) : Nat}; rank(y)),lt))
