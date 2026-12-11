import Base
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def join(+n: Nat, +k: Nat, lo: Word(n), hi: Word(n)) -> Word(n):
  Word.or(n,W.low(n,k,lo),W.clear_low(n,k,hi))

def or_zero_left(+n: Nat, +w: Word(n)) -> {Word.or(n,Word.zero(n),w) == w : Word(n)}:
  Equal.trans(Word(n),Word.or(n,Word.zero(n),w),Word.or(n,w,Word.zero(n)),w,W.word_or_comm(n,Word.zero(n),w),W.word_or_zero(n,w))

def join_high(+n: Nat, +k: Nat, +lo: Word(n), +hi: Word(n)) -> {W.high(n,k,join(n,k,lo,hi)) == W.high(n,k,hi) : Nat}:
  match n k lo hi:
    case 0n _ WNil{} WNil{}:
      {==}
    case 1n+ +p 0n WCon{+x,+l} WCon{+y,+h}:
      Equal.cong(Word(1n+p),Nat,v => W.high(1n+p,0n,v),Word.or(1n+p,Word.zero(1n+p),WCon{y,h}),WCon{y,h},or_zero_left(1n+p,WCon{y,h}))
    case 1n+ +p 1n+ +q WCon{x,+l} WCon{y,+h}:
      join_high(p,q,l,h)

def join_low(+n: Nat, +k: Nat, +lo: Word(n), +hi: Word(n)) -> {W.low(n,k,join(n,k,lo,hi)) == W.low(n,k,lo) : Word(n)}:
  match n k lo hi:
    case 0n _ WNil{} WNil{}:
      {==}
    case 1n+p 0n WCon{x,l} WCon{y,h}:
      {==}
    case 1n+ +p 1n+ +q WCon{+x,+l} WCon{y,+h}:
      %Equal.sym(Bool,Bool.or(x,False{}),x,W.or_false(x)) :
        {WCon{_,W.low(p,q,join(p,q,l,h))} == WCon{x,W.low(p,q,l)} : Word(1n+p)}
      Equal.cong(Word(p),Word(1n+p),v => WCon{x,v},W.low(p,q,join(p,q,l,h)),W.low(p,q,l),join_low(p,q,l,h))

def join_value(+n: Nat, +k: Nat, +lo: Word(n), +hi: Word(n)) ->
    {Word.to_nat(n,join(n,k,lo,hi)) == Nat.add(Nat.mul(W.high(n,k,hi),L.pow2(k)),Word.to_nat(n,W.low(n,k,lo))) : Nat}:
  +w = join(n,k,lo,hi)
  %W.low_high(n,k,w) : {_ == Nat.add(Nat.mul(W.high(n,k,hi),L.pow2(k)),Word.to_nat(n,W.low(n,k,lo))) : Nat}
  %Equal.sym(Nat,W.high(n,k,w),W.high(n,k,hi),join_high(n,k,lo,hi)) :
    {Nat.add(Nat.mul(_,L.pow2(k)),Word.to_nat(n,W.low(n,k,w))) == Nat.add(Nat.mul(W.high(n,k,hi),L.pow2(k)),Word.to_nat(n,W.low(n,k,lo))) : Nat}
  Equal.cong(Word(n),Nat,v => Nat.add(Nat.mul(W.high(n,k,hi),L.pow2(k)),Word.to_nat(n,v)),W.low(n,k,w),W.low(n,k,lo),join_low(n,k,lo,hi))

def clear_power(+n: Nat, k: Nat) -> {W.clear_low(n,k,W.power(n,k)) == W.power(n,k) : Word(n)}:
  match n k:
    case 0n _:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+ +p 1n+ +q:
      Equal.cong(Word(p),Word(1n+p),v => WCon{False{},v},W.clear_low(p,q,W.power(p,q)),W.power(p,q),clear_power(p,q))

def high_power(+n: Nat, +k: Nat, h: N.lt(k,n)) -> {W.high(n,k,W.power(n,k)) == 1n : Nat}:
  match n k:
    case 0n j:
      Empty.absurd({0n == 1n : Nat},N.lt_zero(j)(h))
    case 1n+ +p 0n:
      W.power_nat(1n+p,0n,h)
    case 1n+ +p 1n+ +q:
      high_power(p,q,h)

def insert(+n: Nat, +k: Nat, +w: Word(n), h: N.lt(k,n)) ->
    {Word.to_nat(n,Word.or(n,W.low(n,k,w),W.power(n,k))) ==
      Nat.add(L.pow2(k),Word.to_nat(n,W.low(n,k,w))) : Nat}:
  +l = W.low(n,k,w)
  +p = W.power(n,k)
  %clear_power(n,k) : {Word.to_nat(n,Word.or(n,l,_)) == Nat.add(L.pow2(k),Word.to_nat(n,l)) : Nat}
  %Equal.sym(Nat,Word.to_nat(n,join(n,k,w,p)),Nat.add(Nat.mul(W.high(n,k,p),L.pow2(k)),Word.to_nat(n,l)),join_value(n,k,w,p)) :
    {_ == Nat.add(L.pow2(k),Word.to_nat(n,l)) : Nat}
  %Equal.sym(Nat,W.high(n,k,p),1n,high_power(n,k,h)) :
    {Nat.add(Nat.mul(_,L.pow2(k)),Word.to_nat(n,l)) == Nat.add(L.pow2(k),Word.to_nat(n,l)) : Nat}
  Equal.cong(Nat,Nat,v => Nat.add(v,Word.to_nat(n,l)),Nat.mul(1n,L.pow2(k)),L.pow2(k),N.one_mul(L.pow2(k)))

def insert_numeric(+n: Nat, +k: Nat, +w: Word(n), +p: Nat,
    e: {L.pow2(k) == p : Nat}, h: N.lt(k,n)) ->
    {Word.to_nat(n,Word.or(n,W.low(n,k,w),W.power(n,k))) == Nat.add(p,Word.to_nat(n,W.low(n,k,w))) : Nat}:
  %e : {Word.to_nat(n,Word.or(n,W.low(n,k,w),W.power(n,k))) == Nat.add(_,Word.to_nat(n,W.low(n,k,w))) : Nat}
  insert(n,k,w,h)
