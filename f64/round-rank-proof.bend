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
