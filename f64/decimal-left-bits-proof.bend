import Base
import ./f64.bend as F
import ./decimal-right-bits-proof.bend as Right
import ./decimal-quotient-word-proof.bend as W
import ./decimal-whole-shift-proof.bend as Whole
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shr_zero(+s: Nat) -> {U32.shrn(0,s) == 0 : U32}:
  %Equal.sym(U32,U32.shrn(0,s),U32{Field.wshr(s,32n,Word.zero(32n))},Field.shrn_word(s,0)) : {_ == 0 : U32}
  Equal.cong(Word(32n),U32,w => U32{w},Field.wshr(s,32n,Word.zero(32n)),Word.zero(32n),Field.wshr_zero(s,32n))

def low_zero(+s: Nat) -> {Right.low(s,0) == 0n : Nat}:
  %Equal.sym(Word(32n),Field.low(32n,s,Word.zero(32n)),Word.zero(32n),Field.low_zero(32n,s)) :
    {Word.to_nat(32n,_) == 0n : Nat}
  L.word_zero_nat(32n)

def join_zero(+k: Nat,+j: Nat,+v: U32) -> {Right.join(j,k,v,0) == U32.shln(v,k) : U32}:
  %Equal.sym(U32,U32.shrn(0,j),0,shr_zero(j)) : {U32.or(_,U32.shln(v,k)) == U32.shln(v,k) : U32}
  Field.u32_zero_or(U32.shln(v,k))

def explicit(+k: Nat,+j: Nat,+a: U32,+b: U32,+c: U32,+d: U32) ->
    {F.W4{Right.join(j,k,a,b),Right.join(j,k,b,c),Right.join(j,k,c,d),Right.join(j,k,d,0)} ==
      F.W4.shl.bits.go(k,j,F.W4{a,b,c,d}) : F.W4}:
  +u = U32.or(U32.shln(a,k),U32.shrn(b,j))
  +v = U32.or(U32.shln(b,k),U32.shrn(c,j))
  +w = U32.or(U32.shln(c,k),U32.shrn(d,j))
  +x = U32.shln(d,k)
  %Equal.sym(U32,Right.join(j,k,a,b),u,Field.u32_or_comm(U32.shrn(b,j),U32.shln(a,k))) :
    {F.W4{_,Right.join(j,k,b,c),Right.join(j,k,c,d),Right.join(j,k,d,0)} == F.W4{u,v,w,x} : F.W4}
  %Equal.sym(U32,Right.join(j,k,b,c),v,Field.u32_or_comm(U32.shrn(c,j),U32.shln(b,k))) :
    {F.W4{u,_,Right.join(j,k,c,d),Right.join(j,k,d,0)} == F.W4{u,v,w,x} : F.W4}
  %Equal.sym(U32,Right.join(j,k,c,d),w,Field.u32_or_comm(U32.shrn(d,j),U32.shln(c,k))) :
    {F.W4{u,v,_,Right.join(j,k,d,0)} == F.W4{u,v,w,x} : F.W4}
  %Equal.sym(U32,Right.join(j,k,d,0),x,join_zero(k,j,d)) : {F.W4{u,v,w,_} == F.W4{u,v,w,x} : F.W4}
  {==}

def cancel(+out: Nat,+v: Nat,+base: Nat,+k: Nat,+j: Nat,factor: {Nat.mul(L.pow2(k),L.pow2(j)) == base : Nat},
    e: {W.push(L.pow2(j),out,0n) == W.push(base,v,0n) : Nat}) -> {out == Nat.mul(v,L.pow2(k)) : Nat}:
  +p = L.pow2(j)
  +x = W.push(base,v,0n)
  +y = Nat.mul(v,L.pow2(k))
  +pos = Field.pow2_pos(j)
  +y_exact : {W.push(p,y,0n) == x : Nat} =
    (%Equal.sym(Nat,Nat.mul(y,p),Nat.mul(v,Nat.mul(L.pow2(k),p)),N.mul_assoc(v,L.pow2(k),p)) : {Nat.add(_,0n) == x : Nat}
     %Equal.sym(Nat,Nat.mul(L.pow2(k),p),base,factor) : {W.push(_,v,0n) == x : Nat}
     {==})
  +q = Nat.div(x,p)
  Equal.trans(Nat,out,q,y,L.div_unique(p,out,0n,x,pos,pos,e),Equal.sym(Nat,y,q,L.div_unique(p,y,0n,x,pos,pos,y_exact)))

def actual(+k: Nat,+j: Nat,+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,
    +sum: {Nat.add(k,j) == 32n : Nat},+factor: {Nat.mul(L.pow2(k),L.pow2(j)) == base : Nat},room: {Field.high(32n,j,Field.word(a)) == 0n : Nat}) ->
    {W.rank(F.W4.shl.bits.go(k,j,F.W4{a,b,c,d}),base) == Nat.mul(W.rank(F.W4{a,b,c,d},base),L.pow2(k)) : Nat}:
  +x = Right.join(j,k,a,b)
  +y = Right.join(j,k,b,c)
  +z = Right.join(j,k,c,d)
  +last = Right.join(j,k,d,0)
  +v = W.rank(F.W4{a,b,c,d},base)
  +w : F.W4 = F.W4{x,y,z,last}
  +q = W.rank(F.W4{U32.shrn(a,j),x,y,z},base)
  +hi = U32.to_nat(U32.shrn(a,j))
  +zero = Equal.trans(Nat,hi,Field.high(32n,j,Field.word(a)),0n,Field.shrn_high(j,a),room)
  +balance : {W.push(L.pow2(j),W.push(base,q,U32.to_nat(last)),Right.low(j,0)) == W.push(base,v,0n) : Nat} =
    Right.step(j,k,base,q,v,d,0,sum,factor,Right.rank_exact(j,k,base,a,b,c,d,sum,factor))
  +p = W.push(base,W.push(base,U32.to_nat(x),U32.to_nat(y)),U32.to_nat(z))
  +empty_high = W.rank(F.W4{0,x,y,z},base)
  +removed = Equal.cong(Nat,Nat,n => W.push(base,W.push(base,W.push(base,n,U32.to_nat(x)),U32.to_nat(y)),U32.to_nat(z)),hi,0n,zero)
  +trim = Equal.trans(Nat,q,empty_high,p,removed,Whole.rank3(base,x,y,z))
  +exact : {W.push(L.pow2(j),W.rank(w,base),0n) == W.push(base,v,0n) : Nat} =
    (%low_zero(j) : {W.push(L.pow2(j),W.rank(w,base),_) == W.push(base,v,0n) : Nat}
     %trim : {W.push(L.pow2(j),W.push(base,_,U32.to_nat(last)),Right.low(j,0)) == W.push(base,v,0n) : Nat}
     balance)
  %explicit(k,j,a,b,c,d) : {W.rank(_,base) == Nat.mul(v,L.pow2(k)) : Nat}
  cancel(W.rank(w,base),v,base,k,j,factor,exact)
