import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./decode-wire-line-proof.bend as Line
import ./decode-wire-num-proof.bend as Num
import ./decimal-div10-proof.bend as Radix
import ./decimal-string-proof.bend as S
import ./decimal-width-proof.bend as Width
import ./decimal-parse-proof.bend as Parse
import ./decimal-header-proof.bend as Header
import ../bignum/text-ascii-proof.bend as Digits
import ./length-range-proof.bend as Range
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def no_cr(+d: U32,h: N.lt(U32.to_nat(d),10n)) -> {U32.is_eq(U32.add(48,d),13) == False{} : Bool}:
  Digits.digit.elim(x => {U32.is_eq(U32.add(48,x),13) == False{} : Bool},d,h,{==},{==},{==},{==},{==},{==},{==},{==},{==},{==})

def no_dash(+d: U32,h: N.lt(U32.to_nat(d),10n)) -> {U32.is_eq(U32.add(48,d),45) == False{} : Bool}:
  Digits.digit.elim(x => {U32.is_eq(U32.add(48,x),45) == False{} : Bool},d,h,{==},{==},{==},{==},{==},{==},{==},{==},{==},{==})

def clean(+s: String,+from: Nat,+to: Nat,chain: S.Chain(s,from,to)) -> Line.NoCR(s):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c},+tail}:
      (+d,+size,code,rest) = chain
      ((%Equal.sym(U32,c,U32.add(48,d),code) : {U32.is_eq(_,13) == False{} : Bool}; no_cr(d,size)),
        clean(tail,Radix.pair(10n,from,U32.to_nat(d)),to,rest))

def nonempty(+s: String,h: Digits.Nonempty(s)) -> N.lt(0n,String.length(s)):
  match s:
    case SNil{}: Empty.absurd(N.lt(0n,0n),h)
    case SCon{c,tail}: {==}

def unsigned_sign(+s: String,+t: Tree.Tree<U32>,+i: U32,+e: U32,+from: Nat,+to: Nat,
    pos: N.lt(0n,String.length(s)),h: S.Chain(s,from,to),seen: P.Reads(s,t,i)) ->
    {Bool.and(U32.is_eq(P.peek(t,i),45),U32.is_lt(i,e)) == False{} : Bool} & P.Reads(s,t,i):
  match s:
    case SNil{}: Empty.absurd({Bool.and(U32.is_eq(P.peek(t,i),45),U32.is_lt(i,e)) == False{} : Bool} & Unit,N.lt_zero(0n,pos))
    case SCon{Chr{+c},+tail}:
      (+d,small,code,rest) = h
      (head,more) = seen
      +byte : {P.peek(t,i) == c : U32} = head
      flag : {Bool.and(U32.is_eq(P.peek(t,i),45),U32.is_lt(i,e)) == False{} : Bool} = (
        %Equal.sym(U32,P.peek(t,i),c,byte) : {Bool.and(U32.is_eq(_,45),U32.is_lt(i,e)) == False{} : Bool}
        %Equal.sym(U32,c,U32.add(48,d),code) : {Bool.and(U32.is_eq(_,45),U32.is_lt(i,e)) == False{} : Bool}
        %Equal.sym(Bool,U32.is_eq(U32.add(48,d),45),False{},no_dash(d,small)) : {Bool.and(_,U32.is_lt(i,e)) == False{} : Bool}
        {==})
      (flag,(byte,more))

def decode_digits(+neg: Bool,+s: String,+len: U32,+t: Tree.Tree<U32>,+i: U32,+e: U32,+h: U32,+l: U32,+k: U32,+b: Nat,+cap: Nat,
    bits: {k == 16 : U32},env: Radix.Radix<k,b,cap>,cap_pos: N.lt(0n,cap),bound: N.lt(Radix.number(cap,h,l),Nat.mul(cap,cap)),
    size: {U32.to_nat(U32.sub(e,i)) == String.length(s) : Nat},pos: N.lt(0n,String.length(s)),fits: N.le(String.length(s),19n),
    chain: S.Chain(s,0n,Radix.number(cap,h,l)),seen: P.Reads(s,t,i)) ->
    {R.num.digits(neg,Tree.reify(U32,t),len,i,e) == (D.Buf(len,t),R.Num{neg,h,l,True{}}) : Num.Digits}:
  +z = Width.zero_value(cap)
  Num.digits(neg,len,t,i,e,String.length(s),h,l,size,pos,fits,
    Parse.loop(s,t,i,0,0,h,l,k,b,cap,bits,env,cap_pos,bound,
      (%Equal.sym(Nat,Radix.number(cap,0,0),0n,z) : S.Chain(s,_,Radix.number(cap,h,l)); chain),seen))

def unsigned_finish(+s: String,+len: U32,+t: Tree.Tree<U32>,+i: U32,+e: U32,+h: U32,+l: U32,+k: U32,+b: Nat,+cap: Nat,
    bits: {k == 16 : U32},env: Radix.Radix<k,b,cap>,cap_pos: N.lt(0n,cap),bound: N.lt(Radix.number(cap,h,l),Nat.mul(cap,cap)),
    size: {U32.to_nat(U32.sub(e,i)) == String.length(s) : Nat},+pos: N.lt(0n,String.length(s)),fits: N.le(String.length(s),19n),
    chain: S.Chain(s,0n,Radix.number(cap,h,l)),
    pair: {Bool.and(U32.is_eq(P.peek(t,i),45),U32.is_lt(i,e)) == False{} : Bool} & P.Reads(s,t,i)) ->
    {R.num(D.Buf(len,t),i,e) == (D.Buf(len,t),R.Num{False{},h,l,True{}}) : Num.Digits}:
  (flag,reads) = pair
  Num.sign(len,t,i,e,False{},(D.Buf(len,t),R.Num{False{},h,l,True{}}),flag,
    decode_digits(False{},s,len,t,i,e,h,l,k,b,cap,bits,env,cap_pos,bound,size,pos,fits,chain,reads))

def unsigned(+s: String,+len: U32,+t: Tree.Tree<U32>,+i: U32,+e: U32,+h: U32,+l: U32,+k: U32,+b: Nat,+cap: Nat,
    bits: {k == 16 : U32},env: Radix.Radix<k,b,cap>,cap_pos: N.lt(0n,cap),bound: N.lt(Radix.number(cap,h,l),Nat.mul(cap,cap)),
    size: {U32.to_nat(U32.sub(e,i)) == String.length(s) : Nat},+pos: N.lt(0n,String.length(s)),fits: N.le(String.length(s),19n),
    +chain: S.Chain(s,0n,Radix.number(cap,h,l)),seen: P.Reads(s,t,i)) ->
    {R.num(D.Buf(len,t),i,e) == (D.Buf(len,t),R.Num{False{},h,l,True{}}) : Num.Digits}:
  unsigned_finish(s,len,t,i,e,h,l,k,b,cap,bits,env,cap_pos,bound,size,pos,fits,chain,unsigned_sign(s,t,i,e,0n,Radix.number(cap,h,l),pos,chain,seen))

def header_chain(+n: U32,+top: Nat,+top_word: {U32.to_nat(2147483648) == top : Nat},small: {U32.is_lt(n,2147483648) == True{} : Bool}) ->
    S.Chain(U32.show(n),0n,U32.to_nat(n)):
  +eq = Range.word_lt(n,2147483648,top,top_word,small)
  Header.show(U32.is_zero(n),n,{==},Header.enough(n,top,top_word,N.le_of_lt(U32.to_nat(n),top,eq)))

def header(+n: U32,+len: U32,+t: Tree.Tree<U32>,+i: U32,+e: U32,+k: U32,+b: Nat,+cap: Nat,+top: Nat,
    bits: {k == 16 : U32},env: Radix.Radix<k,b,cap>,cap_pos: N.lt(0n,cap),bound: N.lt(Radix.number(cap,0,n),Nat.mul(cap,cap)),
    top_word: {U32.to_nat(2147483648) == top : Nat},small: {U32.is_lt(n,2147483648) == True{} : Bool},
    size: {U32.to_nat(U32.sub(e,i)) == String.length(U32.show(n)) : Nat},seen: P.Reads(U32.show(n),t,i)) ->
    {R.num(D.Buf(len,t),i,e) == (D.Buf(len,t),R.Num{False{},0,n,True{}}) : Num.Digits}:
  +s = U32.show(n)
  +z : {Radix.number(cap,0,n) == U32.to_nat(n) : Nat} = (
    %Equal.sym(Nat,Nat.mul(0n,cap),0n,N.zero_mul(cap)) : {Nat.add(_,U32.to_nat(n)) == U32.to_nat(n) : Nat}
    {==})
  unsigned(s,len,t,i,e,0,n,k,b,cap,bits,env,cap_pos,bound,size,nonempty(s,Digits.u32.nonempty(n)),
    N.le_trans(String.length(s),10n,19n,Header.length(U32.is_zero(n),n),{==}),
    (%Equal.sym(Nat,Radix.number(cap,0,n),U32.to_nat(n),z) : S.Chain(s,0n,_); header_chain(n,top,top_word,small)),seen)
