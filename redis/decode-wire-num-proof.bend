import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./decimal-parse-proof.bend as Parse
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Digits() -> Type:
  Bytes.Bytes & R.Num

def digits(+neg: Bool,+len: U32,+t: Tree.Tree<U32>,+s: U32,+e: U32,+n: Nat,+hi: U32,+lo: U32,
    +size: {U32.to_nat(U32.sub(e,s)) == n : Nat},pos: N.lt(0n,n),fits: N.le(n,19n),
    ran: {Parse.read(n,t,s,0,0) == Parse.result(t,hi,lo) : Array<U32> & U32 & U32 & Bool}) ->
    {R.num.digits(neg,Tree.reify(U32,t),len,s,e) == (D.Buf(len,t),R.Num{neg,hi,lo,True{}}) : Digits}:
  +k = U32.sub(e,s)
  +nonempty : {U32.is_lt(0,k) == True{} : Bool} = (%Equal.sym(Bool,U32.is_lt(0,k),Nat.is_lt(0n,U32.to_nat(k)),L.u32_is_lt_nat(0,k)) : {_ == True{} : Bool}; %Equal.sym(Nat,U32.to_nat(k),n,size) : {Nat.is_lt(0n,_) == True{} : Bool}; pos)
  +small : {U32.is_le(k,19) == True{} : Bool} = (%Equal.sym(Bool,U32.is_le(k,19),Nat.is_le(U32.to_nat(k),19n),L.u32_is_le_nat(k,19)) : {_ == True{} : Bool}; %Equal.sym(Nat,U32.to_nat(k),n,size) : {Nat.is_le(_,19n) == True{} : Bool}; fits)
  %Equal.sym(Bool,U32.is_lt(0,k),True{},nonempty) :
    {R.num.fin(neg,len,R.num.go(U32.to_nat(k),Bytes.peek(Tree.reify(U32,t),s),s,0,0,Bool.and(_,U32.is_le(k,19)))) == (D.Buf(len,t),R.Num{neg,hi,lo,True{}}) : Digits}
  %Equal.sym(Bool,U32.is_le(k,19),True{},small) :
    {R.num.fin(neg,len,R.num.go(U32.to_nat(k),Bytes.peek(Tree.reify(U32,t),s),s,0,0,_)) == (D.Buf(len,t),R.Num{neg,hi,lo,True{}}) : Digits}
  %Equal.sym(Nat,U32.to_nat(k),n,size) : {R.num.fin(neg,len,Parse.read(_,t,s,0,0)) == (D.Buf(len,t),R.Num{neg,hi,lo,True{}}) : Digits}
  Equal.cong(Array<U32> & U32 & U32 & Bool,Digits,R.num.fin(neg,len),Parse.read(n,t,s,0,0),Parse.result(t,hi,lo),ran)

def sign(+len: U32,+t: Tree.Tree<U32>,+s: U32,+e: U32,+neg: Bool,-want: Digits,
    reads: {Bool.and(U32.is_eq(P.peek(t,s),45),U32.is_lt(s,e)) == neg : Bool},
    parsed: {R.num.digits(neg,Tree.reify(U32,t),len,Bool.pick(U32,neg,U32.add(s,1),s),e) == want : Digits}) ->
    {R.num(D.Buf(len,t),s,e) == want : Digits}:
  %Equal.sym(Array<U32> & U32,Bytes.peek(Tree.reify(U32,t),s),(Tree.reify(U32,t),P.peek(t,s)),Hub.peek(t,s)) :
    {R.num.sign(len,s,e,_) == want : Digits}
  +z = Bool.and(U32.is_eq(P.peek(t,s),45),U32.is_lt(s,e))
  %Equal.sym(Bool,z,neg,reads) : {R.num.digits(_,Tree.reify(U32,t),len,Bool.pick(U32,_,U32.add(s,1),s),e) == want : Digits}
  parsed

def unsigned_length(+n: U32,small: {U32.is_lt(n,2147483648) == True{} : Bool}) -> {R.len.of(R.Num{False{},0,n,True{}}) == n : U32}:
  %Equal.sym(Bool,U32.is_lt(n,2147483648),True{},small) : {Bool.pick(U32,_,n,4294967294) == n : U32}
  {==}

def positive_int(+hi: U32,+lo: U32,small: {U32.is_lt(hi,2147483648) == True{} : Bool}) ->
    {R.int.of(R.Num{False{},hi,lo,True{}}) == Some{R.Int{hi,lo}} : Maybe<&1,R.Val>}:
  %Equal.sym(Bool,U32.is_lt(hi,2147483648),True{},small) :
    {R.int.val(Bool.and(True{},Bool.or(_,False{})),False{},hi,lo) == Some{R.Int{hi,lo}} : Maybe<&1,R.Val>}
  {==}

def negative_int(+hi: U32,+lo: U32,valid: {Bool.or(U32.is_lt(hi,2147483648),Bool.and(U32.is_eq(hi,2147483648),U32.is_eq(lo,0))) == True{} : Bool}) ->
    {R.int.of(R.Num{True{},hi,lo,True{}}) == Some{R.int.mk(R.i64.neg(hi,lo))} : Maybe<&1,R.Val>}:
  %Equal.sym(Bool,Bool.or(U32.is_lt(hi,2147483648),Bool.and(U32.is_eq(hi,2147483648),U32.is_eq(lo,0))),True{},valid) :
    {R.int.val(Bool.and(True{},_),True{},hi,lo) == Some{R.int.mk(R.i64.neg(hi,lo))} : Maybe<&1,R.Val>}
  {==}
