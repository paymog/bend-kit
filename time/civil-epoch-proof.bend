import Base
import ../lemmas/word-arithmetic-proof.bend as Ring
import ./pure.bend as T
import bend-kit-int@0.3.0.0/int.bend as I
import ./word64-proof.bend as B64
import ./civil-word-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N


def restore(+a: I.I64,+b: I.I64) -> {I.I64.add(I.I64.sub(a,b),b) == a : I.I64}:
  +x = B64.bits(a)
  +y = B64.bits(b)
  +d = I.I64.sub(a,b)
  B64.by_bits(I.I64.add(d,b),a,
    (%Equal.sym(Word(64n),B64.bits(I.I64.add(d,b)),Word.add(64n,B64.bits(d),y),B64.add(d,b)) : {_ == x : Word(64n)};
     %Equal.sym(Word(64n),B64.bits(d),Word.sub(64n,x,y),B64.sub(a,b)) : {Word.add(64n,_,y) == x : Word(64n)};
     Ring.restore.plus(64n,x,y,True{})))

def unshift(+d: T.Date) -> {I.I64.add(T.Date.to_days(d),T.i64(T.Z.EPOCH())) == T.i64(T.Date.to_z(d)) : I.I64}:
  restore(T.i64(T.Date.to_z(d)),T.i64(T.Z.EPOCH()))

def widen.roundtrip(+x: U32) -> {I.I64.to_u32(T.i64(x)) == x : U32}: {==}

def xor.false(b: Bool) -> {Bool.xor(b,False{}) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def xor.zero(n: Nat,+w: Word(n)) -> {Word.xor(n,w,Word.zero(n)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+ +p:
      match w:
        case WCon{+h,+t}:
          %Equal.sym(Bool,Bool.xor(h,False{}),h,xor.false(h)) : {WCon{_,Word.xor(p,t,Word.zero(p))} == WCon{h,t} : Word(1n+p)}
          Equal.cong(Word(p),Word(1n+p),v => WCon{h,v},Word.xor(p,t,Word.zero(p)),t,xor.zero(p,t))

def widened(+a: U32,+b: U32) -> {I.I64.cmp(T.i64(a),T.i64(b)) == U32.cmp(a,b) : Cmp}:
  U32{+x} = a
  U32{+y} = b
  %Equal.sym(Word(32n),Word.xor(32n,x,Word.zero(32n)),x,xor.zero(32n,x)) : {Word.cmp(32n,_,Word.xor(32n,y,Word.zero(32n))) == Word.cmp(32n,x,y) : Cmp}
  %Equal.sym(Word(32n),Word.xor(32n,y,Word.zero(32n)),y,xor.zero(32n,y)) : {Word.cmp(32n,x,_) == Word.cmp(32n,x,y) : Cmp}
  {==}

def bridge(+d: T.Date,+z: U32,+out: T.Date,e: {T.Date.to_z(d) == z : U32},
  lo: {I.I64.is_ge(T.i64(z),T.i64(146037)) == True{} : Bool},hi: {I.I64.is_le(T.i64(z),T.i64(3798461)) == True{} : Bool},
  decoded: {T.Date.of_z(z) == out : T.Date}) ->
  {T.Date.of_days(T.Date.to_days(d)) == Some{out} : Maybe<&2,T.Date>}:
  +day = I.I64.add(T.Date.to_days(d),T.i64(T.Z.EPOCH()))
  +w = T.i64(z)
  +eq = Equal.trans(I.I64,day,T.i64(T.Date.to_z(d)),w,unshift(d),Equal.cong(U32,I.I64,T.i64,T.Date.to_z(d),z,e))
  %Equal.sym(I.I64,day,w,eq) :
    {T.Date.of_z.if(Bool.and(I.I64.is_ge(_,T.i64(146037)),I.I64.is_le(_,T.i64(3798461))),I.I64.to_u32(_)) == Some{out} : Maybe<&2,T.Date>}
  %Equal.sym(Bool,I.I64.is_ge(w,T.i64(146037)),True{},lo) :
    {T.Date.of_z.if(Bool.and(_,I.I64.is_le(w,T.i64(3798461))),I.I64.to_u32(w)) == Some{out} : Maybe<&2,T.Date>}
  %Equal.sym(Bool,I.I64.is_le(w,T.i64(3798461)),True{},hi) : {T.Date.of_z.if(_,I.I64.to_u32(w)) == Some{out} : Maybe<&2,T.Date>}
  %Equal.sym(U32,I.I64.to_u32(w),z,widen.roundtrip(z)) : {Some{T.Date.of_z(_)} == Some{out} : Maybe<&2,T.Date>}
  Equal.cong(T.Date,Maybe<&2,T.Date>,v => Some{v},T.Date.of_z(z),out,decoded)
