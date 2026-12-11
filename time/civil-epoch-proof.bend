import Base
import ./pure.bend as T
import bend-kit-int@0.2.0.0/int.bend as I
import ./civil-word-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def restore.plus(n: Nat,+a: Word(n),+b: Word(n),c: Bool) ->
  {Word.adc(n,Word.adc(n,a,b,True{},c),b,False{},Bool.not(c)) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}: {==}
    case 1n+ +p:
      match a b c:
        case WCon{False{},+x} WCon{False{},+y} False{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{False{},v},Word.adc(p,Word.adc(p,x,y,True{},False{}),y,False{},True{}),x,restore.plus(p,x,y,False{}))
        case WCon{False{},+x} WCon{False{},+y} True{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{False{},v},Word.adc(p,Word.adc(p,x,y,True{},True{}),y,False{},False{}),x,restore.plus(p,x,y,True{}))
        case WCon{False{},+x} WCon{True{},+y} False{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{False{},v},Word.adc(p,Word.adc(p,x,y,True{},False{}),y,False{},True{}),x,restore.plus(p,x,y,False{}))
        case WCon{False{},+x} WCon{True{},+y} True{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{False{},v},Word.adc(p,Word.adc(p,x,y,True{},False{}),y,False{},True{}),x,restore.plus(p,x,y,False{}))
        case WCon{True{},+x} WCon{False{},+y} False{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{True{},v},Word.adc(p,Word.adc(p,x,y,True{},True{}),y,False{},False{}),x,restore.plus(p,x,y,True{}))
        case WCon{True{},+x} WCon{False{},+y} True{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{True{},v},Word.adc(p,Word.adc(p,x,y,True{},True{}),y,False{},False{}),x,restore.plus(p,x,y,True{}))
        case WCon{True{},+x} WCon{True{},+y} False{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{True{},v},Word.adc(p,Word.adc(p,x,y,True{},False{}),y,False{},True{}),x,restore.plus(p,x,y,False{}))
        case WCon{True{},+x} WCon{True{},+y} True{}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{True{},v},Word.adc(p,Word.adc(p,x,y,True{},True{}),y,False{},False{}),x,restore.plus(p,x,y,True{}))

def restore(+a: I.I64,+b: I.I64) -> {I.I64.add(I.I64.sub(a,b),b) == a : I.I64}:
  I.I64{+x} = a
  I.I64{+y} = b
  Equal.cong(Word(64n),I.I64,v => I.I64{v},Word.add(64n,Word.sub(64n,x,y),y),x,restore.plus(64n,x,y,True{}))

def unshift(+d: T.Date) -> {I.I64.add(T.Date.to_days(d),T.i64(T.Z.EPOCH())) == T.i64(T.Date.to_z(d)) : I.I64}:
  restore(T.i64(T.Date.to_z(d)),T.i64(T.Z.EPOCH()))

def narrow.ext(n: Nat,+k: Nat,+w: Word(n),fill: Bool,sign: Bool) -> {I.Int.ext(n,Nat.add(n,k),sign,I.Int.ext(Nat.add(n,k),n,fill,w)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+ +p:
      match w:
        case WCon{+h,+t}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{h,v},I.Int.ext(p,Nat.add(p,k),sign,I.Int.ext(Nat.add(p,k),p,fill,t)),t,narrow.ext(p,k,t,fill,sign))

def widen.roundtrip(+x: U32) -> {I.I64.to_u32(T.i64(x)) == x : U32}:
  U32{+w} = x
  +big = I.Int.ext(64n,32n,False{},w)
  Equal.cong(Word(32n),U32,v => U32{v},I.Int.ext(32n,64n,I.Int.msb(64n,big),big),w,narrow.ext(32n,32n,w,False{},I.Int.msb(64n,big)))

def cmp.self(n: Nat,+w: Word(n)) -> {Word.cmp(n,w,w) == EQ{} : Cmp}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      match w:
        case WCon{False{},+t}:
          %Equal.sym(Cmp,Word.cmp(p,t,t),EQ{},cmp.self(p,t)) : {Word.cmp.fin(False{},False{},_) == EQ{} : Cmp}
          {==}
        case WCon{True{},+t}:
          %Equal.sym(Cmp,Word.cmp(p,t,t),EQ{},cmp.self(p,t)) : {Word.cmp.fin(True{},True{},_) == EQ{} : Cmp}
          {==}

def xor.false(b: Bool) -> {Bool.xor(b,False{}) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def padded(+n: Nat,+t: Nat) -> Nat: 1n+Nat.add(n,t)

def signed.ext(+n: Nat,+t: Nat,w: Word(n)) -> Word(padded(n,t)):
  Word.xor(padded(n,t),I.Int.ext(padded(n,t),n,False{},w),I.Int.min(padded(n,t),True{}))

def compare(n: Nat,+t: Nat,+a: Word(n),+b: Word(n)) ->
  {Word.cmp(padded(n,t),signed.ext(n,t,a),signed.ext(n,t,b)) == Word.cmp(n,a,b) : Cmp}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: cmp.self(padded(0n,t),signed.ext(0n,t,WNil{}))
    case 1n+ +p:
      match a b:
        case WCon{+x,+xs} WCon{+y,+ys}:
          +l = Word.cmp(padded(p,t),signed.ext(p,t,xs),signed.ext(p,t,ys))
          +r = Word.cmp(p,xs,ys)
          %Equal.sym(Bool,Bool.xor(x,False{}),x,xor.false(x)) : {Word.cmp.fin(_,Bool.xor(y,False{}),l) == Word.cmp.fin(x,y,r) : Cmp}
          %Equal.sym(Bool,Bool.xor(y,False{}),y,xor.false(y)) : {Word.cmp.fin(x,_,l) == Word.cmp.fin(x,y,r) : Cmp}
          Equal.cong(Cmp,Cmp,u => Word.cmp.fin(x,y,u),l,r,compare(p,t,xs,ys))

def widened(+a: U32,+b: U32) -> {I.I64.cmp(T.i64(a),T.i64(b)) == U32.cmp(a,b) : Cmp}:
  U32{x} = a
  U32{y} = b
  compare(32n,31n,x,y)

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
