import Base
import bend-kit-json@0.7.3.3/json.bend as Ref
import ../regex/regex.bend as R
import ../regex/utf8-proof.bend as Decode
import ../bits/field-proof.bend as Field
import ../encoding/utf8-spec.bend as Utf8

def and_true(a: Bool) -> {Bool.and(a,True{}) == a : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def checked3_guard(c: Bool,+a: Bool,+b: Bool,+x: Bool) ->
    {(((a && b) && x) && c) == (((c && a) && b) && x) : Bool}:
  match c:
    case True{}: and_true(Bool.and(Bool.and(a,b),x))
    case False{}: Field.and_false(Bool.and(Bool.and(a,b),x))

def checked3(+a: U32,+b: U32,+c: U32) -> {Decode.good3(a,b,c,Ref.utf8.c3(a,b,c)) == Ref.utf8.ok3(a,b,c) : Bool}:
  +lo = U32.is_le(224,a)
  +hi = U32.is_lt(a,240)
  +v = Ref.utf8.c3(a,b,c)
  Equal.cong(Bool,Bool,w => w && U32.is_le(2048,v) && (U32.is_lt(v,55296) || U32.is_lt(57343,v)),
    lo && hi && Ref.cont(b) && Ref.cont(c), Ref.cont(c) && lo && hi && Ref.cont(b),
    checked3_guard(Ref.cont(c),lo,hi,Ref.cont(b)))

def checked4_guard(z: Bool,y: Bool,+a: Bool,+b: Bool,+x: Bool) ->
    {((((a && b) && x) && y) && z) == ((((z && y) && a) && b) && x) : Bool}:
  match z y:
    case True{} True{}:
      Equal.trans(Bool,Bool.and(Bool.and(Bool.and(Bool.and(a,b),x),True{}),True{}),Bool.and(Bool.and(Bool.and(a,b),x),True{}),
        Bool.and(Bool.and(a,b),x),and_true(Bool.and(Bool.and(Bool.and(a,b),x),True{})),and_true(Bool.and(Bool.and(a,b),x)))
    case True{} False{}:
      Equal.trans(Bool,Bool.and(Bool.and(Bool.and(Bool.and(a,b),x),False{}),True{}),Bool.and(Bool.and(Bool.and(a,b),x),False{}),
        False{},and_true(Bool.and(Bool.and(Bool.and(a,b),x),False{})),Field.and_false(Bool.and(Bool.and(a,b),x)))
    case False{} _:
      Field.and_false(Bool.and(Bool.and(Bool.and(a,b),x),y))

def checked4(+a: U32,+b: U32,+c: U32,+d: U32) -> {Decode.good4(a,b,c,d,Ref.utf8.c4(a,b,c,d)) == Ref.utf8.ok4(a,b,c,d) : Bool}:
  +v = Ref.utf8.c4(a,b,c,d)
  Equal.cong(Bool,Bool,w => w && U32.is_le(65536,v) && U32.is_le(v,1114111),
    U32.is_le(240,a) && U32.is_lt(a,248) && Ref.cont(b) && Ref.cont(c) && Ref.cont(d),
    Ref.cont(d) && Ref.cont(c) && U32.is_le(240,a) && U32.is_lt(a,248) && Ref.cont(b),
    checked4_guard(Ref.cont(d),Ref.cont(c),U32.is_le(240,a),U32.is_lt(a,248),Ref.cont(b)))

def lift(d: R.Dc) -> Ref.Cp:
  match d:
    case R.DEnd{}: Ref.Cp{0,0}
    case R.Dc{v,+n}: Bool.pick(Ref.Cp,U32.is_eq(n,1),Ref.Cp{0,0},Ref.Cp{v,n})

def pick(a: Bool,b: Bool,c: Bool,+x: U32,+y: U32,+z: U32) ->
    {lift(R.dec.pick(a,b,c,x,y,z)) ==
      Bool.pick(Ref.Cp,a,Ref.Cp{x,2},Bool.pick(Ref.Cp,b,Ref.Cp{y,3},Bool.pick(Ref.Cp,c,Ref.Cp{z,4},Ref.Cp{0,0}))) : Ref.Cp}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def bridge(+a: U32,+b: U32,+c: U32,+d: U32) -> {lift(R.dec.n(a,b,c,d)) == Ref.utf8.n(a,b,c,d) : Ref.Cp}:
  +x = Ref.utf8.c2(a,b)
  +y = Ref.utf8.c3(a,b,c)
  +z = Ref.utf8.c4(a,b,c,d)
  +ok2 = Ref.utf8.ok2(a,b)
  %checked3(a,b,c) : {lift(R.dec.n(a,b,c,d)) == Bool.pick(Ref.Cp,ok2,Ref.Cp{x,2},Bool.pick(Ref.Cp,_,Ref.Cp{y,3},Bool.pick(Ref.Cp,Ref.utf8.ok4(a,b,c,d),Ref.Cp{z,4},Ref.Cp{0,0}))) : Ref.Cp}
  %checked4(a,b,c,d) : {lift(R.dec.n(a,b,c,d)) == Bool.pick(Ref.Cp,ok2,Ref.Cp{x,2},Bool.pick(Ref.Cp,Decode.good3(a,b,c,y),Ref.Cp{y,3},Bool.pick(Ref.Cp,_,Ref.Cp{z,4},Ref.Cp{0,0}))) : Ref.Cp}
  pick(ok2,Decode.good3(a,b,c,y),Decode.good4(a,b,c,d,z),x,y,z)

def two(+c: U32,+after: U32,+next: U32,lo: {U32.is_le(128,c) == True{} : Bool},hi: {U32.is_le(c,2047) == True{} : Bool}) ->
    {Ref.utf8.n(Decode.two.lead(c),Utf8.digit(c,0n),after,next) == Ref.Cp{c,2} : Ref.Cp}:
  %bridge(Decode.two.lead(c),Utf8.digit(c,0n),after,next) : {_ == Ref.Cp{c,2} : Ref.Cp}
  Equal.cong(R.Dc,Ref.Cp,lift,R.dec.n(Decode.two.lead(c),Utf8.digit(c,0n),after,next),R.Dc{c,2},Decode.decode.two(c,after,next,lo,hi))

def three(+c: U32,+after: U32,lo: {U32.is_le(2048,c) == True{} : Bool},hi: {U32.is_le(c,65535) == True{} : Bool},
    scalar: {Bool.or(U32.is_le(c,55295),U32.is_le(57344,c)) == True{} : Bool}) ->
    {Ref.utf8.n(Decode.three.lead(c),Utf8.digit(c,6n),Utf8.digit(c,0n),after) == Ref.Cp{c,3} : Ref.Cp}:
  %bridge(Decode.three.lead(c),Utf8.digit(c,6n),Utf8.digit(c,0n),after) : {_ == Ref.Cp{c,3} : Ref.Cp}
  Equal.cong(R.Dc,Ref.Cp,lift,R.dec.n(Decode.three.lead(c),Utf8.digit(c,6n),Utf8.digit(c,0n),after),R.Dc{c,3},Decode.decode.three(c,after,lo,hi,scalar))

def four(+c: U32,lo: {U32.is_le(65536,c) == True{} : Bool},hi: {U32.is_le(c,1114111) == True{} : Bool}) ->
    {Ref.utf8.n(Decode.four.lead(c),Utf8.digit(c,12n),Utf8.digit(c,6n),Utf8.digit(c,0n)) == Ref.Cp{c,4} : Ref.Cp}:
  %bridge(Decode.four.lead(c),Utf8.digit(c,12n),Utf8.digit(c,6n),Utf8.digit(c,0n)) : {_ == Ref.Cp{c,4} : Ref.Cp}
  Equal.cong(R.Dc,Ref.Cp,lift,R.dec.n(Decode.four.lead(c),Utf8.digit(c,12n),Utf8.digit(c,6n),Utf8.digit(c,0n)),R.Dc{c,4},Decode.decode.four(c,lo,hi))
