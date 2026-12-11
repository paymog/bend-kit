import Base
import bend-kit-int@0.2.0.0/int.bend as I

def lower(+n: Nat,+k: Nat,w: Word(Nat.add(n,k))) -> Word(n):
  I.Int.ext(n,Nat.add(n,k),False{},w)

def fill(n: Nat,+k: Nat,+b: Bool,+w: Word(Nat.add(n,k))) ->
  {I.Int.ext(n,Nat.add(n,k),b,w) == lower(n,k,w) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      match w:
        case WCon{+a,+t}:
          Equal.cong(Word(p),Word(1n+p),v => WCon{a,v},I.Int.ext(p,Nat.add(p,k),b,t),lower(p,k,t),fill(p,k,b,t))

def lift(+n: Nat,+k: Nat,+a: Word(Nat.add(n,k)),+b: Word(Nat.add(n,k)),+bit: Bool,+c: Bool,
  e: {lower(n,k,Word.adc(Nat.add(n,k),a,b,False{},c)) == Word.adc(n,lower(n,k,a),lower(n,k,b),False{},c) : Word(n)}) ->
  {WCon{bit,lower(n,k,Word.adc(Nat.add(n,k),a,b,False{},c))} == WCon{bit,Word.adc(n,lower(n,k,a),lower(n,k,b),False{},c)} : Word(1n+n)}:
  Equal.cong(Word(n),Word(1n+n),v => WCon{bit,v},lower(n,k,Word.adc(Nat.add(n,k),a,b,False{},c)),Word.adc(n,lower(n,k,a),lower(n,k,b),False{},c),e)

def adc(n: Nat,+k: Nat,+a: Word(Nat.add(n,k)),+b: Word(Nat.add(n,k)),c: Bool) ->
  {lower(n,k,Word.adc(Nat.add(n,k),a,b,False{},c)) == Word.adc(n,lower(n,k,a),lower(n,k,b),False{},c) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      match a b c:
        case WCon{False{},+a1} WCon{False{},+b1} False{}:
          lift(p,k,a1,b1,False{},False{},adc(p,k,a1,b1,False{}))
        case WCon{False{},+a1} WCon{False{},+b1} True{}:
          lift(p,k,a1,b1,True{},False{},adc(p,k,a1,b1,False{}))
        case WCon{False{},+a1} WCon{True{},+b1} False{}:
          lift(p,k,a1,b1,True{},False{},adc(p,k,a1,b1,False{}))
        case WCon{False{},+a1} WCon{True{},+b1} True{}:
          lift(p,k,a1,b1,False{},True{},adc(p,k,a1,b1,True{}))
        case WCon{True{},+a1} WCon{False{},+b1} False{}:
          lift(p,k,a1,b1,True{},False{},adc(p,k,a1,b1,False{}))
        case WCon{True{},+a1} WCon{False{},+b1} True{}:
          lift(p,k,a1,b1,False{},True{},adc(p,k,a1,b1,True{}))
        case WCon{True{},+a1} WCon{True{},+b1} False{}:
          lift(p,k,a1,b1,False{},True{},adc(p,k,a1,b1,True{}))
        case WCon{True{},+a1} WCon{True{},+b1} True{}:
          lift(p,k,a1,b1,True{},True{},adc(p,k,a1,b1,True{}))

def narrow(+w: Word(64n)) -> {I.I64.to_u32(I.I64{w}) == U32{lower(32n,32n,w)} : U32}:
  Equal.cong(Word(32n),U32,v => U32{v},I.Int.sext(32n,64n,w),lower(32n,32n,w),fill(32n,32n,I.Int.msb(64n,w),w))

def add(+a: Word(64n),+b: Word(64n)) ->
  {I.I64.to_u32(I.I64{Word.add(64n,a,b)}) == U32.add(I.I64.to_u32(I.I64{a}),I.I64.to_u32(I.I64{b})) : U32}:
  %Equal.sym(U32,I.I64.to_u32(I.I64{Word.add(64n,a,b)}),U32{lower(32n,32n,Word.add(64n,a,b))},narrow(Word.add(64n,a,b))) :
    {_ == U32.add(I.I64.to_u32(I.I64{a}),I.I64.to_u32(I.I64{b})) : U32}
  %Equal.sym(U32,I.I64.to_u32(I.I64{a}),U32{lower(32n,32n,a)},narrow(a)) :
    {U32{lower(32n,32n,Word.add(64n,a,b))} == U32.add(_,I.I64.to_u32(I.I64{b})) : U32}
  %Equal.sym(U32,I.I64.to_u32(I.I64{b}),U32{lower(32n,32n,b)},narrow(b)) :
    {U32{lower(32n,32n,Word.add(64n,a,b))} == U32.add(U32{lower(32n,32n,a)},_) : U32}
  Equal.cong(Word(32n),U32,v => U32{v},lower(32n,32n,Word.add(64n,a,b)),Word.add(32n,lower(32n,32n,a),lower(32n,32n,b)),adc(32n,32n,a,b,False{}))
