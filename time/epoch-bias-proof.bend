import Base
import bend-kit-int@0.2.0.0/int.bend as I

def bias(+n: Nat,w: Word(n)) -> Word(n):
  Word.xor(n,w,I.Int.min(n,True{}))

def tail(+p: Nat,+x: Word(1n+p),+y: Word(1n+p),+bit: Bool,+carry: Bool,
  e: {bias(1n+p,Word.adc(1n+p,x,y,False{},carry)) == Word.adc(1n+p,bias(1n+p,x),y,False{},carry) : Word(1n+p)}) ->
  {WCon{bit,bias(1n+p,Word.adc(1n+p,x,y,False{},carry))} == WCon{bit,Word.adc(1n+p,bias(1n+p,x),y,False{},carry)} : Word(2n+p)}:
  Equal.cong(Word(1n+p),Word(2n+p),w => WCon{bit,w},bias(1n+p,Word.adc(1n+p,x,y,False{},carry)),Word.adc(1n+p,bias(1n+p,x),y,False{},carry),e)

def adc(n: Nat,+a: Word(n),+b: Word(n),c: Bool) ->
  {bias(n,Word.adc(n,a,b,False{},c)) == Word.adc(n,bias(n,a),b,False{},c) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n:
      match a b c:
        case WCon{False{},WNil{}} WCon{False{},WNil{}} False{}: {==}
        case WCon{False{},WNil{}} WCon{False{},WNil{}} True{}: {==}
        case WCon{False{},WNil{}} WCon{True{},WNil{}} False{}: {==}
        case WCon{False{},WNil{}} WCon{True{},WNil{}} True{}: {==}
        case WCon{True{},WNil{}} WCon{False{},WNil{}} False{}: {==}
        case WCon{True{},WNil{}} WCon{False{},WNil{}} True{}: {==}
        case WCon{True{},WNil{}} WCon{True{},WNil{}} False{}: {==}
        case WCon{True{},WNil{}} WCon{True{},WNil{}} True{}: {==}
    case 2n+ +p:
      match a b c:
        case WCon{False{},+x} WCon{False{},+y} False{}:
          tail(p,x,y,False{},False{},adc(1n+p,x,y,False{}))
        case WCon{False{},+x} WCon{False{},+y} True{}:
          tail(p,x,y,True{},False{},adc(1n+p,x,y,False{}))
        case WCon{False{},+x} WCon{True{},+y} False{}:
          tail(p,x,y,True{},False{},adc(1n+p,x,y,False{}))
        case WCon{False{},+x} WCon{True{},+y} True{}:
          tail(p,x,y,False{},True{},adc(1n+p,x,y,True{}))
        case WCon{True{},+x} WCon{False{},+y} False{}:
          tail(p,x,y,True{},False{},adc(1n+p,x,y,False{}))
        case WCon{True{},+x} WCon{False{},+y} True{}:
          tail(p,x,y,False{},True{},adc(1n+p,x,y,True{}))
        case WCon{True{},+x} WCon{True{},+y} False{}:
          tail(p,x,y,False{},True{},adc(1n+p,x,y,True{}))
        case WCon{True{},+x} WCon{True{},+y} True{}:
          tail(p,x,y,True{},True{},adc(1n+p,x,y,True{}))

def add(+n: Nat,+a: Word(n),+b: Word(n)) -> {bias(n,Word.add(n,a,b)) == Word.add(n,bias(n,a),b) : Word(n)}:
  adc(n,a,b,False{})
