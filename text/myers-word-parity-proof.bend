import Base
import ../lemmas/perfect.bend as P

def low_word(+n: Nat,w: Word(1n+n)) -> Bool:
  WCon{b,_} = w
  b

def low(w: U32) -> Bool:
  U32{x} = w
  low_word(31n,x)

def xor(a: Bool,b: Bool) -> Bool:
  match a:
    case False{}: b
    case True{}: Bool.not(b)

def word_add(+n: Nat,a: Word(1n+n),b: Word(1n+n)) ->
  {low_word(n,Word.add(1n+n,a,b)) == xor(low_word(n,a),low_word(n,b)) : Bool}:
  match a b:
    case WCon{True{},_} WCon{True{},_}: {==}
    case WCon{True{},_} WCon{False{},_}: {==}
    case WCon{False{},_} WCon{True{},_}: {==}
    case WCon{False{},_} WCon{False{},_}: {==}

def word_sub(+n: Nat,a: Word(1n+n),b: Word(1n+n)) ->
  {low_word(n,Word.sub(1n+n,a,b)) == xor(low_word(n,a),low_word(n,b)) : Bool}:
  match a b:
    case WCon{True{},_} WCon{True{},_}: {==}
    case WCon{True{},_} WCon{False{},_}: {==}
    case WCon{False{},_} WCon{True{},_}: {==}
    case WCon{False{},_} WCon{False{},_}: {==}

def add(a: U32,b: U32) -> {low(U32.add(a,b)) == xor(low(a),low(b)) : Bool}:
  match a b:
    case U32{u} U32{v}: word_add(31n,u,v)

def sub(a: U32,b: U32) -> {low(U32.sub(a,b)) == xor(low(a),low(b)) : Bool}:
  match a b:
    case U32{u} U32{v}: word_sub(31n,u,v)

def and_zero(n: Nat,w: Word(n)) -> {Word.and(n,w,P.zw(n)) == P.zw(n) : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+ +p WCon{False{},+z}:
      Equal.cong(Word(p),Word(1n+p),v => WCon{False{},v},Word.and(p,z,P.zw(p)),P.zw(p),and_zero(p,z))
    case 1n+ +p WCon{True{},+z}:
      Equal.cong(Word(p),Word(1n+p),v => WCon{False{},v},Word.and(p,z,P.zw(p)),P.zw(p),and_zero(p,z))

def and_one(+n: Nat,w: Word(1n+n)) ->
  {Word.and(1n+n,w,WCon{True{},P.zw(n)}) == WCon{low_word(n,w),P.zw(n)} : Word(1n+n)}:
  match w:
    case WCon{False{},+z}: Equal.cong(Word(n),Word(1n+n),v => WCon{False{},v},Word.and(n,z,P.zw(n)),P.zw(n),and_zero(n,z))
    case WCon{True{},+z}: Equal.cong(Word(n),Word(1n+n),v => WCon{True{},v},Word.and(n,z,P.zw(n)),P.zw(n),and_zero(n,z))

def is_odd(x: U32) -> {U32.is_eq(U32.and(x,1),1) == low(x) : Bool}:
  match x:
    case U32{WCon{False{},+xs}}:
      %Equal.sym(Word(32n),Word.and(32n,WCon{False{},xs},WCon{True{},P.zw(31n)}),WCon{False{},P.zw(31n)},and_one(31n,WCon{False{},xs})) :
        {U32.is_eq(U32{_},1) == False{} : Bool}
      {==}
    case U32{WCon{True{},+xs}}:
      %Equal.sym(Word(32n),Word.and(32n,WCon{True{},xs},WCon{True{},P.zw(31n)}),WCon{True{},P.zw(31n)},and_one(31n,WCon{True{},xs})) :
        {U32.is_eq(U32{_},1) == True{} : Bool}
      {==}

def half(+n: Nat,w: Word(1n+n)) -> Nat:
  WCon{_,rest} = w
  Word.to_nat(n,rest)

def width_half(x: U32) -> Nat:
  U32{w} = x
  half(31n,w)

def even_word(+n: Nat,w: Word(1n+n),e: {low_word(n,w) == False{} : Bool}) -> {Word.to_nat(1n+n,w) == Nat.double(half(n,w)) : Nat}:
  match w:
    case WCon{False{},_}: {==}
    case WCon{True{},+z}: Empty.absurd({1n+Nat.double(Word.to_nat(n,z)) == Nat.double(Word.to_nat(n,z)) : Nat},P.ft(Equal.sym(Bool,True{},False{},e)))

def even(x: U32,e: {low(x) == False{} : Bool}) -> {U32.to_nat(x) == Nat.double(width_half(x)) : Nat}:
  match x:
    case U32{w}: even_word(31n,w,e)

def xor_same(a: Bool) -> {xor(a,a) == False{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}


def xor_one(a: Bool) -> {xor(a,True{}) == Bool.not(a) : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def not_not(a: Bool) -> {Bool.not(Bool.not(a)) == a : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}
