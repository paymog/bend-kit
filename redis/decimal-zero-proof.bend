import Base
import ../bits/field-proof.bend as F
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def low(+n: Nat,w: Word(1n+n)) -> Bool:
  WCon{b,t} = w
  b

def tail(+n: Nat,w: Word(1n+n)) -> Word(n):
  WCon{b,t} = w
  t

def flags(a: Bool,b: Bool,eq: {Bool.or(a,b) == False{} : Bool}) -> {a == False{} : Bool} & {b == False{} : Bool}:
  match a b:
    case False{} False{}: ({==},{==})
    case False{} True{}: Empty.absurd({False{} == False{} : Bool} & {True{} == False{} : Bool},B.false_ne_true()(Equal.sym(Bool,True{},False{},eq)))
    case True{} _: Empty.absurd({True{} == False{} : Bool} & {b == False{} : Bool},B.false_ne_true()(Equal.sym(Bool,True{},False{},eq)))

def word_pair(+n: Nat,+a: Word(n),+b: Word(n)) -> Type:
  {a == Word.zero(n) : Word(n)} & {b == Word.zero(n) : Word(n)}

def cons_zero(+n: Nat,+a: Bool,+b: Bool,+x: Word(n),+y: Word(n),
    low_bits: {a == False{} : Bool} & {b == False{} : Bool},rest: word_pair(n,x,y)) -> word_pair(1n+n,WCon{a,x},WCon{b,y}):
  (ha,hb) = low_bits
  (hx,hy) = rest
  ((%Equal.sym(Bool,a,False{},ha) : {WCon{_,x} == Word.zero(1n+n) : Word(1n+n)};
      %Equal.sym(Word(n),x,Word.zero(n),hx) : {WCon{False{},_} == Word.zero(1n+n) : Word(1n+n)}; {==}),
    (%Equal.sym(Bool,b,False{},hb) : {WCon{_,y} == Word.zero(1n+n) : Word(1n+n)};
      %Equal.sym(Word(n),y,Word.zero(n),hy) : {WCon{False{},_} == Word.zero(1n+n) : Word(1n+n)}; {==}))

def word_or_zero(n: Nat,+a: Word(n),+b: Word(n),+eq: {Word.or(n,a,b) == Word.zero(n) : Word(n)}) -> word_pair(n,a,b):
  match n a b:
    case 0n WNil{} WNil{}: ({==},{==})
    case 1n+ +p WCon{+x,+u} WCon{+y,+v}:
      +z = Word.or(1n+p,WCon{x,u},WCon{y,v})
      cons_zero(p,x,y,u,v,flags(x,y,Equal.cong(Word(1n+p),Bool,low(p),z,Word.zero(1n+p),eq)),
        word_or_zero(p,u,v,Equal.cong(Word(1n+p),Word(p),tail(p),z,Word.zero(1n+p),eq)))

def words_of_zero(+a: U32,+b: U32,eq: {U32.or(a,b) == 0 : U32}) -> word_pair(32n,F.word(a),F.word(b)):
  +w = Word.or(32n,F.word(a),F.word(b))
  +u = F.word(U32.or(a,b))
  word_or_zero(32n,F.word(a),F.word(b),Equal.trans(Word(32n),w,u,Word.zero(32n),
    Equal.sym(Word(32n),u,w,F.word_or(a,b)),Equal.cong(U32,Word(32n),F.word,U32.or(a,b),0,eq)))

def word_zero(+w: U32,e: {F.word(w) == Word.zero(32n) : Word(32n)}) -> {w == 0 : U32}:
  match w:
    case U32{+x}: Equal.cong(Word(32n),U32,z => U32{z},x,Word.zero(32n),e)

def native_words(+a: U32,+b: U32,p: word_pair(32n,F.word(a),F.word(b))) -> {a == 0 : U32} & {b == 0 : U32}:
  (ha,hb) = p
  (word_zero(a,ha),word_zero(b,hb))

def native(+a: U32,+b: U32,h: {U32.is_eq(U32.or(a,b),0) == True{} : Bool}) -> {a == 0 : U32} & {b == 0 : U32}:
  +w = U32.or(a,b)
  +p = U32.to_nat(w)
  yes : {Nat.is_eq(p,0n) == True{} : Bool} = (%L.u32_is_eq_nat(w,0) : {_ == True{} : Bool}; h)
  native_words(a,b,words_of_zero(a,b,L.u32_to_nat_inj(w,0,N.eq_of_is_eq(p,0n,yes))))

