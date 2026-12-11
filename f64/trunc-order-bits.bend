import Base
import ../bits/field-proof.bend as W
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./trunc-proof.bend as T

def cmp_refl(n: Nat, w: Word(n)) -> {Word.cmp(n,w,w) == EQ{} : Cmp}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{False{},+t}:
      %Equal.sym(Cmp,Word.cmp(p,t,t),EQ{},cmp_refl(p,t)) : {Word.cmp.fin(False{},False{},_) == EQ{} : Cmp}
      {==}
    case 1n+ +p WCon{True{},+t}:
      %Equal.sym(Cmp,Word.cmp(p,t,t),EQ{},cmp_refl(p,t)) : {Word.cmp.fin(True{},True{},_) == EQ{} : Cmp}
      {==}

def not_gt(c: Cmp, b: Bool, q: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_le(Word.cmp.fin(False{},b,c)) == True{} : Bool}:
  match c b:
    case LT{} _:
      {==}
    case EQ{} False{}:
      {==}
    case EQ{} True{}:
      {==}
    case GT{} _:
      q

def clear_le(+n: Nat, +k: Nat, w: Word(n)) -> {Cmp.is_le(Word.cmp(n,W.clear_low(n,k,w),w)) == True{} : Bool}:
  match n k w:
    case 0n _ WNil{}:
      {==}
    case 1n+ +p 0n WCon{+b,+t}:
      %Equal.sym(Cmp,Word.cmp(1n+p,WCon{b,t},WCon{b,t}),EQ{},cmp_refl(1n+p,WCon{b,t})) : {Cmp.is_le(_) == True{} : Bool}
      {==}
    case 1n+ +p 1n+ +q WCon{b,+t}:
      not_gt(Word.cmp(p,W.clear_low(p,q,t),t),b,clear_le(p,q,t))

def trim_word(+k: Nat, w: U32) -> U32:
  U32{W.clear_low(32n,k,W.word(w))}

def trim_le(+k: Nat, w: U32) -> {U32.is_le(trim_word(k,w),w) == True{} : Bool}:
  match w:
    case U32{bits}:
      clear_le(32n,k,bits)

def top(n: Nat, w: Word(1n+n)) -> Bool:
  match n w:
    case 0n WCon{b,WNil{}}:
      b
    case 1n+p WCon{b,t}:
      top(p,t)

def sign_mask(n: Nat) -> Word(1n+n):
  match n:
    case 0n:
      WCon{True{},WNil{}}
    case 1n+p:
      WCon{False{},sign_mask(p)}

def ge_step(c: Cmp, b: Bool) -> {Cmp.is_le(Word.cmp.fin(False{},b,c)) == Cmp.is_le(c) : Bool}:
  match c b:
    case LT{} _:
      {==}
    case EQ{} False{}:
      {==}
    case EQ{} True{}:
      {==}
    case GT{} _:
      {==}

def sign_ge(n: Nat, w: Word(1n+n)) -> {Cmp.is_le(Word.cmp(1n+n,sign_mask(n),w)) == top(n,w) : Bool}:
  match n w:
    case 0n WCon{False{},WNil{}}:
      {==}
    case 0n WCon{True{},WNil{}}:
      {==}
    case 1n+ +p WCon{+b,+t}:
      Equal.trans(Bool,Cmp.is_le(Word.cmp.fin(False{},b,Word.cmp(1n+p,sign_mask(p),t))),Cmp.is_le(Word.cmp(1n+p,sign_mask(p),t)),top(p,t),
        ge_step(Word.cmp(1n+p,sign_mask(p),t),b),sign_ge(p,t))

def top_keep(+n: Nat, +k: Nat, w: Word(1n+n), h: N.le(k,n)) -> {top(n,W.clear_low(1n+n,k,w)) == top(n,w) : Bool}:
  match n k w:
    case 0n 0n WCon{b,WNil{}}:
      {==}
    case 0n 1n+ +q WCon{+b,WNil{}}:
      Empty.absurd({top(0n,W.clear_low(1n,1n+q,WCon{b,WNil{}})) == b : Bool},T.false_true(h))
    case 1n+p 0n WCon{b,t}:
      {==}
    case 1n+ +p 1n+ +q WCon{b,+t}:
      top_keep(p,q,t,h)

def ge_as_le(+a: U32, +b: U32) -> {U32.is_ge(a,b) == U32.is_le(b,a) : Bool}:
  Equal.trans(Bool,U32.is_ge(a,b),Nat.is_le(U32.to_nat(b),U32.to_nat(a)),U32.is_le(b,a),L.u32_ge_le(a,b),
    Equal.sym(Bool,U32.is_le(b,a),Nat.is_le(U32.to_nat(b),U32.to_nat(a)),L.u32_is_le_nat(b,a)))

def sign_keep(+k: Nat, w: U32, h: N.le(k,31n)) -> {U32.is_ge(trim_word(k,w),2147483648) == U32.is_ge(w,2147483648) : Bool}:
  match w:
    case U32{+bits}:
      +t = W.clear_low(32n,k,bits)
      %Equal.sym(Bool,U32.is_ge(U32{t},2147483648),U32.is_le(2147483648,U32{t}),ge_as_le(U32{t},2147483648)) : {_ == U32.is_ge(U32{bits},2147483648) : Bool}
      %Equal.sym(Bool,U32.is_ge(U32{bits},2147483648),U32.is_le(2147483648,U32{bits}),ge_as_le(U32{bits},2147483648)) : {U32.is_le(2147483648,U32{t}) == _ : Bool}
      %Equal.sym(Bool,U32.is_le(2147483648,U32{t}),top(31n,t),sign_ge(31n,t)) : {_ == U32.is_le(2147483648,U32{bits}) : Bool}
      %Equal.sym(Bool,U32.is_le(2147483648,U32{bits}),top(31n,bits),sign_ge(31n,bits)) : {top(31n,t) == _ : Bool}
      top_keep(31n,k,bits,h)