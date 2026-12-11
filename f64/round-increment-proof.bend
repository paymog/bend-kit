import Base
import ./f64.bend as F
import ./round-remainder-proof.bend as R
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def decode(base: Nat, w: F.W2) -> Nat:
  match w:
    case F.W2{hi,lo}:
      R.value(base,U32.to_nat(hi),U32.to_nat(lo))

def wide(w: F.W2) -> Nat:
  decode(L.pow2(32n),w)

def choose_inc(c: Bool, n: Nat, w: Word(n)) -> Word(n):
  match c:
    case False{}:
      w
    case True{}:
      Word.inc(n,w)

def adc_zero(+n: Nat, w: Word(n), c: Bool) ->
    {Word.adc(n,w,Word.zero(n),False{},c) == choose_inc(c,n,w) : Word(n)}:
  match n w c:
    case 0n WNil{} False{}:
      {==}
    case 0n WNil{} True{}:
      {==}
    case 1n+ +p WCon{False{},+t} False{}:
      Equal.cong(Word(p),Word(1n+p),u => WCon{False{},u},Word.adc(p,t,Word.zero(p),False{},False{}),t,adc_zero(p,t,False{}))
    case 1n+ +p WCon{True{},+t} False{}:
      Equal.cong(Word(p),Word(1n+p),u => WCon{True{},u},Word.adc(p,t,Word.zero(p),False{},False{}),t,adc_zero(p,t,False{}))
    case 1n+ +p WCon{False{},+t} True{}:
      Equal.cong(Word(p),Word(1n+p),u => WCon{True{},u},Word.adc(p,t,Word.zero(p),False{},False{}),t,adc_zero(p,t,False{}))
    case 1n+ +p WCon{True{},+t} True{}:
      Equal.cong(Word(p),Word(1n+p),u => WCon{False{},u},Word.adc(p,t,Word.zero(p),False{},True{}),Word.inc(p,t),adc_zero(p,t,True{}))

def word_add_one(+n: Nat, w: Word(1n+n)) ->
    {Word.add(1n+n,w,WCon{True{},Word.zero(n)}) == Word.inc(1n+n,w) : Word(1n+n)}:
  match w:
    case WCon{False{},+t}:
      Equal.cong(Word(n),Word(1n+n),u => WCon{True{},u},Word.adc(n,t,Word.zero(n),False{},False{}),t,adc_zero(n,t,False{}))
    case WCon{True{},+t}:
      Equal.cong(Word(n),Word(1n+n),u => WCon{False{},u},Word.adc(n,t,Word.zero(n),False{},True{}),Word.inc(n,t),adc_zero(n,t,True{}))

def add_one(w: U32) -> {U32.add(w,1) == U32.inc(w) : U32}:
  match w:
    case U32{+bits}:
      Equal.cong(Word(32n),U32,u => U32{u},Word.add(32n,bits,WCon{True{},Word.zero(31n)}),
        Word.inc(32n,bits),word_add_one(31n,bits))

def inc_known(+w: U32, h: N.lt(1n+U32.to_nat(w),L.pow2(32n))) -> {U32.to_nat(U32.add(w,1)) == 1n+U32.to_nat(w) : Nat}:
  %Equal.sym(U32,U32.add(w,1),U32.inc(w),add_one(w)) : {U32.to_nat(_) == 1n+U32.to_nat(w) : Nat}
  L.u32_inc_nat(w,h)

def word_wrap(+n: Nat, w: Word(n), h: {1n+Word.to_nat(n,w) == L.pow2(n) : Nat}) ->
    {Word.inc(n,w) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{False{},+t}:
      Empty.absurd({Word.inc(1n+p,WCon{False{},t}) == Word.zero(1n+p) : Word(1n+p)},
        L.double_ne_odd(L.pow2(p),Word.to_nat(p,t),Equal.sym(Nat,1n+Nat.double(Word.to_nat(p,t)),Nat.double(L.pow2(p)),h)))
    case 1n+ +p WCon{True{},+t}:
      Equal.cong(Word(p),Word(1n+p),u => WCon{False{},u},Word.inc(p,t),Word.zero(p),
        word_wrap(p,t,L.double_inj(1n+Word.to_nat(p,t),L.pow2(p),h)))

def nat_word_top(+w: Word(32n), +m: Nat, top: {1n+U32.to_nat(U32{w}) == m : Nat}) -> {1n+Word.to_nat(32n,w) == m : Nat}:
  %L.u32_to_nat_word(w) : {1n+_ == m : Nat}
  top

def inc_wrap_word(+w: Word(32n), top: {1n+Word.to_nat(32n,w) == L.pow2(32n) : Nat}) -> {U32.inc(U32{w}) == 0 : U32}:
  Equal.cong(Word(32n),U32,u => U32{u},Word.inc(32n,w),Word.zero(32n),word_wrap(32n,w,top))

def inc_wrap(+w: U32, top: {1n+U32.to_nat(w) == L.pow2(32n) : Nat}) -> {U32.add(w,1) == 0 : U32}:
  match w:
    case U32{+bits}:
      %Equal.sym(U32,U32.add(U32{bits},1),U32.inc(U32{bits}),add_one(U32{bits})) : {_ == 0 : U32}
      inc_wrap_word(bits,nat_word_top(bits,L.pow2(32n),top))

def add_right_succ(a: Nat, +b: Nat) -> {Nat.add(a,1n+b) == 1n+Nat.add(a,b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Nat,Nat,n => 1n+n,Nat.add(p,1n+b),1n+Nat.add(p,b),add_right_succ(p,b))

def wrapped(+m: Nat, +hi: U32, +lo: U32, hh: N.lt(1n+U32.to_nat(hi),L.pow2(32n)), top: {1n+U32.to_nat(lo) == m : Nat},
    lo_zero: {U32.add(lo,1) == 0 : U32}) -> {decode(m,F.W2.inc(F.W2{hi,lo})) == 1n+decode(m,F.W2{hi,lo}) : Nat}:
  +a = U32.to_nat(hi)
  +b = U32.to_nat(lo)
  %Equal.sym(U32,U32.add(lo,1),0,lo_zero) : {decode(m,F.W2.inc.of(hi,_)) == 1n+decode(m,F.W2{hi,lo}) : Nat}
  %Equal.sym(Nat,U32.to_nat(U32.add(hi,1)),1n+a,inc_known(hi,hh)) :
    {Nat.add(Nat.mul(_,m),0n) == 1n+Nat.add(Nat.mul(a,m),b) : Nat}
  %Equal.sym(Nat,Nat.mul(1n+a,m),Nat.add(Nat.mul(a,m),m),N.succ_mul(a,m)) :
    {Nat.add(_,0n) == 1n+Nat.add(Nat.mul(a,m),b) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(Nat.mul(a,m),m),0n),Nat.add(Nat.mul(a,m),m),N.add_zero(Nat.add(Nat.mul(a,m),m))) :
    {_ == 1n+Nat.add(Nat.mul(a,m),b) : Nat}
  %top : {Nat.add(Nat.mul(a,m),_) == 1n+Nat.add(Nat.mul(a,m),b) : Nat}
  add_right_succ(Nat.mul(a,m),b)

def not_wrapped(+m: Nat, +hi: U32, +lo: U32, +h: N.lt(1n+U32.to_nat(lo),L.pow2(32n))) ->
    {decode(m,F.W2.inc(F.W2{hi,lo})) == 1n+decode(m,F.W2{hi,lo}) : Nat}:
  +inc = U32.add(lo,1)
  +a = U32.to_nat(hi)
  +b = U32.to_nat(lo)
  +v = inc_known(lo,h)
  +nz : {U32.is_zero(inc) == False{} : Bool} =
    (%Equal.sym(Bool,U32.is_zero(inc),Nat.is_eq(U32.to_nat(inc),0n),L.u32_is_eq_nat(inc,0)) : {_ == False{} : Bool};
      %Equal.sym(Nat,U32.to_nat(inc),1n+b,v) : {Nat.is_eq(_,0n) == False{} : Bool}; {==})
  %Equal.sym(Bool,U32.is_zero(inc),False{},nz) : {decode(m,F.W2.inc.carry(_,hi,inc)) == 1n+decode(m,F.W2{hi,lo}) : Nat}
  %Equal.sym(Nat,U32.to_nat(inc),1n+b,v) : {Nat.add(Nat.mul(a,m),_) == 1n+Nat.add(Nat.mul(a,m),b) : Nat}
  add_right_succ(Nat.mul(a,m),b)

def wrapped_case(+hi: U32, +lo: U32, hh: N.lt(1n+U32.to_nat(hi),L.pow2(32n)), +top: {1n+U32.to_nat(lo) == L.pow2(32n) : Nat}) ->
    {decode(L.pow2(32n),F.W2.inc(F.W2{hi,lo})) == 1n+decode(L.pow2(32n),F.W2{hi,lo}) : Nat}:
  wrapped(L.pow2(32n),hi,lo,hh,top,inc_wrap(lo,top))

def successor_at_limit(+n: Nat, +m: Nat, below: N.lt(n,m), reaches: {Nat.is_lt(1n+n,m) == False{} : Bool}) -> {1n+n == m : Nat}:
  N.le_antisymm(1n+n,m,N.succ_le_of_lt(n,m,below),N.le_of_not_lt(1n+n,m,reaches))

def branch_lt(+lo: Nat, +radix: Nat, +n: Nat, +base: Nat, en: {lo == n : Nat}, eb: {radix == base : Nat},
    h: N.lt(1n+n,base)) -> N.lt(1n+lo,radix):
  %Equal.sym(Nat,radix,base,eb) : N.lt(1n+lo,_)
  %Equal.sym(Nat,lo,n,en) : N.lt(1n+_,base)
  h

def branch_eq(+lo: Nat, +radix: Nat, +n: Nat, +base: Nat, en: {lo == n : Nat}, eb: {radix == base : Nat},
    h: {1n+n == base : Nat}) -> {1n+lo == radix : Nat}:
  %Equal.sym(Nat,radix,base,eb) : {1n+lo == _ : Nat}
  %Equal.sym(Nat,lo,n,en) : {1n+_ == base : Nat}
  h

def inc_case(ok: Bool, +n: Nat, +base: Nat, +hi: U32, +lo: U32, hh: N.lt(1n+U32.to_nat(hi),L.pow2(32n)),
    en: {U32.to_nat(lo) == n : Nat}, eb: {L.pow2(32n) == base : Nat},
    below: N.lt(n,base), h: {Nat.is_lt(1n+n,base) == ok : Bool}) ->
    {decode(L.pow2(32n),F.W2.inc(F.W2{hi,lo})) == 1n+decode(L.pow2(32n),F.W2{hi,lo}) : Nat}:
  match ok:
    case True{}:
      not_wrapped(L.pow2(32n),hi,lo,branch_lt(U32.to_nat(lo),L.pow2(32n),n,base,en,eb,h))
    case False{}:
      wrapped_case(hi,lo,hh,branch_eq(U32.to_nat(lo),L.pow2(32n),n,base,en,eb,successor_at_limit(n,base,below,h)))

def exact(+hi: U32, +lo: U32, hh: N.lt(1n+U32.to_nat(hi),L.pow2(32n))) ->
    {decode(L.pow2(32n),F.W2.inc(F.W2{hi,lo})) == 1n+decode(L.pow2(32n),F.W2{hi,lo}) : Nat}:
  inc_case(Nat.is_lt(1n+U32.to_nat(lo),L.pow2(32n)),U32.to_nat(lo),L.pow2(32n),hi,lo,hh,{==},{==},L.u32_to_nat_lt(lo),{==})
