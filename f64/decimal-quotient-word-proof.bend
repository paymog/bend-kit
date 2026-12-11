import Base
import ./f64.bend as F
import ./trunc-order-bits.bend as Order
import ./round-clz-proof.bend as Shift
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def high_top(n: Nat,w: Word(1n+n)) -> {Field.high(1n+n,n,w) == L.scale(Order.top(n,w),1n) : Nat}:
  match n w:
    case 0n WCon{False{},WNil{}}: {==}
    case 0n WCon{True{},WNil{}}: {==}
    case 1n+p WCon{b,t}: high_top(p,t)

def top_u32(+v: U32) -> Bool:
  match v:
    case U32{w}: Order.top(31n,w)

def one_value(b: Bool) -> {U32.to_nat(F.u01(b)) == L.scale(b,1n) : Nat}:
  match b:
    case False{}: {==}
    case True{}: {==}

def top_word(+v: U32) -> {U32.shrn(v,31n) == F.u01(top_u32(v)) : U32}:
  match v:
    case U32{+w}:
      +x = U32.shrn(U32{w},31n)
      +b = Order.top(31n,w)
      L.u32_to_nat_inj(x,F.u01(b),Equal.trans(Nat,U32.to_nat(x),Field.high(32n,31n,w),U32.to_nat(F.u01(b)),
        Field.shrn_high(31n,U32{w}),Equal.trans(Nat,Field.high(32n,31n,w),L.scale(b,1n),U32.to_nat(F.u01(b)),
          high_top(31n,w),Equal.sym(Nat,U32.to_nat(F.u01(b)),L.scale(b,1n),one_value(b)))))

def or_bit(b: Bool,+n: Nat,+t: Word(n)) ->
    {Word.or(1n+n,WCon{False{},t},WCon{b,Word.zero(n)}) == WCon{b,t} : Word(1n+n)}:
  match b:
    case False{}: Equal.cong(Word(n),Word(1n+n),x => WCon{False{},x},Word.or(n,t,Word.zero(n)),t,Field.word_or_zero(n,t))
    case True{}: Equal.cong(Word(n),Word(1n+n),x => WCon{True{},x},Word.or(n,t,Word.zero(n)),t,Field.word_or_zero(n,t))

def put_or(b: Bool,+n: Nat,w: Word(1n+n)) ->
    {Word.or(1n+n,Word.shl(1n+n,w),WCon{b,Word.zero(n)}) == Word.shl.put(1n+n,b,w) : Word(1n+n)}:
  match w:
    case WCon{c,t}: or_bit(b,n,Word.shl.put(n,c,t))

def inserted(b: Bool,+w: Word(32n)) -> {U32.or(U32.shln(U32{w},1n),F.u01(b)) == U32{Word.shl.put(32n,b,w)} : U32}:
  match b:
    case False{}: Equal.cong(Word(32n),U32,x => U32{x},Word.or(32n,Word.shl(32n,w),WCon{False{},Word.zero(31n)}),Word.shl.put(32n,False{},w),put_or(False{},31n,w))
    case True{}: Equal.cong(Word(32n),U32,x => U32{x},Word.or(32n,Word.shl(32n,w),WCon{True{},Word.zero(31n)}),Word.shl.put(32n,True{},w),put_or(True{},31n,w))

def one_shift(+v: U32,+b: Bool,+base: Nat,e: {L.pow2(32n) == base : Nat}) ->
    {Nat.add(U32.to_nat(U32.or(U32.shln(v,1n),F.u01(b))),L.scale(top_u32(v),base)) == L.bit(b,U32.to_nat(v)) : Nat}:
  match v:
    case U32{+w}:
      +out = U32.or(U32.shln(U32{w},1n),F.u01(b))
      +put = Word.shl.put(32n,b,w)
      +c = L.shl_carry(32n,b,w)
      +top = Order.top(31n,w)
      +target = L.bit(b,U32.to_nat(U32{w}))
      %e : {Nat.add(U32.to_nat(out),L.scale(top,_)) == target : Nat}
      %Shift.carry_top(31n,b,w) : {Nat.add(U32.to_nat(out),L.scale(_,L.pow2(32n))) == target : Nat}
      %L.u32_to_nat_word(w) : {Nat.add(U32.to_nat(out),L.scale(c,L.pow2(32n))) == L.bit(b,_) : Nat}
      %Equal.sym(U32,out,U32{put},inserted(b,w)) : {Nat.add(U32.to_nat(_),L.scale(c,L.pow2(32n))) == L.bit(b,Word.to_nat(32n,w)) : Nat}
      %L.u32_to_nat_word(put) : {Nat.add(_,L.scale(c,L.pow2(32n))) == L.bit(b,Word.to_nat(32n,w)) : Nat}
      L.word_shl_put_nat(32n,b,w)

def push(+base: Nat,+hi: Nat,+lo: Nat) -> Nat:
  Nat.add(Nat.mul(hi,base),lo)

def rank(w: F.W4,+base: Nat) -> Nat:
  match w:
    case F.W4{a,b,c,d}: push(base,push(base,push(base,U32.to_nat(a),U32.to_nat(b)),U32.to_nat(c)),U32.to_nat(d))

def double_mul(+x: Nat,+base: Nat) -> {Nat.mul(Nat.double(x),base) == Nat.double(Nat.mul(x,base)) : Nat}:
  %Equal.sym(Nat,Nat.double(x),Nat.add(x,x),N.double_eq_add(x)) :
    {Nat.mul(_,base) == Nat.double(Nat.mul(x,base)) : Nat}
  %Equal.sym(Nat,Nat.double(Nat.mul(x,base)),Nat.add(Nat.mul(x,base),Nat.mul(x,base)),N.double_eq_add(Nat.mul(x,base))) :
    {Nat.mul(Nat.add(x,x),base) == _ : Nat}
  N.add_mul(x,x,base)

def bit_product(b: Bool,+x: Nat,+base: Nat) ->
    {Nat.mul(L.bit(b,x),base) == Nat.add(Nat.double(Nat.mul(x,base)),L.scale(b,base)) : Nat}:
  match b:
    case False{}:
      %N.add_zero_sym(Nat.double(Nat.mul(x,base))) : {Nat.mul(Nat.double(x),base) == _ : Nat}
      double_mul(x,base)
    case True{}:
      +p = Nat.mul(Nat.double(x),base)
      +q = Nat.double(Nat.mul(x,base))
      Equal.trans(Nat,Nat.mul(1n+Nat.double(x),base),Nat.add(p,base),Nat.add(q,base),N.succ_mul(Nat.double(x),base),
        Equal.cong(Nat,Nat,y => Nat.add(y,base),p,q,double_mul(x,base)))

def push_step(+base: Nat,+hi: Nat,+lo: Nat,+new_hi: Nat,+new_lo: Nat,+incoming: Bool,+carry: Bool,
    high_eq: {new_hi == L.bit(carry,hi) : Nat},low_eq: {Nat.add(new_lo,L.scale(carry,base)) == L.bit(incoming,lo) : Nat}) ->
    {push(base,new_hi,new_lo) == L.bit(incoming,push(base,hi,lo)) : Nat}:
  +v = Nat.mul(hi,base)
  +s = L.scale(carry,base)
  +d = Nat.double(v)
  +target = L.bit(incoming,Nat.add(v,lo))
  %Equal.sym(Nat,new_hi,L.bit(carry,hi),high_eq) : {push(base,_,new_lo) == target : Nat}
  %Equal.sym(Nat,Nat.mul(L.bit(carry,hi),base),Nat.add(d,s),bit_product(carry,hi,base)) : {Nat.add(_,new_lo) == target : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(d,s),new_lo),Nat.add(d,Nat.add(s,new_lo)),N.add_assoc(d,s,new_lo)) : {_ == target : Nat}
  %Equal.sym(Nat,Nat.add(s,new_lo),Nat.add(new_lo,s),N.add_comm(s,new_lo)) : {Nat.add(d,_) == target : Nat}
  %Equal.sym(Nat,Nat.add(new_lo,s),L.bit(incoming,lo),low_eq) : {Nat.add(d,_) == target : Nat}
  L.double_add_bit(incoming,v,lo)

def stack_limb(+hi: Nat,+lo: U32,+hi2: Nat,+carry: Bool,+incoming: U32,+base: Nat,+width: {L.pow2(32n) == base : Nat},
    high_eq: {hi2 == L.bit(top_u32(lo),hi) : Nat},incoming_word: {incoming == F.u01(carry) : U32}) ->
    {push(base,hi2,U32.to_nat(U32.or(U32.shln(lo,1n),incoming))) == L.bit(carry,push(base,hi,U32.to_nat(lo))) : Nat}:
  %Equal.sym(U32,incoming,F.u01(carry),incoming_word) : {push(base,hi2,U32.to_nat(U32.or(U32.shln(lo,1n),_))) == L.bit(carry,push(base,hi,U32.to_nat(lo))) : Nat}
  push_step(base,hi,U32.to_nat(lo),hi2,U32.to_nat(U32.or(U32.shln(lo,1n),F.u01(carry))),carry,top_u32(lo),high_eq,one_shift(lo,carry,base,width))

def high_limb(+hi: U32,+lo: U32,+base: Nat,width: {L.pow2(32n) == base : Nat},clear: {top_u32(hi) == False{} : Bool}) ->
    {U32.to_nat(U32.or(U32.shln(hi,1n),U32.shrn(lo,31n))) == L.bit(top_u32(lo),U32.to_nat(hi)) : Nat}:
  +c = top_u32(lo)
  +out = U32.or(U32.shln(hi,1n),F.u01(c))
  %Equal.sym(U32,U32.shrn(lo,31n),F.u01(c),top_word(lo)) :
    {U32.to_nat(U32.or(U32.shln(hi,1n),_)) == L.bit(c,U32.to_nat(hi)) : Nat}
  %N.add_zero(U32.to_nat(out)) : {_ == L.bit(c,U32.to_nat(hi)) : Nat}
  %clear : {Nat.add(U32.to_nat(out),L.scale(_,base)) == L.bit(c,U32.to_nat(hi)) : Nat}
  one_shift(hi,c,base,width)

def append_bit(b: Bool,w: F.W4) -> F.W4:
  match b:
    case False{}: F.W4.shl1(w)
    case True{}: F.W4.set0(F.W4.shl1(w))

def shifted_bit(b: Bool,+d: U32) -> U32:
  match b:
    case False{}: U32.shln(d,1n)
    case True{}: U32.or(U32.shln(d,1n),1)

def shifted_word(b: Bool,+d: U32) -> {shifted_bit(b,d) == U32.or(U32.shln(d,1n),F.u01(b)) : U32}:
  match b:
    case True{}: {==}
    case False{}:
      +x = U32.shln(d,1n)
      Equal.sym(U32,U32.or(x,0),x,Equal.trans(U32,U32.or(x,0),U32.or(0,x),x,Field.u32_or_comm(x,0),Field.u32_zero_or(x)))

def forget_shape(b: Bool,+a: U32,+x: U32,+c: U32,+d: U32,+base: Nat) ->
    {rank(append_bit(b,F.W4{a,x,c,d}),base) ==
      rank(F.W4{U32.or(U32.shln(a,1n),U32.shrn(x,31n)),U32.or(U32.shln(x,1n),U32.shrn(c,31n)),
        U32.or(U32.shln(c,1n),U32.shrn(d,31n)),shifted_bit(b,d)},base) : Nat}:
  match b:
    case False{}: {==}
    case True{}: {==}

def high_word(w: F.W4) -> U32:
  match w:
    case F.W4{a,b,c,d}: a

def append_exact(w: F.W4,+inbit: Bool,+base: Nat,+width: {L.pow2(32n) == base : Nat},
    clear: {top_u32(high_word(w)) == False{} : Bool}) ->
    {rank(append_bit(inbit,w),base) == L.bit(inbit,rank(w,base)) : Nat}:
  match w:
    case F.W4{+a,+b,+c,+d}:
      +a1 = U32.to_nat(U32.or(U32.shln(a,1n),U32.shrn(b,31n)))
      +b1 = U32.to_nat(U32.or(U32.shln(b,1n),U32.shrn(c,31n)))
      +c1 = U32.to_nat(U32.or(U32.shln(c,1n),U32.shrn(d,31n)))
      +ab = push(base,U32.to_nat(a),U32.to_nat(b))
      +abc = push(base,ab,U32.to_nat(c))
      +ab1 = push(base,a1,b1)
      +abc1 = push(base,ab1,c1)
      +ab_eq = stack_limb(U32.to_nat(a),b,a1,top_u32(c),U32.shrn(c,31n),base,width,high_limb(a,b,base,width,clear),top_word(c))
      +abc_eq = stack_limb(ab,c,ab1,top_u32(d),U32.shrn(d,31n),base,width,ab_eq,top_word(d))
      +goal = L.bit(inbit,push(base,abc,U32.to_nat(d)))
      %Equal.sym(Nat,rank(append_bit(inbit,F.W4{a,b,c,d}),base),push(base,abc1,U32.to_nat(shifted_bit(inbit,d))),
        forget_shape(inbit,a,b,c,d,base)) : {_ == goal : Nat}
      %Equal.sym(U32,shifted_bit(inbit,d),U32.or(U32.shln(d,1n),F.u01(inbit)),shifted_word(inbit,d)) :
        {push(base,abc1,U32.to_nat(_)) == goal : Nat}
      stack_limb(abc,d,abc1,inbit,F.u01(inbit),base,width,abc_eq,{==})

def room(+half: Nat,+base: Nat) -> Nat:
  Nat.mul(Nat.mul(Nat.mul(half,base),base),base)

def push_lower(+low: Nat,+hi: Nat,+digit: Nat,+base: Nat,h: N.le(low,hi)) ->
    N.le(Nat.mul(low,base),push(base,hi,digit)):
  +a = Nat.mul(low,base)
  +b = Nat.mul(hi,base)
  N.le_trans(a,b,Nat.add(b,digit),N.mul_le_mul_right(low,hi,base,h),N.le_add_right(b,digit))

def top_at(+v: U32,+half: Nat,eq: {L.pow2(31n) == half : Nat},set: {top_u32(v) == True{} : Bool}) ->
    N.le(half,U32.to_nat(v)):
  match v:
    case U32{+w}:
      +high = Field.high(32n,31n,w)
      +low = Word.to_nat(32n,Field.low(32n,31n,w))
      +p = Nat.mul(high,L.pow2(31n))
      +one : {high == 1n : Nat} = Equal.trans(Nat,high,L.scale(Order.top(31n,w),1n),1n,high_top(31n,w),
        (%Equal.sym(Bool,Order.top(31n,w),True{},set) : {L.scale(_,1n) == 1n : Nat}; {==}))
      +same : {Nat.mul(high,L.pow2(31n)) == half : Nat} =
        (%Equal.sym(Nat,high,1n,one) : {Nat.mul(_,L.pow2(31n)) == half : Nat}
         Equal.trans(Nat,Nat.mul(1n,L.pow2(31n)),L.pow2(31n),half,N.one_mul(L.pow2(31n)),eq))
      %L.u32_to_nat_word(w) : N.le(half,_)
      %Field.low_high(32n,31n,w) : N.le(half,_)
      %same : N.le(_,Nat.add(p,low))
      N.le_add_right(p,low)

def clear_at(top: Bool,+a: U32,+b: U32,+c: U32,+d: U32,+base: Nat,+half: Nat,
    +width: {L.pow2(31n) == half : Nat},test: {top_u32(a) == top : Bool},
    fit: N.lt(rank(F.W4{a,b,c,d},base),room(half,base))) -> {top_u32(a) == False{} : Bool}:
  match top:
    case False{}: test
    case True{}:
      +ab = push(base,U32.to_nat(a),U32.to_nat(b))
      +abc = push(base,ab,U32.to_nat(c))
      +m = Nat.mul(half,base)
      +n = Nat.mul(m,base)
      +first = push_lower(half,U32.to_nat(a),U32.to_nat(b),base,top_at(a,half,width,test))
      +second = push_lower(m,ab,U32.to_nat(c),base,first)
      +last = push_lower(n,abc,U32.to_nat(d),base,second)
      +q = rank(F.W4{a,b,c,d},base)
      +limit = room(half,base)
      Empty.absurd({top_u32(a) == False{} : Bool},N.lt_irrefl(q)(N.lt_of_lt_of_le(q,limit,q,fit,last)))

def clear(w: F.W4,+base: Nat,+half: Nat,width: {L.pow2(31n) == half : Nat},
    fit: N.lt(rank(w,base),room(half,base))) -> {top_u32(high_word(w)) == False{} : Bool}:
  match w:
    case F.W4{+a,b,c,d}: clear_at(top_u32(a),a,b,c,d,base,half,width,{==},fit)
