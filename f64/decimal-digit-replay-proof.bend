import Base
import ./f64.bend as F
import ./decimal-reader-align-proof.bend as Shift
import ./decimal-read-proof.bend as Read
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def digits(ds: List<&2,U32>) -> Type:
  match ds:
    case Nil{}: Unit
    case Con{x,tail}: N.lt(U32.to_nat(x),10n) & digits(tail)

type Letter<-c: U32,-d: U32> is Data:
  Letter{digit: {F.Rd.is_digit(c) == True{} : Bool},decoded: {U32.sub(c,48) == d : U32}}

def translate(+c: U32,+d: U32,+rank: {U32.to_nat(c) == Nat.add(48n,U32.to_nat(d)) : Nat},fit: N.lt(U32.to_nat(d),10n)) -> Letter<c,d>:
  +x = U32.to_nat(d)
  +p = Nat.add(48n,x)
  +n = U32.to_nat(c)
  +within : N.lt(p,58n) = N.add_lt_add_left(x,10n,48n,fit)
  +lo : N.le(48n,n) = (%Equal.sym(Nat,n,p,rank) : N.le(48n,_); N.le_add_right(48n,x))
  +hi : N.le(n,57n) = (%Equal.sym(Nat,n,p,rank) : N.le(_,57n); N.le_of_lt_succ(p,57n,within))
  +a : {U32.is_ge(c,48) == True{} : Bool} = (%Equal.sym(Bool,U32.is_ge(c,48),Nat.is_le(48n,n),L.u32_ge_le(c,48)) : {_ == True{} : Bool}; lo)
  +b : {U32.is_le(c,57) == True{} : Bool} = (%Equal.sym(Bool,U32.is_le(c,57),Nat.is_le(n,57n),L.u32_is_le_nat(c,57)) : {_ == True{} : Bool}; hi)
  +decoded : {U32.to_nat(U32.sub(c,48)) == x : Nat} =
    Equal.trans(Nat,U32.to_nat(U32.sub(c,48)),Nat.sub(n,48n),x,L.u32_sub_nat(c,48,lo),
      (%Equal.sym(Nat,n,p,rank) : {Nat.sub(_,48n) == x : Nat}
       %Equal.sym(Nat,p,Nat.add(x,48n),N.add_comm(48n,x)) : {Nat.sub(_,48n) == x : Nat}
       N.add_sub_cancel(x,48n)))
  Letter{(%Equal.sym(Bool,U32.is_ge(c,48),True{},a) : {Bool.and(_,U32.is_le(c,57)) == True{} : Bool}; b),
    L.u32_to_nat_inj(U32.sub(c,48),d,decoded)}

def encode(+d: U32,+cap: Nat,word: {L.pow2(32n) == cap : Nat},room: N.lt(58n,cap),+fit: N.lt(U32.to_nat(d),10n)) -> Letter<U32.add(48,d),d>:
  +p = Nat.add(48n,U32.to_nat(d))
  +bound = N.lt_trans(p,58n,cap,N.add_lt_add_left(U32.to_nat(d),10n,48n,fit),room)
  translate(U32.add(48,d),d,Shift.add_width(48,d,48n,U32.to_nat(d),cap,word,{==},{==},bound),fit)

def push_all(ds: List<&2,U32>,+frac: Bool,+acc: F.Dec) -> F.Dec:
  match ds:
    case Nil{}: acc
    case Con{d,tail}: push_all(tail,frac,F.Dec.push(frac,d,acc))

def replay_one(+d: U32,+ds: List<&2,U32>,+tail: String,+frac: Bool,+acc: F.Dec,letter: Letter<U32.add(48,d),d>,
    next: {F.Rd.digits(F.Sh.chars(ds) ++ tail,frac,F.Dec.push(frac,d,acc)) == (tail,push_all(ds,frac,F.Dec.push(frac,d,acc))) : String & F.Dec}) ->
    {F.Rd.digits(F.Sh.chars(Con{d,ds}) ++ tail,frac,acc) == (tail,push_all(Con{d,ds},frac,acc)) : String & F.Dec}:
  Letter{digit,decoded} = letter
  +c = U32.add(48,d)
  +s = F.Sh.chars(ds) ++ tail
  -after : String & F.Dec = (tail,push_all(ds,frac,F.Dec.push(frac,d,acc)))
  %Equal.sym(String & F.Dec,F.Rd.digits(SCon{Chr{c},s},frac,acc),F.Rd.digits(s,frac,F.Dec.push(frac,U32.sub(c,48),acc)),Read.step(c,s,frac,acc,digit)) :
    {_ == after : String & F.Dec}
  %Equal.sym(U32,U32.sub(c,48),d,decoded) : {F.Rd.digits(s,frac,F.Dec.push(frac,_,acc)) == after : String & F.Dec}
  next

def replay(ds: List<&2,U32>,+tail: String,+frac: Bool,+acc: F.Dec,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),
    valid: digits(ds),end: Read.fence(tail)) ->
    {F.Rd.digits(F.Sh.chars(ds) ++ tail,frac,acc) == (tail,push_all(ds,frac,acc)) : String & F.Dec}:
  match ds:
    case Nil{}: Read.stop(tail,frac,acc,end)
    case Con{+d,+rest}:
      (h,t) = valid
      replay_one(d,rest,tail,frac,acc,encode(d,cap,word,room,h),replay(rest,tail,frac,F.Dec.push(frac,d,acc),cap,word,room,t,end))

def fraction(+sign: U32,+whole: List<&2,U32>,+frac: List<&2,U32>,+tail: String,+acc: F.Dec,+cap: Nat,
    +word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),whole_ok: digits(whole),frac_ok: digits(frac),end: Read.fence(tail)) ->
    {F.Rd.dot(sign,F.Rd.digits(F.Sh.chars(whole) ++ SCon{'.',F.Sh.chars(frac) ++ tail},False{},acc)) ==
      F.Rd.exp(sign,tail,push_all(frac,True{},push_all(whole,False{},acc))) : Maybe<&2,F.F64>}:
  +a = push_all(whole,False{},acc)
  +b = push_all(frac,True{},a)
  +t : String = SCon{'.',F.Sh.chars(frac) ++ tail}
  -fst = F.Rd.digits(F.Sh.chars(whole) ++ t,False{},acc)
  -snd = F.Rd.digits(F.Sh.chars(frac) ++ tail,True{},a)
  %Equal.sym(String & F.Dec,fst,(t,a),replay(whole,t,False{},acc,cap,word,room,whole_ok,{==})) :
    {F.Rd.dot(sign,_) == F.Rd.exp(sign,tail,b) : Maybe<&2,F.F64>}
  %Equal.sym(String & F.Dec,snd,(tail,b),replay(frac,tail,True{},a,cap,word,room,frac_ok,end)) :
    {F.Rd.frac(sign,_) == F.Rd.exp(sign,tail,b) : Maybe<&2,F.F64>}
  {==}

def no_dot(s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{c},tail}: {U32.is_eq(c,46) == False{} : Bool}

def exponent_only(tail: String,+sign: U32,+acc: F.Dec,test: no_dot(tail)) ->
    {F.Rd.dot(sign,(tail,acc)) == F.Rd.exp(sign,tail,acc) : Maybe<&2,F.F64>}:
  match tail:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      %Equal.sym(Bool,U32.is_eq(c,46),False{},test) :
        {F.Txt.if(Maybe<&2,F.F64>,_,u => F.Rd.frac(sign,F.Rd.digits(t,True{},acc)),u => F.Rd.exp(sign,SCon{Chr{c},t},acc)) ==
          F.Rd.exp(sign,SCon{Chr{c},t},acc) : Maybe<&2,F.F64>}
      {==}

def integer(+sign: U32,+whole: List<&2,U32>,+tail: String,+acc: F.Dec,+cap: Nat,
    word: {L.pow2(32n) == cap : Nat},room: N.lt(58n,cap),valid: digits(whole),end: Read.fence(tail),sep: no_dot(tail)) ->
    {F.Rd.dot(sign,F.Rd.digits(F.Sh.chars(whole) ++ tail,False{},acc)) == F.Rd.exp(sign,tail,push_all(whole,False{},acc)) : Maybe<&2,F.F64>}:
  +a = push_all(whole,False{},acc)
  -p = F.Rd.digits(F.Sh.chars(whole) ++ tail,False{},acc)
  %Equal.sym(String & F.Dec,p,(tail,a),replay(whole,tail,False{},acc,cap,word,room,valid,end)) :
    {F.Rd.dot(sign,_) == F.Rd.exp(sign,tail,a) : Maybe<&2,F.F64>}
  exponent_only(tail,sign,a,sep)

def exp_push(+n: U32,+d: U32) -> U32:
  U32.min(U32.sub(U32.add(U32.mul(n,10),U32.add(48,d)),48),999999)

def exp_fold(ds: List<&2,U32>,n: U32,any: Bool) -> F.Ex:
  match ds:
    case Nil{}: F.Ex{SNil{},n,any}
    case Con{d,rest}: exp_fold(rest,exp_push(n,d),True{})

def exp_step(+d: U32,+ds: List<&2,U32>,+n: U32,+any: Bool,letter: Letter<U32.add(48,d),d>,
    next: {F.Rd.expo(F.Sh.chars(ds),exp_push(n,d),True{}) == exp_fold(ds,exp_push(n,d),True{}) : F.Ex}) ->
    {F.Rd.expo(F.Sh.chars(Con{d,ds}),n,any) == exp_fold(Con{d,ds},n,any) : F.Ex}:
  Letter{digit,decoded} = letter
  +c = U32.add(48,d)
  +tail = F.Sh.chars(ds)
  %Equal.sym(Bool,F.Rd.is_digit(c),True{},digit) :
    {F.Txt.if(F.Ex,_,u => F.Rd.expo(tail,exp_push(n,d),True{}),u => F.Ex{SCon{Chr{c},tail},n,any}) ==
      exp_fold(Con{d,ds},n,any) : F.Ex}
  next

def exponent(ds: List<&2,U32>,+n: U32,any: Bool,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),valid: digits(ds)) ->
    {F.Rd.expo(F.Sh.chars(ds),n,any) == exp_fold(ds,n,any) : F.Ex}:
  match ds:
    case Nil{}: {==}
    case Con{+d,+rest}:
      (h,t) = valid
      exp_step(d,rest,n,any,encode(d,cap,word,room,h),exponent(rest,exp_push(n,d),True{},cap,word,room,t))

def signed_exp(neg: Bool,s: String) -> String:
  match neg:
    case True{}: SCon{'-',s}
    case False{}: SCon{'+',s}

def scientific_tail(neg: Bool,+s: String,+sign: U32,+a: F.Dec,+n: U32,scan: {F.Rd.expo(s,0,False{}) == F.Ex{SNil{},n,True{}} : F.Ex}) ->
    {F.Rd.exp(sign,SCon{'e',signed_exp(neg,s)},a) == F.Rd.done(sign,a,neg,n) : Maybe<&2,F.F64>}:
  match neg:
    case True{}:
      %Equal.sym(F.Ex,F.Rd.expo(s,0,False{}),F.Ex{SNil{},n,True{}},scan) :
        {F.Rd.eend(sign,a,True{},_) == F.Rd.done(sign,a,True{},n) : Maybe<&2,F.F64>}
      {==}
    case False{}:
      %Equal.sym(F.Ex,F.Rd.expo(s,0,False{}),F.Ex{SNil{},n,True{}},scan) :
        {F.Rd.eend(sign,a,False{},_) == F.Rd.done(sign,a,False{},n) : Maybe<&2,F.F64>}
      {==}
