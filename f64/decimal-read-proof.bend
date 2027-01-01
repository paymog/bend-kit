import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./trunc-proof.bend as T

def inside(a: Bool,b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool} & {b == True{} : Bool}:
  match a b:
    case True{} True{}: ({==},{==})
    case True{} False{}: Empty.absurd({True{} == True{} : Bool} & {False{} == True{} : Bool},T.false_true(ok))
    case False{} True{}: Empty.absurd({False{} == True{} : Bool} & {True{} == True{} : Bool},T.false_true(ok))
    case False{} False{}: Empty.absurd({False{} == True{} : Bool} & {False{} == True{} : Bool},T.false_true(ok))

def le_nat(+a: U32,+b: U32,h: {U32.is_le(a,b) == True{} : Bool}) -> N.le(U32.to_nat(a),U32.to_nat(b)):
  %L.u32_is_le_nat(a,b) : {_ == True{} : Bool}
  h

def digit_at(+c: U32,bounds: {U32.is_ge(c,48) == True{} : Bool} & {U32.is_le(c,57) == True{} : Bool}) ->
    {U32.to_nat(U32.sub(c,48)) == Nat.sub(U32.to_nat(c),48n) : Nat} & N.lt(U32.to_nat(U32.sub(c,48)),10n):
  (lo,hi) = bounds
  +d = U32.to_nat(U32.sub(c,48))
  +n = U32.to_nat(c)
  +eq = L.u32_sub_nat(c,48,(%L.u32_ge_le(c,48) : {_ == True{} : Bool}; lo))
  (eq,(%Equal.sym(Nat,d,Nat.sub(n,48n),eq) : N.lt(_,10n);
    N.lt_of_le_of_lt(Nat.sub(n,48n),9n,10n,N.sub_le_sub_right(n,57n,le_nat(c,57,hi),48n),{==})))

def digit(+c: U32,ok: {F.Rd.is_digit(c) == True{} : Bool}) ->
    {U32.to_nat(U32.sub(c,48)) == Nat.sub(U32.to_nat(c),48n) : Nat} & N.lt(U32.to_nat(U32.sub(c,48)),10n):
  digit_at(c,inside(U32.is_ge(c,48),U32.is_le(c,57),ok))

def ten_room() -> N.lt(10n,L.pow2(16n)):
  N.lt_trans(10n,L.pow2(4n),L.pow2(16n),{==},Field.pow2_lt(4n,16n,{==}))

def coefficient(acc: F.Dec) -> List<&2,U32>:
  F.Dec{d,nd,frac,seen} = acc
  d

def magnitude(+base: Nat,acc: F.Dec) -> Nat:
  Big.value(base,coefficient(acc))

def limbs(+base: Nat,acc: F.Dec) -> Type:
  Big.limbs(coefficient(acc),base)

def ten_word(+d: U32,+n: Nat,+base: Nat,e: {U32.to_nat(d) == n : Nat},h: N.lt(n,base)) -> N.le(U32.to_nat(d),base):
  %Equal.sym(Nat,U32.to_nat(d),n,e) : N.le(_,base)
  N.le_of_lt(n,base,h)

def push_value(+base: Nat,+d: List<&2,U32>,+v: U32,+n: Nat,e: {U32.to_nat(10) == n : Nat},
    result: {Big.value(base,F.Big.mul1(d,10,v)) ==
      Nat.add(Nat.mul(Big.value(base,d),U32.to_nat(10)),U32.to_nat(v)) : Nat} & Big.limbs(F.Big.mul1(d,10,v),base)) ->
    {Big.value(base,F.Big.mul1(d,10,v)) == Nat.add(Nat.mul(Big.value(base,d),n),U32.to_nat(v)) : Nat} &
      Big.limbs(F.Big.mul1(d,10,v),base):
  (eq,valid) = result
  +value = Big.value(base,d)
  +out = Big.value(base,F.Big.mul1(d,10,v))
  +c = U32.to_nat(v)
  (Equal.trans(Nat,out,Nat.add(Nat.mul(value,U32.to_nat(10)),c),Nat.add(Nat.mul(value,n),c),eq,
    Equal.cong(Nat,Nat,m => Nat.add(Nat.mul(value,m),c),U32.to_nat(10),n,e)),valid)

def push_case(+base: Nat,+d: List<&2,U32>,+v: U32,+n: Nat,+e: {U32.to_nat(10) == n : Nat},radix: {L.pow2(16n) == base : Nat},
    square: {L.pow2(32n) == Nat.mul(base,base) : Nat},valid: Big.limbs(d,base),small: N.lt(U32.to_nat(v),n),+room: N.lt(n,base)) ->
    {Big.value(base,F.Big.mul1(d,10,v)) == Nat.add(Nat.mul(Big.value(base,d),n),U32.to_nat(v)) : Nat} & Big.limbs(F.Big.mul1(d,10,v),base):
  push_value(base,d,v,n,e,
    Big.mul1_at(d,10,v,base,L.pow2(32n),radix,{==},square,ten_word(10,n,base,e,room),
      N.lt_trans(U32.to_nat(v),n,base,small,room),valid))

def link_push(+base: Nat,+frac: Bool,+v: U32,+acc: F.Dec,+d: List<&2,U32>,
    before: {coefficient(acc) == d : List<&2,U32>},
    after: {coefficient(F.Dec.push(frac,v,acc)) == F.Big.mul1(d,10,v) : List<&2,U32>},
    computation: {Big.value(base,F.Big.mul1(d,10,v)) == Nat.add(Nat.mul(Big.value(base,d),10n),U32.to_nat(v)) : Nat} &
      Big.limbs(F.Big.mul1(d,10,v),base)) ->
    {Big.value(base,coefficient(F.Dec.push(frac,v,acc))) ==
      Nat.add(Nat.mul(Big.value(base,coefficient(acc)),10n),U32.to_nat(v)) : Nat} &
      Big.limbs(coefficient(F.Dec.push(frac,v,acc)),base):
  %Equal.sym(List<&2,U32>,coefficient(acc),d,before) :
    ({Big.value(base,coefficient(F.Dec.push(frac,v,acc))) == Nat.add(Nat.mul(Big.value(base,_),10n),U32.to_nat(v)) : Nat} &
      Big.limbs(coefficient(F.Dec.push(frac,v,acc)),base))
  %Equal.sym(List<&2,U32>,coefficient(F.Dec.push(frac,v,acc)),F.Big.mul1(d,10,v),after) :
    ({Big.value(base,_) == Nat.add(Nat.mul(Big.value(base,d),10n),U32.to_nat(v)) : Nat} & Big.limbs(_,base))
  computation

def append(ds: List<&2,U32>,v: U32) -> {F.Dec.append(ds,v) == F.Big.mul1(ds,10,v) : List<&2,U32>}:
  match ds:
    case Nil{}: {==}
    case a <> Nil{}: {==}
    case a <> b <> Nil{}: {==}
    case a <> b <> c <> Nil{}: {==}
    case a <> b <> c <> d <> Nil{}: {==}
    case a <> b <> c <> d <> e <> rest: {==}

def push_at(+base: Nat,+frac: Bool,+v: U32,acc: F.Dec,radix: {L.pow2(16n) == base : Nat},
    square: {L.pow2(32n) == Nat.mul(base,base) : Nat},room: N.lt(10n,base),
    valid: Big.limbs(coefficient(acc),base),small: N.lt(U32.to_nat(v),10n)) ->
    {Big.value(base,coefficient(F.Dec.push(frac,v,acc))) == Nat.add(Nat.mul(Big.value(base,coefficient(acc)),10n),U32.to_nat(v)) : Nat} &
      Big.limbs(coefficient(F.Dec.push(frac,v,acc)),base):
  F.Dec{+d,+nd,+fs,+seen} = acc
  link_push(base,frac,v,F.Dec{d,nd,fs,seen},d,{==},append(d,v),push_case(base,d,v,10n,{==},radix,square,valid,small,room))

type Radix<-base: Nat> is Data:
  Radix{width: {L.pow2(16n) == base : Nat}, square: {L.pow2(32n) == Nat.mul(base,base) : Nat}, room: N.lt(10n,base)}

def radix() -> Radix<L.pow2(16n)>:
  Radix{{==},Big.radix_square(16n,32n,{==}),ten_room()}

def push(+base: Nat,+frac: Bool,+v: U32,+acc: F.Dec,r: Radix<base>,valid: limbs(base,acc),small: N.lt(U32.to_nat(v),10n)) ->
    {magnitude(base,F.Dec.push(frac,v,acc)) == Nat.add(Nat.mul(magnitude(base,acc),10n),U32.to_nat(v)) : Nat} &
      limbs(base,F.Dec.push(frac,v,acc)):
  Radix{width,square,room} = r
  push_at(base,frac,v,acc,width,square,room,valid,small)

def horner(s: String,+acc: Nat) -> Nat:
  match s:
    case SNil{}: acc
    case SCon{Chr{c},t}: horner(t,Nat.add(Nat.mul(acc,10n),Nat.sub(U32.to_nat(c),48n)))

def all_digits(s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{c},t}: {F.Rd.is_digit(c) == True{} : Bool} & all_digits(t)

def fence(s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{c},t}: {F.Rd.is_digit(c) == False{} : Bool}

def delimiter(+t: String,+c: U32,+frac: Bool,+acc: F.Dec) ->
    {F.Rd.digits.go(t,False{},c,frac,acc) == (SCon{Chr{c},t},acc) : String & F.Dec}:
  match t:
    case SNil{}: {==}
    case SCon{Chr{h},rest}: {==}

def stop(s: String,+frac: Bool,+acc: F.Dec,end: fence(s)) -> {F.Rd.digits(s,frac,acc) == (s,acc) : String & F.Dec}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      %Equal.sym(Bool,F.Rd.is_digit(c),False{},end) : {F.Rd.digits.go(t,_,c,frac,acc) == (SCon{Chr{c},t},acc) : String & F.Dec}
      delimiter(t,c,frac,acc)

def consume(+c: U32,+s: String,+frac: Bool,+acc: F.Dec) ->
    {F.Rd.digits.go(s,True{},c,frac,acc) == F.Rd.digits(s,frac,F.Dec.push(frac,U32.sub(c,48),acc)) : String & F.Dec}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{d},tail}: {==}

def step(+c: U32,+s: String,+frac: Bool,+acc: F.Dec,ok: {F.Rd.is_digit(c) == True{} : Bool}) ->
    {F.Rd.digits(SCon{Chr{c},s},frac,acc) == F.Rd.digits(s,frac,F.Dec.push(frac,U32.sub(c,48),acc)) : String & F.Dec}:
  %Equal.sym(Bool,F.Rd.is_digit(c),True{},ok) : {F.Rd.digits.go(s,_,c,frac,acc) ==
      F.Rd.digits(s,frac,F.Dec.push(frac,U32.sub(c,48),acc)) : String & F.Dec}
  consume(c,s,frac,acc)

def magnitude_out(+base: Nat,p: String & F.Dec) -> Nat:
  (s,acc) = p
  magnitude(base,acc)

def suffix_out(p: String & F.Dec) -> String:
  (s,acc) = p
  s

def Scan(+base: Nat,+prefix: String,+tail: String,+frac: Bool,+acc: F.Dec) -> Type:
  {suffix_out(F.Rd.digits(prefix ++ tail,frac,acc)) == tail : String} &
    {magnitude_out(base,F.Rd.digits(prefix ++ tail,frac,acc)) == horner(prefix,magnitude(base,acc)) : Nat}

def scanner_nil(+base: Nat,+s: String,+frac: Bool,+acc: F.Dec,+eq: {F.Rd.digits(s,frac,acc) == (s,acc) : String & F.Dec}) ->
    Scan(base,SNil{},s,frac,acc):
  (Equal.cong(String & F.Dec,String,suffix_out,F.Rd.digits(s,frac,acc),(s,acc),eq),
   Equal.cong(String & F.Dec,Nat,p => magnitude_out(base,p),F.Rd.digits(s,frac,acc),(s,acc),eq))

def scanner_cons(+base: Nat,+c: U32,+prefix: String,+tail: String,+frac: Bool,+acc: F.Dec,ok: {F.Rd.is_digit(c) == True{} : Bool},
    dec: {U32.to_nat(U32.sub(c,48)) == Nat.sub(U32.to_nat(c),48n) : Nat},
    push_eq: {magnitude(base,F.Dec.push(frac,U32.sub(c,48),acc)) == Nat.add(Nat.mul(magnitude(base,acc),10n),U32.to_nat(U32.sub(c,48))) : Nat},
    next: Scan(base,prefix,tail,frac,F.Dec.push(frac,U32.sub(c,48),acc))) ->
    Scan(base,SCon{Chr{c},prefix},tail,frac,acc):
  (e,v) = next
  -p = F.Rd.digits(SCon{Chr{c},prefix ++ tail},frac,acc)
  -q = F.Rd.digits(prefix ++ tail,frac,F.Dec.push(frac,U32.sub(c,48),acc))
  %Equal.sym(String & F.Dec,p,q,step(c,prefix ++ tail,frac,acc,ok)) :
    ({suffix_out(_) == tail : String} & {magnitude_out(base,_) == horner(SCon{Chr{c},prefix},magnitude(base,acc)) : Nat})
  (e,(%dec : {magnitude_out(base,q) == horner(prefix,Nat.add(Nat.mul(magnitude(base,acc),10n),_)) : Nat}
      %push_eq : {magnitude_out(base,q) == horner(prefix,_) : Nat}
      v))

def scanner_pushed(+base: Nat,+p: String,+c: U32,+t: String,+f: Bool,+a: F.Dec,ok: {F.Rd.is_digit(c) == True{} : Bool},
    eq: {U32.to_nat(U32.sub(c,48)) == Nat.sub(U32.to_nat(c),48n) : Nat},
    pushed: {magnitude(base,F.Dec.push(f,U32.sub(c,48),a)) == Nat.add(Nat.mul(magnitude(base,a),10n),U32.to_nat(U32.sub(c,48))) : Nat} &
      limbs(base,F.Dec.push(f,U32.sub(c,48),a)),
    next: limbs(base,F.Dec.push(f,U32.sub(c,48),a)) -> Scan(base,p,t,f,F.Dec.push(f,U32.sub(c,48),a))) ->
    Scan(base,SCon{Chr{c},p},t,f,a):
  (step,valid) = pushed
  scanner_cons(base,c,p,t,f,a,ok,eq,step,next(valid))

def scanner_digit(+base: Nat,+p: String,+c: U32,+t: String,+f: Bool,+a: F.Dec,ok: {F.Rd.is_digit(c) == True{} : Bool},
    r: Radix<base>,valid: limbs(base,a),
    decoded: {U32.to_nat(U32.sub(c,48)) == Nat.sub(U32.to_nat(c),48n) : Nat} & N.lt(U32.to_nat(U32.sub(c,48)),10n),
    next: limbs(base,F.Dec.push(f,U32.sub(c,48),a)) -> Scan(base,p,t,f,F.Dec.push(f,U32.sub(c,48),a))) ->
    Scan(base,SCon{Chr{c},p},t,f,a):
  (eq,small) = decoded
  scanner_pushed(base,p,c,t,f,a,ok,eq,push(base,f,U32.sub(c,48),a,r,valid,small),next)

def scanner(+prefix: String,+tail: String,+frac: Bool,+acc: F.Dec,+base: Nat,+r: Radix<base>,ok: all_digits(prefix),
    end: fence(tail),valid: limbs(base,acc)) -> Scan(base,prefix,tail,frac,acc):
  match prefix:
    case SNil{}: scanner_nil(base,tail,frac,acc,stop(tail,frac,acc,end))
    case SCon{Chr{+c},+p}:
      (+here,rest) = ok
      scanner_digit(base,p,c,tail,frac,acc,here,r,valid,digit(c,here),
        v => scanner(p,tail,frac,F.Dec.push(frac,U32.sub(c,48),acc),base,r,rest,end,v))
