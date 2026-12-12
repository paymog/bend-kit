import Base
import ./f64.bend as F
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-positive-cut-proof.bend as Min
import ../lemmas/word-arithmetic-proof.bend as Ring
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bytes/append-proof.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import bend-mathlib@0.8.0.0/nat.bend as N

def quotient(+n: U32) -> U32: U32.div(n,10)
def digit(+n: U32) -> U32: U32.mod(n,10)
def raw(+n: U32) -> U32:
  U32.sub(U32.add(U32.mul(quotient(n),10),U32.add(48,digit(n))),48)

def unescape(+a: U32,+d: U32) -> {U32.sub(U32.add(a,U32.add(48,d)),48) == U32.add(a,d) : U32}:
  %U32.add_comm(d,48) : {U32.sub(U32.add(a,_),48) == U32.add(a,d) : U32}
  %Ring.u32_assoc(a,d,48) : {U32.sub(_,48) == U32.add(a,d) : U32}
  Ring.u32_add_sub(U32.add(a,d),48)

def last(+n: U32) -> {raw(n) == n : U32}:
  +a = U32.mul(quotient(n),10)
  +d = digit(n)
  Equal.trans(U32,raw(n),U32.add(a,d),n,unescape(a,d),L.u32_div_mul_add_mod(n,10,{==}))

def min_left(+n: U32,+limit: U32,test: {U32.is_lt(n,limit) == True{} : Bool}) -> {U32.min(n,limit) == n : U32}:
  +t = U32.is_lt(n,limit)
  Equal.trans(U32,U32.min(n,limit),Bool.pick(U32,t,n,limit),n,Min.min_pick(n,limit),
    Equal.cong(Bool,U32,b => Bool.pick(U32,b,n,limit),t,True{},test))

def accumulate(+n: U32,+limit: U32,fit: N.lt(U32.to_nat(n),U32.to_nat(limit))) -> {U32.min(raw(n),limit) == n : U32}:
  +test : {U32.is_lt(n,limit) == True{} : Bool} = (%Equal.sym(Bool,U32.is_lt(n,limit),Nat.is_lt(U32.to_nat(n),U32.to_nat(limit)),L.u32_is_lt_nat(n,limit)) : {_ == True{} : Bool}; fit)
  Equal.trans(U32,U32.min(raw(n),limit),U32.min(n,limit),n,
    Equal.cong(U32,U32,x => U32.min(x,limit),raw(n),n,last(n)),min_left(n,limit,test))

def parse_digit(+n: U32, +tail: String, +seen: Bool, letter: Replay.Letter<U32.add(48,digit(n)),digit(n)>,
    roundtrip: {Replay.exp_push(quotient(n),digit(n)) == n : U32}) ->
  {F.Rd.expo(SCon{Chr{U32.add(48,digit(n))},tail},quotient(n),seen) == F.Rd.expo(tail,n,True{}) : F.Ex}:
  Replay.Letter{yes,_} = letter
  +c = U32.add(48,digit(n))
  +t = quotient(n)
  +step = Replay.exp_push(t,digit(n))
  %Equal.sym(Bool,F.Rd.is_digit(c),True{},yes) :
    {F.Txt.if(F.Ex,_,u => F.Rd.expo(tail,step,True{}),u => F.Ex{SCon{Chr{c},tail},t,seen}) == F.Rd.expo(tail,n,True{}) : F.Ex}
  Equal.cong(U32,F.Ex,j => F.Rd.expo(tail,j,True{}),step,n,roundtrip)

def decode_digit(+n: U32,+tail: String,+seen: Bool,+cap: Nat,word: {L.pow2(32n) == cap : Nat},room: N.lt(58n,cap),
    fit: N.lt(U32.to_nat(n),U32.to_nat(999999)),within: N.lt(U32.to_nat(digit(n)),10n)) ->
  {F.Rd.expo(SCon{Chr{U32.add(48,digit(n))},tail},quotient(n),seen) == F.Rd.expo(tail,n,True{}) : F.Ex}:
  parse_digit(n,tail,seen,Replay.encode(digit(n),cap,word,room,within),accumulate(n,999999,fit))

type Division<-n: U32,-p: Nat,-limit: U32> is Data:
  Division{room: N.lt(U32.to_nat(quotient(n)),p),
    small: N.lt(U32.to_nat(quotient(n)),U32.to_nat(limit)),
    decimal: N.lt(U32.to_nat(digit(n)),10n)}

def divide_at(+n: U32,+p: Nat,+limit: U32,
    fit: N.lt(U32.to_nat(n),Nat.mul(10n,p)),small: N.lt(U32.to_nat(n),U32.to_nat(limit)),
    spec: {Nat.add(Nat.mul(U32.to_nat(quotient(n)),10n),U32.to_nat(digit(n))) == U32.to_nat(n) : Nat} & N.lt(U32.to_nat(digit(n)),10n)) ->
    Division<n,p,limit>:
  (rank,decimal) = spec
  +q = U32.to_nat(quotient(n))
  +r = U32.to_nat(digit(n))
  +a = Nat.mul(q,10n)
  +v = U32.to_nat(n)
  +cap = U32.to_nat(limit)
  +le : N.le(a,v) = (%rank : N.le(a,_); N.le_add_right(a,r))
  +upper : N.lt(a,Nat.mul(p,10n)) =
    (%N.mul_comm(10n,p) : N.lt(a,_); N.lt_of_le_of_lt(a,v,Nat.mul(10n,p),le,fit))
  +lower : N.le(q,a) = (%N.mul_one(q) : N.le(_,a); N.mul_le_mul_left(1n,10n,q,{==}))
  Division{N.lt_of_mul_lt_mul_right(q,p,10n,upper),N.lt_of_le_of_lt(q,v,cap,N.le_trans(q,a,v,lower,le),small),decimal}

def with_more(+n: U32,+p: Nat,+limit: U32,
    fit: N.lt(U32.to_nat(n),Nat.mul(10n,p)),small: N.lt(U32.to_nat(n),U32.to_nat(limit))) -> Division<n,p,limit>:
  divide_at(n,p,limit,fit,small,L.u32_divmod_nat(n,10,{==}))

def seen_after(+n: U32,+any: Bool) -> Bool: Bool.or(any,Bool.not(U32.is_zero(n)))

def seen_zero(any: Bool) -> {seen_after(0,any) == any : Bool}:
  match any:
    case True{}: {==}
    case False{}: {==}

def seen_digit(any: Bool,+n: U32,nonzero: {U32.is_zero(n) == False{} : Bool}) -> {seen_after(n,any) == True{} : Bool}:
  match any:
    case True{}: {==}
    case False{}: Equal.cong(Bool,Bool,Bool.not,U32.is_zero(n),False{},nonzero)

def zero_scan(+n: U32,+suffix: String,+any: Bool,z: {n == 0 : U32}) ->
    {F.Rd.expo(suffix,0,any) == F.Rd.expo(suffix,n,seen_after(n,any)) : F.Ex}:
  Equal.trans(F.Ex,F.Rd.expo(suffix,0,any),F.Rd.expo(suffix,0,seen_after(0,any)),F.Rd.expo(suffix,n,seen_after(n,any)),
    Equal.cong(Bool,F.Ex,b => F.Rd.expo(suffix,0,b),any,seen_after(0,any),Equal.sym(Bool,seen_after(0,any),any,seen_zero(any))),
    Equal.cong(U32,F.Ex,a => F.Rd.expo(suffix,a,seen_after(a,any)),0,n,Equal.sym(U32,n,0,z)))

def digit_char(+n: U32) -> Char: Chr{U32.add(48,digit(n))}

def GoScan(+f: Nat,+n: U32,+s: String,+any: Bool) -> Type:
  {F.Rd.expo(U32.show.go(f,n,s),0,any) == F.Rd.expo(s,n,seen_after(n,any)) : F.Ex}

def more_scan(+f: Nat,+n: U32,+s: String,+any: Bool,+cap: Nat,
    word: {L.pow2(32n) == cap : Nat},room: N.lt(58n,cap),
    fit: N.lt(U32.to_nat(n),U32.to_nat(999999)),decimal: N.lt(U32.to_nat(digit(n)),10n),
    +nonzero: {U32.is_zero(n) == False{} : Bool},rec: GoScan(f,quotient(n),SCon{digit_char(n),s},any)) -> GoScan(1n+f,n,s,any):
  +q = quotient(n)
  +tail : String = SCon{digit_char(n),s}
  +a = F.Rd.expo(U32.show.go(f,q,tail),0,any)
  +b = F.Rd.expo(tail,q,seen_after(q,any))
  +c = F.Rd.expo(s,n,True{})
  +out = F.Rd.expo(s,n,seen_after(n,any))
  %Equal.sym(Bool,U32.is_zero(n),False{},nonzero) :
    {F.Rd.expo(U32.show.fin(f,s,n,_),0,any) == out : F.Ex}
  Equal.trans(F.Ex,a,b,out,rec,Equal.trans(F.Ex,b,c,out,decode_digit(n,s,seen_after(q,any),cap,word,room,fit,decimal),
    Equal.cong(Bool,F.Ex,z => F.Rd.expo(s,n,z),True{},seen_after(n,any),Equal.sym(Bool,seen_after(n,any),True{},seen_digit(any,n,nonzero)))))

def step(zero: Bool,+f: Nat,+n: U32,+s: String,+any: Bool,+cap: Nat,
    word: {L.pow2(32n) == cap : Nat},room: N.lt(58n,cap),fit: N.lt(U32.to_nat(n),U32.to_nat(999999)),
    +test: {U32.is_zero(n) == zero : Bool},division: Division<n,Nat.pow(10n,f),999999>,
    rec: @r: N.lt(U32.to_nat(quotient(n)),Nat.pow(10n,f)) -> N.lt(U32.to_nat(quotient(n)),U32.to_nat(999999)) ->
      GoScan(f,quotient(n),SCon{digit_char(n),s},any)) -> GoScan(1n+f,n,s,any):
  match zero:
    case True{}:
      +shown = U32.show.fin(f,s,n,U32.is_zero(n))
      +show_eq : {shown == s : String} = Equal.cong(Bool,String,z => U32.show.fin(f,s,n,z),U32.is_zero(n),True{},test)
      Equal.trans(F.Ex,F.Rd.expo(shown,0,any),F.Rd.expo(s,0,any),F.Rd.expo(s,n,seen_after(n,any)),
        Equal.cong(String,F.Ex,t => F.Rd.expo(t,0,any),shown,s,show_eq),zero_scan(n,s,any,Packed.u32_eq_true(n,0,test)))
    case False{}:
      Division{q,small,digit} = division
      more_scan(f,n,s,any,cap,word,room,fit,digit,test,rec(q,small))

def go(f: Nat,+n: U32,+s: String,+any: Bool,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),
    fuel: N.lt(U32.to_nat(n),Nat.pow(10n,f)),+fit: N.lt(U32.to_nat(n),U32.to_nat(999999))) -> GoScan(f,n,s,any):
  match f:
    case 0n: zero_scan(n,s,any,Fields.zero_eq(n,fuel))
    case 1n+ +p:
      step(U32.is_zero(n),p,n,s,any,cap,word,room,fit,{==},with_more(n,Nat.pow(10n,p),999999,fuel,fit),
        q => small => go(p,quotient(n),SCon{digit_char(n),s},any,cap,word,room,q,small))

def plain(zero: Bool,+n: U32,+any: Bool,test: {U32.is_zero(n) == zero : Bool},proof: GoScan(10n,n,SNil{},any)) ->
    {F.Rd.expo(U32.show.if(n,zero),0,any) == F.Ex{SNil{},n,True{}} : F.Ex}:
  match zero:
    case True{}:
      %Equal.sym(U32,n,0,Packed.u32_eq_true(n,0,test)) : {F.Rd.expo("0",0,any) == F.Ex{SNil{},_,True{}} : F.Ex}
      {==}
    case False{}:
      +b = seen_after(n,any)
      Equal.trans(F.Ex,F.Rd.expo(U32.show.go(10n,n,SNil{}),0,any),F.Ex{SNil{},n,b},F.Ex{SNil{},n,True{}},proof,
        Equal.cong(Bool,F.Ex,j => F.Ex{SNil{},n,j},b,True{},seen_digit(any,n,test)))

def scan_show(+n: U32,+any: Bool,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),
    fuel: N.lt(U32.to_nat(n),Nat.pow(10n,10n)),fit: N.lt(U32.to_nat(n),U32.to_nat(999999))) ->
    {F.Rd.expo(U32.show(n),0,any) == F.Ex{SNil{},n,True{}} : F.Ex}:
  plain(U32.is_zero(n),n,any,{==},go(10n,n,SNil{},any,cap,word,room,fuel,fit))

def scan_exp(pad: Bool,+n: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},+room: N.lt(58n,cap),
    fuel: N.lt(U32.to_nat(n),Nat.pow(10n,10n)),fit: N.lt(U32.to_nat(n),U32.to_nat(999999))) ->
    {F.Rd.expo(F.Sh.exp.if(pad,n),0,False{}) == F.Ex{SNil{},n,True{}} : F.Ex}:
  match pad:
    case True{}: scan_show(n,True{},cap,word,room,fuel,fit)
    case False{}: scan_show(n,False{},cap,word,room,fuel,fit)
