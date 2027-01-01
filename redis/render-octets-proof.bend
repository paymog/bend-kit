import Base
import ./pure.bend as R
import ../bytes/append-proof.bend as P
import ../bytes/canonical-model.bend as M
import ../bignum/text-ascii-proof.bend as Digits
import ../bignum/sub-word-proof.bend as Words
import bend-mathlib@0.8.0.0/nat.bend as N

def Octets(+s: String) -> Data:
  {P.mask(s) == s : String}

def append(+a: String,+b: String,ha: Octets(a),hb: Octets(b)) -> Octets(a ++ b):
  %Equal.sym(String,P.mask(a ++ b),P.mask(a) ++ P.mask(b),M.mask_append(a,b)) : {_ == a ++ b : String}
  %Equal.sym(String,P.mask(a),a,ha) : {_ ++ P.mask(b) == a ++ b : String}
  %Equal.sym(String,P.mask(b),b,hb) : {a ++ _ == a ++ b : String}
  {==}

def digit_head(+d: U32,good: N.lt(U32.to_nat(d),10n)) -> Octets(SCon{Chr{U32.add(48,d)},SNil{}}):
  Digits.digit.elim(x => Octets(SCon{Chr{U32.add(48,x)},SNil{}}),d,good,
    {==},{==},{==},{==},{==},{==},{==},{==},{==},{==})

def digit(+d: U32,+tail: String,good: N.lt(U32.to_nat(d),10n),rest: Octets(tail)) -> Octets(SCon{Chr{U32.add(48,d)},tail}):
  append(SCon{Chr{U32.add(48,d)},SNil{}},tail,digit_head(d,good),rest)

def cons(+c: U32,+t: String,h: Digits.Digit<c>,tail: Octets(t)) -> Octets(SCon{Chr{c},t}):
  Digits.Digit{+d,range,byte} = h
  %Equal.sym(U32,c,U32.add(48,d),byte) : Octets(SCon{Chr{_},t})
  digit(d,t,range,tail)

def all(+s: String,h: Digits.All(s)) -> Octets(s):
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      (head,tail) = h
      cons(c,t,head,all(t,tail))

def u32(+n: U32) -> Octets(U32.show(n)):
  all(U32.show(n),Digits.u32.all(n))

def last(+hi: U32,+lo: U32) -> U32:
  +a = U32.shrn(hi,16n)
  +x = U32.or(U32.shln(U32.mod(a,10),16n),U32.and(hi,65535))
  +y = U32.or(U32.shln(U32.mod(x,10),16n),U32.shrn(lo,16n))
  U32.or(U32.shln(U32.mod(y,10),16n),U32.and(lo,65535))

def hi_word(q: U32 & U32 & U32) -> U32:
  (hi,lo,d) = q
  hi

def lo_word(q: U32 & U32 & U32) -> U32:
  (hi,lo,d) = q
  lo

def rem_word(q: U32 & U32 & U32) -> U32:
  (hi,lo,d) = q
  d

def div_digits(+hi: U32,+lo: U32) -> N.lt(U32.to_nat(rem_word(R.u64.div10(hi,lo))),10n):
  Words.remainder(last(hi,lo),10,10n,{==},{==})

def go(f: Nat,+hi: U32,+lo: U32,+d: U32,+s: String,+z: Bool,range: N.lt(U32.to_nat(d),10n),rest: Octets(s)) ->
    Octets(R.u64.show.go(f,(hi,lo,d),s,z)):
  match f z:
    case 0n _: rest
    case 1n+p True{}: rest
    case 1n+p False{}:
      +t : String = SCon{Chr{U32.add(48,d)},s}
      go(p,hi_word(R.u64.div10(hi,lo)),lo_word(R.u64.div10(hi,lo)),rem_word(R.u64.div10(hi,lo)),t,
        U32.is_eq(U32.or(hi,lo),0),div_digits(hi,lo),digit(d,s,range,rest))

def unsigned(+hi: U32,+lo: U32) -> Octets(R.u64.show(hi,lo)):
  go(20n,hi_word(R.u64.div10(hi,lo)),lo_word(R.u64.div10(hi,lo)),rem_word(R.u64.div10(hi,lo)),"",False{},div_digits(hi,lo),{==})

def signed_of(w: U32 & U32,neg: Bool) -> Octets(R.i64.show.of(w,neg)):
  match w neg:
    case Tuple{+hi,+lo} True{}: append("-",R.u64.show(hi,lo),{==},unsigned(hi,lo))
    case Tuple{hi,lo} False{}: unsigned(hi,lo)

def signed(+hi: U32,+lo: U32) -> Octets(R.i64.show(hi,lo)):
  +neg = U32.is_le(2147483648,hi)
  signed_of(Bool.pick(U32 & U32,neg,R.i64.neg(hi,lo),(hi,lo)),neg)
