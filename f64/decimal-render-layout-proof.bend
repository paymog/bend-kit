import Base
import ./f64.bend as F
import ./decimal-digit-replay-proof.bend as Replay
import ../bytes/append-proof.bend as StringProof
import bend-mathlib@0.8.0.0/nat.bend as N

# Layout works on the digit list before ASCII encoding, so replay can use
# the same coefficient proof for the printer and the reader.
def zeros(n: Nat) -> List<&2,U32>:
  match n:
    case 0n: Nil{}
    case 1n+p: 0 <> zeros(p)

def take(n: Nat,ds: List<&2,U32>) -> List<&2,U32>:
  match n ds:
    case 0n _: Nil{}
    case 1n+p Nil{}: Nil{}
    case 1n+p Con{d,t}: d <> take(p,t)

def drop(n: Nat,ds: List<&2,U32>) -> List<&2,U32>:
  match n ds:
    case 0n d: d
    case 1n+p Nil{}: Nil{}
    case 1n+p Con{d,t}: drop(p,t)

def fill(n: Nat) -> {F.Sh.chars(zeros(n)) == F.Sh.fill(n) : String}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(String,String,s => SCon{'0',s},F.Sh.chars(zeros(p)),F.Sh.fill(p),fill(p))

def chars_take(n: Nat,ds: List<&2,U32>) -> {F.Sh.chars(take(n,ds)) == String.take(F.Sh.chars(ds),n) : String}:
  match n ds:
    case 0n Nil{}: {==}
    case 0n Con{d,t}: {==}
    case 1n+p Nil{}: {==}
    case 1n+p Con{+d,+t}:
      Equal.cong(String,String,s => SCon{Chr{U32.add(48,d)},s},F.Sh.chars(take(p,t)),String.take(F.Sh.chars(t),p),chars_take(p,t))

def chars_drop(n: Nat,ds: List<&2,U32>) -> {F.Sh.chars(drop(n,ds)) == String.drop(F.Sh.chars(ds),n) : String}:
  match n ds:
    case 0n Nil{}: {==}
    case 0n Con{d,t}: {==}
    case 1n+p Nil{}: {==}
    case 1n+p Con{d,t}: chars_drop(p,t)

def chars_length(ds: List<&2,U32>) -> {String.length(F.Sh.chars(ds)) == List.length(&2,U32,ds) : Nat}:
  match ds:
    case Nil{}: {==}
    case Con{d,+t}: Equal.cong(Nat,Nat,n => 1n+n,String.length(F.Sh.chars(t)),List.length(&2,U32,t),chars_length(t))

def append(xs: List<&2,U32>,+ys: List<&2,U32>) -> List<&2,U32>:
  match xs:
    case Nil{}: ys
    case Con{d,t}: d <> append(t,ys)

def concat(xs: List<&2,U32>,+ys: List<&2,U32>) -> {F.Sh.chars(append(xs,ys)) == F.Sh.chars(xs) ++ F.Sh.chars(ys) : String}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}:
      Equal.cong(String,String,s => SCon{Chr{U32.add(48,x)},s},F.Sh.chars(append(t,ys)),F.Sh.chars(t) ++ F.Sh.chars(ys),concat(t,ys))

def zero_digits(n: Nat) -> Replay.digits(zeros(n)):
  match n:
    case 0n: Unit{}
    case 1n+p: ({==},zero_digits(p))

def small(+ds: List<&2,U32>,+k: U32) ->
    {F.Sh.fixed(False{},F.Sh.chars(ds),k) == F.Sh.chars(0 <> Nil{}) ++ SCon{'.',F.Sh.chars(append(zeros(U32.to_nat(U32.sub(400,k))),ds))} : String}:
  +n = U32.to_nat(U32.sub(400,k))
  +t = F.Sh.chars(ds)
  Equal.cong(String,String,s => SCon{'0',SCon{'.',s}},F.Sh.fill(n) ++ t,F.Sh.chars(append(zeros(n),ds)),
    Equal.trans(String,F.Sh.fill(n) ++ t,F.Sh.chars(zeros(n)) ++ t,F.Sh.chars(append(zeros(n),ds)),
      Equal.cong(String,String,s => s ++ t,F.Sh.fill(n),F.Sh.chars(zeros(n)),Equal.sym(String,F.Sh.chars(zeros(n)),F.Sh.fill(n),fill(n))),
      Equal.sym(String,F.Sh.chars(append(zeros(n),ds)),F.Sh.chars(zeros(n)) ++ t,concat(zeros(n),ds))))

def split(+ds: List<&2,U32>,+n: Nat) ->
    {F.Sh.fixed.big(False{},F.Sh.chars(ds),n) == F.Sh.chars(take(n,ds)) ++ SCon{'.',F.Sh.chars(drop(n,ds))} : String}:
  +a = String.take(F.Sh.chars(ds),n)
  +b = String.drop(F.Sh.chars(ds),n)
  +c = F.Sh.chars(take(n,ds))
  +d = F.Sh.chars(drop(n,ds))
  Equal.trans(String,a ++ SCon{'.',b},c ++ SCon{'.',b},c ++ SCon{'.',d},
    Equal.cong(String,String,s => s ++ SCon{'.',b},a,c,Equal.sym(String,c,a,chars_take(n,ds))),
    Equal.cong(String,String,s => c ++ SCon{'.',s},b,d,Equal.sym(String,d,b,chars_drop(n,ds))))

def padded(+ds: List<&2,U32>,+n: Nat,+m: Nat,e: {m == Nat.sub(n,String.length(F.Sh.chars(ds))) : Nat}) ->
    {F.Sh.fixed.big(True{},F.Sh.chars(ds),n) == F.Sh.chars(append(ds,zeros(m))) ++ ".0" : String}:
  +a = F.Sh.chars(ds)
  +z = F.Sh.chars(zeros(m))
  +p = a ++ F.Sh.fill(m)
  %e : {a ++ F.Sh.fill(_) ++ ".0" == F.Sh.chars(append(ds,zeros(m))) ++ ".0" : String}
  +v = F.Sh.chars(append(ds,zeros(m)))
  Equal.trans(String,a ++ F.Sh.fill(m) ++ ".0",p ++ ".0",v ++ ".0",
    Equal.sym(String,p ++ ".0",a ++ F.Sh.fill(m) ++ ".0",StringProof.append_assoc(a,F.Sh.fill(m),".0")),
    Equal.cong(String,String,s => s ++ ".0",p,v,
      Equal.trans(String,p,a ++ z,v,
        Equal.cong(String,String,s => a ++ s,F.Sh.fill(m),z,Equal.sym(String,z,F.Sh.fill(m),fill(m))),
        Equal.sym(String,v,a ++ z,concat(ds,zeros(m))))))

def valid_append(xs: List<&2,U32>,+ys: List<&2,U32>,a: Replay.digits(xs),b: Replay.digits(ys)) -> Replay.digits(append(xs,ys)):
  match xs:
    case Nil{}: b
    case Con{+d,+t}:
      (h,rest) = a
      (h,valid_append(t,ys,rest,b))

def partition_prepend(+d: U32,+n: Nat,+ds: List<&2,U32>,digit: N.lt(U32.to_nat(d),10n),
    proof: Replay.digits(take(n,ds)) & Replay.digits(drop(n,ds))) ->
    Replay.digits(d <> take(n,ds)) & Replay.digits(drop(n,ds)):
  (a,b) = proof
  ((digit,a),b)

def partition_valid(n: Nat,ds: List<&2,U32>,ok: Replay.digits(ds)) -> Replay.digits(take(n,ds)) & Replay.digits(drop(n,ds)):
  match n ds:
    case 0n _: (Unit{},ok)
    case 1n+ +p Nil{}: (Unit{},Unit{})
    case 1n+ +p Con{+d,+t}:
      (h,rest) = ok
      partition_prepend(d,p,t,h,partition_valid(p,t,rest))
