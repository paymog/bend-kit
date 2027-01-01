import Base
import ./json-recursive-budget-proof.bend as Budget
import ./json-number-string-proof.bend as StringSize
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-root-proof.bend as Root
import ./json-input-cursor-proof.bend as Input
import ../lemmas/array.bend as Tree
import ./json-valid.bend as Domain
import ../encoding/utf8-spec.bend as Utf8
import ../regex/utf8-input-proof.bend as Encode
import ../json/scan-proof.bend as Scan
import bend-mathlib@0.8.0.0/nat.bend as N

def sub(+cost: Nat,+rest: Nat,+fuel: Nat,+paid: N.le(Nat.add(cost,rest),fuel)) ->
    {fuel == Nat.add(cost,Nat.sub(fuel,cost)) : Nat} & N.le(rest,Nat.sub(fuel,cost)):
  +total = Nat.add(cost,rest)
  +sum = N.le_trans(cost,total,fuel,N.le_add_right(cost,rest),paid)
  +bound : N.le(Nat.add(rest,cost),fuel) = (%N.add_comm(cost,rest) : N.le(_,fuel); paid)
  (Equal.sym(Nat,Nat.add(cost,Nat.sub(fuel,cost)),fuel,N.add_sub_of_le(cost,fuel,sum)),
    (%N.add_sub_cancel(rest,cost) : N.le(_,Nat.sub(fuel,cost)); N.sub_le_sub_right(Nat.add(rest,cost),fuel,bound,cost)))

def text(+p: String,+s: String,+before: Nat,+after: Nat,+cost: Nat,+f: Nat,
    fits: N.le(Nat.add(before,String.length(p ++ s)),f),charge: N.le(Nat.add(cost,after),Nat.add(before,String.length(p)))) ->
    {f == Nat.add(cost,Nat.sub(f,cost)) : Nat} & N.le(Nat.add(after,String.length(s)),Nat.sub(f,cost)):
  +l = String.length(s)
  +k = String.length(p)
  +a = Nat.add(cost,after)
  +b = Nat.add(before,k)
  +length = Equal.trans(Nat,Nat.add(before,String.length(p ++ s)),Nat.add(before,Nat.add(k,l)),Nat.add(b,l),
    Equal.cong(Nat,Nat,x => Nat.add(before,x),String.length(p ++ s),Nat.add(k,l),StringSize.length_append(p,s)),
    Equal.sym(Nat,Nat.add(b,l),Nat.add(before,Nat.add(k,l)),N.add_assoc(before,k,l)))
  +wide : N.le(Nat.add(b,l),f) = (%length : N.le(_,f); fits)
  +paid = N.le_trans(Nat.add(a,l),Nat.add(b,l),f,N.add_le_add_right(a,b,l,charge),wide)
  sub(cost,Nat.add(after,l),f,(%N.add_assoc(cost,after,l) : N.le(_,f); paid))

def codes_append(a: String,+b: String) ->
    {Scan.len(Domain.codes(a ++ b)) == Nat.add(Scan.len(Domain.codes(a)),Scan.len(Domain.codes(b))) : Nat}:
  match a:
    case SNil{}: {==}
    case SCon{Chr{c},+t}:
      Equal.cong(Nat,Nat,k => 1n+k,Scan.len(Domain.codes(t ++ b)),Nat.add(Scan.len(Domain.codes(t)),Scan.len(Domain.codes(b))),codes_append(t,b))

def byte_append(+p: String,+s: String) -> {Scan.len(Wire.bytes(p ++ s)) == Nat.add(Scan.len(Wire.bytes(p)),Scan.len(Wire.bytes(s))) : Nat}:
  +a = Utf8.encode(p)
  +b = Utf8.encode(s)
  +src = Utf8.encode(p ++ s)
  %Equal.sym(String,src,a ++ b,Encode.encode.append(p,s)) :
    {Scan.len(Domain.codes(_)) == Nat.add(Scan.len(Wire.bytes(p)),Scan.len(Wire.bytes(s))) : Nat}
  codes_append(a,b)

def packed(+p: String,+s: String,+cost: Nat,+f: Nat,
    fits: N.le(Budget.budget(Scan.len(Wire.bytes(p ++ s))),f),charge: N.le(cost,Nat.mul(4n,Scan.len(Wire.bytes(p))))) ->
    {f == Nat.add(cost,Nat.sub(f,cost)) : Nat} & N.le(Budget.budget(Scan.len(Wire.bytes(s))),Nat.sub(f,cost)):
  Budget.remainders(Scan.len(Wire.bytes(p)),Scan.len(Wire.bytes(s)),cost,f,charge,(%byte_append(p,s) : N.le(Budget.budget(_),f); fits))

def index_delta(+k: Nat,+r: Nat,+i: U32,+j: U32,+n: U32,
    from: {Nat.add(Nat.add(k,r),U32.to_nat(i)) == U32.to_nat(n) : Nat},to: {Nat.add(r,U32.to_nat(j)) == U32.to_nat(n) : Nat}) ->
    {U32.to_nat(j) == Nat.add(k,U32.to_nat(i)) : Nat}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +c = Nat.add(k,a)
  +d = Nat.add(r,c)
  +total = U32.to_nat(n)
  +first = N.add_left_comm(r,k,a)
  +second = Equal.sym(Nat,Nat.add(Nat.add(k,r),a),Nat.add(k,Nat.add(r,a)),N.add_assoc(k,r,a))
  +third = Equal.trans(Nat,d,Nat.add(k,Nat.add(r,a)),Nat.add(Nat.add(k,r),a),first,second)
  +sum = Equal.trans(Nat,d,Nat.add(Nat.add(k,r),a),total,third,from)
  N.add_left_cancel(r,b,c,Equal.trans(Nat,Nat.add(r,b),total,d,to,Equal.sym(Nat,d,total,sum)))

def advance(+p: String,+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,+j: U32,
    old: Scan.Cur(Wire.bytes(p ++ s),t,n,i),next: Scan.Cur(Wire.bytes(s),t,n,j)) ->
    {U32.to_nat(j) == Nat.add(Scan.len(Wire.bytes(p)),U32.to_nat(i)) : Nat}:
  +old_len = Scan.cur.len(Wire.bytes(p ++ s),t,n,i,old)
  index_delta(Scan.len(Wire.bytes(p)),Scan.len(Wire.bytes(s)),i,j,n,
    (%byte_append(p,s) : {Nat.add(_,U32.to_nat(i)) == U32.to_nat(n) : Nat}; old_len),
    Scan.cur.len(Wire.bytes(s),t,n,j,next))

def prefix_cost(+p: String,+cost: Nat,positive: N.lt(0n,String.length(p)),small: N.le(cost,4n)) ->
    N.le(cost,Nat.mul(4n,Scan.len(Wire.bytes(p)))):
  +width = Scan.len(Wire.bytes(p))
  +b = String.length(Utf8.encode(p))
  +len = String.length(p)
  +under : N.le(len,width) = (%Equal.sym(Nat,width,b,Input.code_count(Utf8.encode(p))) : N.le(len,_); Root.char_bound(p))
  +one = N.le_trans(1n,len,width,N.succ_le_of_lt(0n,len,positive),under)
  N.le_trans(cost,4n,Nat.mul(4n,width),small,N.mul_le_mul_left(1n,width,4n,one))
