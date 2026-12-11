import Base
import ./text-ascii-proof.bend as Ascii
import ./div-scale-proof.bend as Scale
import ./add-limbs-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

def joined(+s: String,+n: Nat) -> {String.take(s,n) ++ String.drop(s,n) == s : String}:
  match s n:
    case SNil{} k: {==}
    case SCon{c,t} 0n: {==}
    case SCon{+c,+t} 1n+ +k:
      Equal.cong(String,String,u => SCon{c,u},String.take(t,k) ++ String.drop(t,k),t,joined(t,k))

def take.all(+s: String,+n: Nat,d: Ascii.All(s)) -> Ascii.All(String.take(s,n)):
  match s n:
    case SNil{} k: Unit{}
    case SCon{c,t} 0n: Unit{}
    case SCon{Chr{c},+t} 1n+k:
      (hd,dt) = d
      (hd,take.all(t,k,dt))

def drop.all(+s: String,+n: Nat,d: Ascii.All(s)) -> Ascii.All(String.drop(s,n)):
  match s n:
    case SNil{} k: Unit{}
    case SCon{c,t} 0n: d
    case SCon{Chr{c},+t} 1n+k:
      (_,dt) = d
      drop.all(t,k,dt)

def length.drop(+s: String,+n: Nat) -> {String.length(String.drop(s,n)) == Nat.sub(String.length(s),n) : Nat}:
  match s n:
    case SNil{} +k: Equal.sym(Nat,Nat.sub(0n,k),0n,N.zero_sub(k))
    case SCon{h,+t} 0n: Equal.sym(Nat,Nat.sub(1n+String.length(t),0n),1n+String.length(t),N.sub_zero(1n+String.length(t)))
    case SCon{h,t} 1n+k: length.drop(t,k)

def length.append(+a: String,+b: String) -> {String.length(a ++ b) == Nat.add(String.length(a),String.length(b)) : Nat}:
  match a:
    case SNil{}: {==}
    case SCon{h,+t}:
      Equal.cong(Nat,Nat,n => 1n+n,String.length(t ++ b),Nat.add(String.length(t),String.length(b)),length.append(t,b))

def zeros.length(n: Nat) -> {String.length(String.repeat("0",n)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      Equal.cong(Nat,Nat,k => 1n+k,String.length(String.repeat("0",p)),p,zeros.length(p))

def zeros.all(n: Nat) -> Ascii.All(String.repeat("0",n)):
  match n:
    case 0n: Unit{}
    case 1n+p: (Ascii.Digit{0,{==},{==}},zeros.all(p))

def pad.nz(+s: String,+n: Nat) -> String:
  String.repeat("0",Nat.sub(1n+n,String.length(s))) ++ s

def padded.enough.case(left: Bool,+n: Nat,+a: Nat,e: {Nat.is_le(n,a) == left : Bool}) -> N.le(a,Nat.add(Nat.sub(a,n),n)):
  match left:
    case True{}:
      %Equal.sym(Nat,Nat.add(Nat.sub(a,n),n),a,N.sub_add_cancel(a,n,e)) : N.le(a,_)
      N.le_refl(a)
    case False{}:
      N.le_trans(a,n,Nat.add(Nat.sub(a,n),n),N.le_of_lt(a,n,N.lt_of_not_le(n,a,e)),N.le_add_left(n,Nat.sub(a,n)))

def pad.length(+s: String,+n: Nat) -> N.le(1n+n,String.length(pad.nz(s,n))):
  +m = String.length(s)
  +x : Nat = 1n+n
  +k = Nat.sub(x,m)
  +rep = String.repeat("0",k)
  +len = String.length(pad.nz(s,n))
  +e = Equal.trans(Nat,len,Nat.add(String.length(rep),m),Nat.add(k,m),length.append(rep,s),
    Equal.cong(Nat,Nat,v => Nat.add(v,m),String.length(rep),k,zeros.length(k)))
  %Equal.sym(Nat,len,Nat.add(k,m),e) : N.le(x,_)
  padded.enough.case(Nat.is_le(m,x),m,x,{==})

def nonempty.take(+s: String,+i: Nat,h: N.lt(0n,i),hs: N.lt(0n,String.length(s))) -> Ascii.Nonempty(String.take(s,i)):
  match s i:
    case SNil{} k: Empty.absurd(Ascii.Nonempty(String.take(SNil{},k)),N.lt_zero(0n)(hs))
    case SCon{c,t} 0n: Empty.absurd(Ascii.Nonempty(SNil{}),N.lt_zero(0n)(h))
    case SCon{c,t} 1n+k: Unit{}

type Cut<-s: String,-scale: Nat,-i: Nat> is Data:
  Cut{joined: {String.take(s,i) ++ String.drop(s,i) == s : String},
    whole: Ascii.Nonempty(String.take(s,i)), fraction: {String.length(String.drop(s,i)) == scale : Nat},
    whole_digits: Ascii.All(String.take(s,i)), fraction_digits: Ascii.All(String.drop(s,i))}

def cut(+s: String,+k: Nat,+h: N.le(1n+k,String.length(s)),+d: Ascii.All(s)) -> Cut<s,k,Nat.sub(String.length(s),k)>:
  +n = String.length(s)
  +i = Nat.sub(n,k)
  +lt = N.lt_of_succ_le(k,n,h)
  +pos = N.lt_of_le_of_lt(0n,k,n,N.zero_le(k),lt)
  +right = Equal.trans(Nat,String.length(String.drop(s,i)),Nat.sub(n,i),k,length.drop(s,i),N.sub_sub_self(n,k,N.le_of_lt(k,n,lt)))
  Cut{joined(s,i),nonempty.take(s,i,N.sub_pos_of_lt(k,n,lt),pos),right,take.all(s,i,d),drop.all(s,i,d)}

def padded(+s: String,+scale: Nat,d: Ascii.All(s)) -> Cut<pad.nz(s,scale),scale,Nat.sub(String.length(pad.nz(s,scale)),scale)>:
  +i = Nat.sub(1n+scale,String.length(s))
  +rep = String.repeat("0",i)
  cut(rep ++ s,scale,pad.length(s,scale),Ascii.append(rep,s,zeros.all(i),d))
