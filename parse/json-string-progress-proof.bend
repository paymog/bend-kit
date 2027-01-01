import Base
import ./parse.bend as P
import ./json-token-proof.bend as Token
import ./json-quoted-prefix-proof.bend as Quote
import ./json-container-proof.bend as Cur
import ./json-number-string-proof.bend as Text
import ./json-hex-proof.bend as Offset
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def consume(+p: String,+s: String,+o: U32) -> P.Cur:
  Cur.at(p,s,o,String.length(p ++ s))

def remaining(+p: String,+s: String,+o: U32) -> {P.fuel(consume(p,s,o)) == String.length(s) : Nat}:
  %Equal.sym(P.Cur,consume(p,s,o),Token.advance(p,s,o,String.length(p ++ s)),Quote.cursor(p,s,o,String.length(p ++ s))) :
    {P.fuel(_) == String.length(s) : Nat}
  Quote.remaining(p,s,o)

def increased(a: Nat,+x: Nat,+positive: N.lt(0n,a)) -> N.lt(x,Nat.add(a,x)):
  match a:
    case 0n: Empty.absurd(N.lt(x,x),N.lt_zero(0n)(positive))
    case 1n+ +k: N.lt_of_lt_of_le(x,1n+x,1n+Nat.add(k,x),N.lt_succ_self(x),N.succ_le_succ(x,Nat.add(k,x),N.le_add_left(x,k)))

def shorter(+p: String,+s: String,positive: N.lt(0n,String.length(p))) -> N.lt(String.length(s),String.length(p ++ s)):
  %Equal.sym(Nat,String.length(p ++ s),Nat.add(String.length(p),String.length(s)),Text.length_append(p,s)) : N.lt(String.length(s),_)
  increased(String.length(p),String.length(s),positive)

def advance(+p: String,+s: String,+o: U32,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ s)),lim),positive: N.lt(0n,String.length(p))) ->
    {U32.is_lt(o,P.off(consume(p,s,o))) == True{} : Bool}:
  +a = String.length(p)
  +b = U32.to_nat(o)
  +n = String.length(p ++ s)
  +c = consume(p,s,o)
  +j = P.off(c)
  +small = Text.prefix_room(p,s,o,lim,fit)
  +fit_at : N.lt(Nat.add(a,b),lim) = (%N.add_comm(b,a) : N.lt(_,lim); small)
  +eq = Quote.cursor(p,s,o,n)
  +moved = Offset.advance_nat(p,s,o,n,lim,cap,fit_at)
  %Equal.sym(Bool,U32.is_lt(o,j),Nat.is_lt(b,U32.to_nat(j)),L.u32_is_lt_nat(o,j)) : {_ == True{} : Bool}
  %Equal.sym(P.Cur,c,Token.advance(p,s,o,n),eq) : {Nat.is_lt(b,U32.to_nat(P.off(_))) == True{} : Bool}
  %Equal.sym(Nat,U32.to_nat(P.off(Token.advance(p,s,o,n))),Nat.add(a,b),moved) : {Nat.is_lt(b,_) == True{} : Bool}
  increased(a,b,positive)

def last(p: String,+h: U32,+s: String,+o: U32,+n: Nat) ->
    {Cur.after(s,Cur.at(p,SCon{Chr{h},s},o,n)) == Cur.at(p ++ SCon{Chr{h},SNil{}},s,o,n) : P.Cur}:
  match p:
    case SNil{}: {==}
    case SCon{c,t}: last(t,h,s,U32.add(o,1),P.dec(n))

def through(+p: String,+h: U32,+s: String,+o: U32) ->
    {Cur.after(s,Cur.at(p,SCon{Chr{h},s},o,String.length(p ++ SCon{Chr{h},s}))) == consume(p ++ SCon{Chr{h},SNil{}},s,o) : P.Cur}:
  +single : String = SCon{Chr{h},SNil{}}
  +n = String.length(p ++ SCon{Chr{h},s})
  +k = String.length((p ++ single) ++ s)
  Equal.trans(P.Cur,Cur.after(s,Cur.at(p,SCon{Chr{h},s},o,n)),Cur.at(p ++ single,s,o,n),consume(p ++ single,s,o),
    last(p,h,s,o,n),Equal.cong(Nat,P.Cur,x => Cur.at(p ++ single,s,o,x),n,k,
      Equal.cong(String,Nat,String.length,p ++ SCon{Chr{h},s},(p ++ single) ++ s,Equal.sym(String,(p ++ single) ++ s,p ++ SCon{Chr{h},s},Token.append_assoc(p,single,s)))))
