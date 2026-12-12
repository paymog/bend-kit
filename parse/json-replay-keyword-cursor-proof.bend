import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-keyword-proof.bend as Root
import ./json-keyword-context-proof.bend as Word
import ./json-string-progress-proof.bend as Progress
import ./json-token-proof.bend as Token
import ./json-replay-leaf-proof.bend as Leaf
import ./json-number-string-proof.bend as Number
import ./json-quoted-prefix-proof.bend as Quote
import ./json-hex-proof.bend as Offset
import ../json/parser-proof.bend as K
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def add_bounded(+i: U32,+k: U32,+lim: Nat,cap: N.le(lim,L.pow2(32n)),fit: N.lt(Nat.add(U32.to_nat(i),U32.to_nat(k)),lim)) ->
    {U32.to_nat(U32.add(i,k)) == Nat.add(U32.to_nat(i),U32.to_nat(k)) : Nat}:
  L.u32_add_nat(i,k,N.lt_of_lt_of_le(Nat.add(U32.to_nat(i),U32.to_nat(k)),lim,L.pow2(32n),fit,cap))

def literal_jump(+lit: K.Literal,+s: String,+i: U32,+n: Nat,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +fit: N.lt(Nat.add(U32.to_nat(i),String.length(K.literal.text(lit) ++ s)),lim)) ->
    {P.off(Token.advance(K.literal.text(lit),s,i,n)) == U32.add(i,K.literal.size(lit)) : U32}:
  +p = K.literal.text(lit)
  +k = K.literal.size(lit)
  +a = U32.to_nat(i)
  +b = String.length(p)
  +d = U32.to_nat(k)
  +pre = Number.prefix_room(p,s,i,lim,fit)
  +at = P.off(Token.advance(p,s,i,n))
  +width = Root.size(lit)
  +bound : N.lt(Nat.add(a,d),lim) = (%Equal.sym(Nat,d,b,width) : N.lt(Nat.add(a,_),lim); pre)
  +moved = Offset.advance_nat(p,s,i,n,lim,cap,(%N.add_comm(a,b) : N.lt(_,lim); pre))
  +n1 = Equal.trans(Nat,U32.to_nat(at),Nat.add(b,a),Nat.add(a,d),moved,
    Equal.trans(Nat,Nat.add(b,a),Nat.add(a,b),Nat.add(a,d),N.add_comm(b,a),Equal.cong(Nat,Nat,x => Nat.add(a,x),b,d,Equal.sym(Nat,d,b,width))))
  L.u32_to_nat_inj(at,U32.add(i,k),Equal.trans(Nat,U32.to_nat(at),Nat.add(a,d),U32.to_nat(U32.add(i,k)),n1,
    Equal.sym(Nat,U32.to_nat(U32.add(i,k)),Nat.add(a,d),add_bounded(i,k,lim,cap,bound))))

def head(+w: String,+lit: K.Literal) -> String:
  w ++ K.literal.text(lit)

def split(+w: String,+lit: K.Literal,+s: String) -> {head(w,lit) ++ s == Root.source(w,lit,s) : String}:
  Token.append_assoc(w,K.literal.text(lit),s)

def offset(+w: String,+lit: K.Literal,+s: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +fit: N.lt(Nat.add(U32.to_nat(o),String.length(head(w,lit) ++ s)),lim)) ->
    {Leaf.offset(head(w,lit),s,o) == P.off(Word.text_end(w,lit,s,o)) : U32}:
  +p = K.literal.text(lit)
  +a = head(w,lit)
  +old = a ++ s
  +raw = Root.source(w,lit,s)
  +n = String.length(old)
  +m = String.length(raw)
  +before = Token.advance(w,p ++ s,o,n)
  +actual = Word.text_at(w,lit,s,o)
  +cursor = Token.advance(a,s,o,n)
  +mid = Number.advance_from(p,s,before)
  +last = Number.advance_from(p,s,actual)
  +shift : {before == actual : P.Cur} =
    Equal.trans(P.Cur,before,Token.advance(w,p ++ s,o,m),actual,
      Equal.cong(Nat,P.Cur,x => Token.advance(w,p ++ s,o,x),n,m,Equal.cong(String,Nat,String.length,old,raw,split(w,lit,s))),
      Equal.sym(P.Cur,actual,Token.advance(w,p ++ s,o,m),Quote.cursor(w,p ++ s,o,m)))
  +norm = Equal.trans(P.Cur,Progress.consume(a,s,o),cursor,last,Quote.cursor(a,s,o,n),
    Equal.trans(P.Cur,cursor,mid,last,Number.advance_append(w,p,s,o,n),
      (%shift : {mid == Number.advance_from(p,s,_) : P.Cur}; {==})))
  +room = Number.fit_after(w,p ++ s,o,m,lim,cap,(%split(w,lit,s) : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit))
  +at_room : N.lt(Nat.add(U32.to_nat(P.off(actual)),String.length(p ++ s)),lim) =
    (%Equal.sym(P.Cur,actual,Token.advance(w,p ++ s,o,m),Quote.cursor(w,p ++ s,o,m)) : N.lt(Nat.add(U32.to_nat(P.off(_)),String.length(p ++ s)),lim); room)
  Equal.trans(U32,Leaf.offset(a,s,o),P.off(last),P.off(Word.text_end(w,lit,s,o)),
    Equal.cong(P.Cur,U32,x => P.off(x),Progress.consume(a,s,o),last,norm),
    literal_jump(lit,s,P.off(actual),P.fuel(actual),lim,cap,at_room))
