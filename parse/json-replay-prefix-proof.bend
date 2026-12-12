import Base
import ./parse.bend as P
import ./json-valid.bend as Domain
import ./json-context-cursor-proof.bend as Cur
import ./json-key-transition-proof.bend as At
import ./json-string-progress-proof.bend as Progress
import ./json-number-string-proof.bend as Number
import ./json-quoted-prefix-proof.bend as Quote
import ./json-token-proof.bend as Token
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-replay-progress-proof.bend as Ledger
import ./json-hex-proof.bend as Offset
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def out_offset(+p: String,+s: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ s)),lim)) ->
    N.lt(Nat.add(U32.to_nat(P.off(Progress.consume(p,s,o))),String.length(s)),lim):
  +n = String.length(p ++ s)
  +ctx = Token.advance(p,s,o,n)
  +j = P.off(ctx)
  +end = P.off(Progress.consume(p,s,o))
  +eq = Equal.cong(P.Cur,U32,x => P.off(x),Progress.consume(p,s,o),ctx,Quote.cursor(p,s,o,n))
  %Equal.sym(U32,end,j,eq) : N.lt(Nat.add(U32.to_nat(_),String.length(s)),lim)
  Number.fit_after(p,s,o,n,lim,cap,fit)

def at_end(+p: String,+s: String,+o: U32,+lim: Nat,+t: Tree.Tree<U32>,+n: U32,+j: U32,+cap: N.le(lim,L.pow2(32n)),
    dom: Domain.Text(p ++ s,lim),fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ s)),lim),cur: Scan.Cur(Wire.bytes(s),t,n,j)) ->
    At.SourceAt<s,P.off(Progress.consume(p,s,o)),lim,t,n,j>:
  At.SourceAt{Cur.subtext(p,s,lim,dom),out_offset(p,s,o,lim,cap,fit),cur}

def depth(+p: String,+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,+j: U32,+d: Nat,
    start: Scan.Cur(Wire.bytes(p ++ s),t,n,i),next: Scan.Cur(Wire.bytes(s),t,n,j),ok: N.le(d,U32.to_nat(i))) -> N.le(d,U32.to_nat(j)):
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +k = Scan.len(Wire.bytes(p))
  +eq = Ledger.advance(p,s,t,n,i,j,start,next)
  N.le_trans(d,a,b,ok,(%Equal.sym(Nat,b,Nat.add(k,a),eq) : N.le(a,_); N.le_add_left(a,k)))

def moves(+p: String,+s: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ s)),lim)) -> N.le(U32.to_nat(o),U32.to_nat(P.off(Progress.consume(p,s,o)))):
  +n = String.length(p ++ s)
  +a = U32.to_nat(o)
  +k = String.length(p)
  +pre = Number.prefix_room(p,s,o,lim,fit)
  +add : N.lt(Nat.add(k,a),lim) = (%N.add_comm(a,k) : N.lt(_,lim); pre)
  +c = Progress.consume(p,s,o)
  +d = Token.advance(p,s,o,n)
  %Equal.sym(P.Cur,c,d,Quote.cursor(p,s,o,n)) : N.le(a,U32.to_nat(P.off(_)))
  %Equal.sym(Nat,U32.to_nat(P.off(d)),Nat.add(k,a),Offset.advance_nat(p,s,o,n,lim,cap,add)) : N.le(a,_)
  N.le_add_left(a,k)
