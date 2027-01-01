import Base
import ./parse.bend as P
import ./json-context-cursor-proof.bend as Cur
import ./json-string-progress-proof.bend as Progress
import ./json-number-string-proof.bend as Length
import ./json-token-proof.bend as Token
import ./json-replay-progress-proof.bend as Ledger
import ./json-replay-depth-proof.bend as Depth
import ./json-recursive-budget-proof.bend as Budget
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def head(+p: String,+c: U32) -> String:
  p ++ SCon{Chr{c},SNil{}}

def source(+p: String,+c: U32,+s: String) -> String:
  p ++ SCon{Chr{c},s}

def shape(+p: String,+c: U32,+s: String) -> {head(p,c) ++ s == source(p,c,s) : String}:
  Token.append_assoc(p,SCon{Chr{c},SNil{}},s)

def filled(+p: String,+c: U32) -> N.le(1n,String.length(head(p,c))):
  +k = String.length(p)
  %Equal.sym(Nat,String.length(head(p,c)),Nat.add(k,1n),Length.length_append(p,SCon{Chr{c},SNil{}})) : N.le(1n,_)
  N.le_add_left(1n,k)

def positive(+p: String,+c: U32) -> N.lt(0n,String.length(head(p,c))):
  N.lt_of_succ_le(0n,String.length(head(p,c)),filled(p,c))

def shorter(+p: String,+c: U32,+s: String) -> N.lt(String.length(s),String.length(source(p,c,s))):
  %shape(p,c,s) : N.lt(String.length(s),String.length(_))
  Progress.shorter(head(p,c),s,positive(p,c))

def moves(+p: String,+c: U32,+s: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(source(p,c,s))),lim)) -> {U32.is_lt(o,P.off(Cur.str_end(p,c,s,o))) == True{} : Bool}:
  +end = Cur.str_end(p,c,s,o)
  +next = Progress.consume(head(p,c),s,o)
  %Equal.sym(P.Cur,end,next,Progress.through(p,c,s,o)) : {U32.is_lt(o,P.off(_)) == True{} : Bool}
  Progress.advance(head(p,c),s,o,lim,cap,(%Equal.sym(String,head(p,c) ++ s,source(p,c,s),shape(p,c,s)) : N.lt(Nat.add(U32.to_nat(o),String.length(_)),lim); fit),positive(p,c))

def text_room(+p: String,+c: U32,+s: String,+before: Nat,+after: Nat,+cost: Nat,+f: Nat,
    fits: N.le(Nat.add(before,String.length(source(p,c,s))),f),charge: N.le(Nat.add(cost,after),Nat.add(before,1n))) ->
    {f == Nat.add(cost,Nat.sub(f,cost)) : Nat} & N.le(Nat.add(after,String.length(s)),Nat.sub(f,cost)):
  +k = String.length(head(p,c))
  Ledger.text(head(p,c),s,before,after,cost,f,
    (%Equal.sym(String,head(p,c) ++ s,source(p,c,s),shape(p,c,s)) : N.le(Nat.add(before,String.length(_)),f); fits),
    N.le_trans(Nat.add(cost,after),Nat.add(before,1n),Nat.add(before,k),charge,N.add_le_add_left(1n,k,before,filled(p,c))))

def packed_room(+p: String,+c: U32,+s: String,+cost: Nat,+f: Nat,
    fits: N.le(Budget.budget(Scan.len(Wire.bytes(source(p,c,s)))),f),charge: N.le(cost,4n)) ->
    {f == Nat.add(cost,Nat.sub(f,cost)) : Nat} & N.le(Budget.budget(Scan.len(Wire.bytes(s))),Nat.sub(f,cost)):
  Ledger.packed(head(p,c),s,cost,f,
    (%Equal.sym(String,head(p,c) ++ s,source(p,c,s),shape(p,c,s)) : N.le(Budget.budget(Scan.len(Wire.bytes(_))),f); fits),
    Ledger.prefix_cost(head(p,c),cost,positive(p,c),charge))

def depth_room(+p: String,+c: U32,+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,+j: U32,+d: Nat,
    start: Scan.Cur(Wire.bytes(source(p,c,s)),t,n,i),next: Scan.Cur(Wire.bytes(s),t,n,j),ok: N.le(d,U32.to_nat(i))) -> N.le(d,U32.to_nat(j)):
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +k = Scan.len(Wire.bytes(head(p,c)))
  +eq = Ledger.advance(head(p,c),s,t,n,i,j,(%Equal.sym(String,head(p,c) ++ s,source(p,c,s),shape(p,c,s)) : Scan.Cur(Wire.bytes(_),t,n,i); start),next)
  N.le_trans(d,a,b,ok,(%Equal.sym(Nat,b,Nat.add(k,a),eq) : N.le(a,_); N.le_add_left(a,k)))

def push_room(+p: String,+c: U32,+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,+j: U32,+d: Nat,
    start: Scan.Cur(Wire.bytes(source(p,c,s)),t,n,i),next: Scan.Cur(Wire.bytes(s),t,n,j),ok: N.le(d,U32.to_nat(i))) ->
    N.le(1n+d,U32.to_nat(j)):
  Depth.bumped(head(p,c),s,t,n,i,j,
    d,(%Equal.sym(String,head(p,c) ++ s,source(p,c,s),shape(p,c,s)) : Scan.Cur(Wire.bytes(_),t,n,i); start),next,ok,filled(p,c))
