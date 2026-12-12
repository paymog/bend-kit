import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-container-proof.bend as Cur
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-string-progress-proof.bend as Progress
import ./json-number-string-proof.bend as Bound
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-whitespace-proof.bend as Space
import ./json-key-reject-agreement-proof.bend as Key
import ./json-key-transition-proof.bend as Entry
import ./json-array-next-agreement-proof.bend as Arr
import ./json-packed-container-space-proof.bend as White
import ../encoding/utf8-spec.bend as Utf8
import ../regex/utf8-input-proof.bend as Encode
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def subtext(+p: String,+s: String,+lim: Nat,proof: Domain.Text(p ++ s,lim)) -> Domain.Text(s,lim):
  (valid,size) = proof
  +a = Utf8.encode(p)
  +b = Utf8.encode(s)
  +one = String.length(a)
  +two = String.length(b)
  +whole = Nat.add(one,two)
  +length = Equal.trans(Nat,String.length(Utf8.encode(p ++ s)),String.length(a ++ b),whole,
    Equal.cong(String,Nat,String.length,Utf8.encode(p ++ s),a ++ b,Encode.encode.append(p,s)),Bound.length_append(a,b))
  +bound : N.lt(Nat.add(whole,3n),lim) = (%length : N.lt(Nat.add(_,3n),lim); size)
  (Suffix.valid_tail(p,s,valid),N.lt_of_le_of_lt(Nat.add(two,3n),Nat.add(whole,3n),lim,
    N.add_le_add_right(two,whole,3n,N.le_add_left(two,one)),bound))

def str_end(+p: String,+c: U32,+r: String,+o: U32) -> P.Cur:
  Cur.after(r,Progress.consume(p,SCon{Chr{c},r},o))

def str_rest(+p: String,+c: U32,+r: String,+o: U32) ->
    {str_end(p,c,r,o) == P.Cur{r,P.off(str_end(p,c,r,o)),String.length(r)} : P.Cur}:
  +d = Progress.consume(p,SCon{Chr{c},r},o)
  +n = P.fuel(d)
  +i = P.off(d)
  Equal.cong(Nat,P.Cur,x => P.Cur{r,U32.add(i,1),P.dec(x)},n,1n+String.length(r),Progress.remaining(p,SCon{Chr{c},r},o))

def str_bound(+p: String,+c: U32,+r: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    old: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ SCon{Chr{c},r})),lim)) -> N.lt(Nat.add(U32.to_nat(P.off(str_end(p,c,r,o))),String.length(r)),lim):
  +s : String = SCon{Chr{c},r}
  +n = String.length(p ++ s)
  +d = Progress.consume(p,s,o)
  Bound.tail_room(P.off(d),String.length(r),lim,cap,Bound.fit_after(p,s,o,n,lim,cap,old))

def byte_lit(+c: U32,+s: String,small: {U32.is_lt(c,128) == True{} : Bool}) ->
    {Wire.bytes(SCon{Chr{c},s}) == c <> Wire.bytes(s) : List<&2,U32>}:
  %Equal.sym(Bool,U32.is_lt(c,128),True{},small) : {Domain.codes(Utf8.point(_,c,Utf8.encode(s))) == c <> Wire.bytes(s) : List<&2,U32>}
  {==}

def step(+p: String,+c: U32,+s: String,+o: U32,+lim: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    cap: N.le(lim,L.pow2(32n)),white: Scan.Oks(~J.is_ws,Domain.codes(p)),ascii: {U32.is_lt(c,128) == True{} : Bool},
    input: Entry.SourceAt<p ++ SCon{Chr{c},s},o,lim,t,n,i>) ->
    Entry.SourceAt<s,P.off(str_end(p,c,s,o)),lim,t,n,U32.add(White.after(Domain.codes(p),i),1)>:
  Entry.SourceAt{dom,fit,cur} = input
  +tail = Wire.bytes(s)
  +p0 = Domain.codes(p)
  +r : String = SCon{Chr{c},s}
  +at = Key.ready(p,r,t,n,i,Space.chars_ok(p,white),cur)
  +cursor : Scan.Cur(List.append(&2,U32,p0,c <> tail),t,n,i) = (%byte_lit(c,s,ascii) : Scan.Cur(List.append(&2,U32,p0,_),t,n,i); at)
  Entry.SourceAt{subtext(SCon{Chr{c},SNil{}},s,lim,subtext(p,r,lim,dom)),str_bound(p,c,s,o,lim,cap,fit),Arr.next_cursor(p0,c,tail,t,n,i,cursor)}
