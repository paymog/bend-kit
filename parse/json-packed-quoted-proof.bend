import Base
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./json-packed-string-proof.bend as Packed
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-escape-grammar-proof.bend as Grammar
import ../json/scan-proof.bend as Scan
import ../json/number-scan-proof.bend as Config
import ../json/hub/value-lead-proof.bend as Lead
import ../json/hub/roundtrip-proof.bend as Fuel
import ../json/size-proof.bend as Size
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N

def start_fuel(+n: U32) -> Nat:
  Nat.add(Nat.mul(U32.to_nat(n),4n),4n)

def parsed(+xs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>) -> Maybe<&1,Ref.Val>:
  Some{Ref.Str{Ref.w.done(Trace.append(Grammar.runs(xs),plain,Ref.w.new()))}}

def enough(+len: Nat,+n: U32,+steps: Nat,local: N.le(steps,Nat.add(3n,len)),total: {1n+len == U32.to_nat(n) : Nat}) ->
    N.le(1n+steps,start_fuel(n)):
  +needed = Nat.add(3n,U32.to_nat(n))
  +bound : N.le(1n+steps,needed) = (
    %total : N.le(1n+steps,Nat.add(3n,_))
    %Equal.sym(Nat,Nat.add(3n,1n+len),1n+Nat.add(3n,len),N.add_succ(3n,len)) : N.le(1n+steps,_)
    N.succ_le_succ(steps,Nat.add(3n,len),local))
  +m = U32.to_nat(n)
  +more = Nat.mul(m,4n)
  +pad : N.le(needed,Nat.add(more,3n)) = (
    %N.add_comm(m,3n) : N.le(_,Nat.add(more,3n))
    N.add_le_add_right(m,more,3n,Size.mul4.ge(m)))
  N.le_trans(1n+steps,needed,start_fuel(n),bound,
    N.le_trans(needed,Nat.add(more,3n),start_fuel(n),pad,N.add_le_add_left(3n,4n,more,{==})))

def quoted(+xs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,
    +cur: Scan.Cur(34 <> Trace.wire(Grammar.runs(xs),plain,Nil{}),t,n,0),good: Grammar.valid(xs,plain,Nil{})) ->
    {Ref.parse.bytes(Bytes.Bytes{n,Tree.reify(U32,t)}) == parsed(xs,plain) : Maybe<&1,Ref.Val>}:
  +rs = Grammar.runs(xs)
  +s = Trace.wire(rs,plain,Nil{})
  +g = start_fuel(n)
  +f = Trace.fuel(rs,3n)
  +small : Nat = 1n+f
  -acc = Ref.w.new()
  -v : Ref.Val = Ref.Str{Ref.w.done(Trace.append(rs,plain,acc))}
  +begin = Scan.cur.next(34,s,t,n,0,cur)
  +j = Trace.advance(rs,plain,1)
  +end = Trace.finish_cursor(rs,plain,Nil{},t,n,1,begin)
  +m = U32.to_nat(n)
  +cap = N.le_trans(m,Nat.mul(m,4n),g,Size.mul4.ge(m),N.le_add_right(Nat.mul(m,4n),4n))
  +opened = Lead.value.step(Config.Loose{},f,g,t,n,0,34 <> s,Nil{},0,Ref.BEsc{1,acc,False{},Nil{}},cur,{==},{==})
  +read = Grammar.body(xs,plain,Nil{},t,n,g,1,acc,False{},Nil{},0,3n,cap,begin,good)
  +done = Lead.end.step(Config.Loose{},0n,g,t,n,j,v,0,Scan.cur.len(Nil{},t,n,j,end))
  +got : {Packed.R(small,g,t,n,Ref.BValue{0,Nil{}},0) == Some{v} : Maybe<&1,Ref.Val>} =
    Equal.trans(Maybe<&1,Ref.Val>,Packed.R(small,g,t,n,Ref.BValue{0,Nil{}},0),Packed.R(f,g,t,n,Ref.BEsc{1,acc,False{},Nil{}},0),Some{v},opened,
      Equal.trans(Maybe<&1,Ref.Val>,Packed.R(f,g,t,n,Ref.BEsc{1,acc,False{},Nil{}},0),Packed.R(3n,g,t,n,Ref.BAfter{v,j,Nil{}},0),Some{v},read,done))
  +total : {1n+Scan.len(s) == m : Nat} = (
    %N.add_zero(1n+Scan.len(s)) : {_ == m : Nat}
    Scan.cur.len(34 <> s,t,n,0,cur))
  +fit = enough(Scan.len(s),n,f,Trace.fuel_room(rs,plain,Nil{},3n),total)
  %N.add_sub_of_le(small,g,fit) : {Packed.R(_,g,t,n,Ref.BValue{0,Nil{}},0) == Some{v} : Maybe<&1,Ref.Val>}
  Fuel.mono(small,Nat.sub(g,small),g,(Tree.reify(U32,t),Ref.BValue{0,Nil{}},0),n,False{},n,v,got)
