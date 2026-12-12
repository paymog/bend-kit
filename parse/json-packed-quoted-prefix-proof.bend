import Base
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-number-document-proof.bend as Root
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-escape-grammar-proof.bend as Grammar
import ../json/scan-proof.bend as Scan
import ../json/hub/value-lead-proof.bend as Lead
import ../json/number-scan-proof.bend as Config
import ../json/size-proof.bend as Size
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def flex(rs: List<&2,Trace.Run>,+f: Nat,+extra: Nat) ->
    {Trace.fuel(rs,Nat.add(f,extra)) == Nat.add(Trace.fuel(rs,f),extra) : Nat}:
  match rs:
    case Nil{}: {==}
    case Con{h,+t}: Equal.cong(Nat,Nat,x => 1n+x,Trace.fuel(t,Nat.add(f,extra)),Nat.add(Trace.fuel(t,f),extra),flex(t,f,extra))

def needed(+rs: List<&2,Trace.Run>) -> Nat:
  1n+Trace.fuel(rs,3n)

def reserve(+rs: List<&2,Trace.Run>,+n: U32) -> Nat:
  Nat.sub(Space.fuel(n),needed(rs))

def fits(+f: Nat,+len: Nat,+n: U32,room: N.le(f,Nat.add(3n,len)),total: N.le(1n+len,U32.to_nat(n))) ->
    N.le(1n+f,Space.fuel(n)):
  +m = U32.to_nat(n)
  +b = Nat.mul(m,4n)
  +first : N.le(1n+f,Nat.add(3n,1n+len)) =
    (%Equal.sym(Nat,Nat.add(3n,1n+len),1n+Nat.add(3n,len),N.add_succ(3n,len)) : N.le(1n+f,_); room)
  +middle = N.add_le_add_left(1n+len,m,3n,total)
  +last : N.le(Nat.add(3n,m),Nat.add(b,3n)) = (%N.add_comm(m,3n) : N.le(_,Nat.add(b,3n)); N.add_le_add_right(m,b,3n,Size.mul4.ge(m)))
  N.le_trans(1n+f,Nat.add(3n,1n+len),Space.fuel(n),first,
    N.le_trans(Nat.add(3n,1n+len),Nat.add(3n,m),Space.fuel(n),middle,
      N.le_trans(Nat.add(3n,m),Nat.add(b,3n),Space.fuel(n),last,N.add_le_add_left(3n,4n,b,{==}))))

def budget_at(+rs: List<&2,Trace.Run>,+g: Nat,room: N.le(needed(rs),g)) ->
    {g == 1n+Trace.fuel(rs,3n+Nat.sub(g,needed(rs))) : Nat}:
  +d = needed(rs)
  +e = Nat.sub(g,d)
  +r : Nat = 1n+Trace.fuel(rs,3n+e)
  +a : {Nat.add(d,e) == g : Nat} = N.add_sub_of_le(d,g,room)
  +b : {r == Nat.add(d,e) : Nat} =
    Equal.cong(Nat,Nat,x => 1n+x,Trace.fuel(rs,3n+e),Nat.add(Trace.fuel(rs,3n),e),flex(rs,3n,e))
  Equal.trans(Nat,g,Nat.add(d,e),r,Equal.sym(Nat,Nat.add(d,e),g,a),Equal.sym(Nat,r,Nat.add(d,e),b))

def budget(+rs: List<&2,Trace.Run>,+n: U32,room: N.le(needed(rs),Space.fuel(n))) ->
    {Space.fuel(n) == 1n+Trace.fuel(rs,3n+reserve(rs,n)) : Nat}:
  budget_at(rs,Space.fuel(n),room)

def value(+xs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>) -> Ref.Val:
  Ref.Str{Ref.w.done(Trace.append(Grammar.runs(xs),plain,Ref.w.new()))}

def drive(+w: List<&2,U32>,+xs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,+tail: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,
    +f: Nat,+g: Nat,+start_at: U32,-stack: List<&1,Ref.Open>,+depth: U32,+enough: N.le(U32.to_nat(n),g),white: Scan.Oks(~Ref.is_ws,w),
    +cur: Scan.Cur(List.append(&2,U32,w,34 <> Trace.wire(Grammar.runs(xs),plain,tail)),t,n,start_at),good: Grammar.valid(xs,plain,tail)) ->
    {Space.run(1n+Trace.fuel(Grammar.runs(xs),f),g,t,n,Ref.BValue{start_at,stack},depth) ==
      Space.run(f,g,t,n,Ref.BAfter{value(xs,plain),Trace.advance(Grammar.runs(xs),plain,U32.add(Offset.advance(Scan.len(w),start_at),1)),stack},depth) : Maybe<&1,Ref.Val>}:
  +rs = Grammar.runs(xs)
  +wire = Trace.wire(rs,plain,tail)
  +h = Trace.fuel(rs,f)
  +i = Offset.advance(Scan.len(w),start_at)
  +j = U32.add(i,1)
  +k = Trace.advance(rs,plain,j)
  +lead = Suffix.cursor_after(w,34 <> wire,t,n,start_at,cur)
  +inside = Scan.cur.next(34,wire,t,n,i,lead)
  +size = Scan.cur.len(34 <> wire,t,n,i,lead)
  -init = Ref.w.new()
  -start = Space.run(1n+h,g,t,n,Ref.BValue{start_at,stack},depth)
  -mid = Space.run(1n+h,g,t,n,Ref.BValue{i,stack},depth)
  -begin = Space.run(h,g,t,n,Ref.BEsc{j,init,False{},stack},depth)
  -done = Space.run(f,g,t,n,Ref.BAfter{value(xs,plain),k,stack},depth)
  +lead_eq : {start == mid : Maybe<&1,Ref.Val>} = Space.packed_value(w,34 <> wire,t,n,g,h,start_at,i,stack,depth,cur,white,
    Suffix.run_room(w,34 <> wire,t,n,start_at,g,cur,enough),{==},size)
  +open_eq : {mid == begin : Maybe<&1,Ref.Val>} = Lead.value.step(Config.Loose{},h,g,t,n,i,34 <> wire,stack,depth,Ref.BEsc{j,init,False{},stack},lead,{==},{==})
  +body_eq : {begin == done : Maybe<&1,Ref.Val>} = Grammar.body(xs,plain,tail,t,n,g,j,init,False{},stack,depth,f,enough,inside,good)
  Equal.trans(Maybe<&1,Ref.Val>,start,mid,done,lead_eq,Equal.trans(Maybe<&1,Ref.Val>,mid,begin,done,open_eq,body_eq))

def replay(+w: List<&2,U32>,+xs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,+tail: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,
    white: Scan.Oks(~Ref.is_ws,w),+cur: Scan.Cur(List.append(&2,U32,w,34 <> Trace.wire(Grammar.runs(xs),plain,tail)),t,n,0),
    good: Grammar.valid(xs,plain,tail)) ->
    {Ref.parse.bytes(Bytes.Bytes{n,Tree.reify(U32,t)}) ==
      Space.run(3n+reserve(Grammar.runs(xs),n),Space.fuel(n),t,n,Ref.BAfter{value(xs,plain),Trace.advance(Grammar.runs(xs),plain,U32.add(Offset.advance(Scan.len(w),0),1)),Nil{}},0) : Maybe<&1,Ref.Val>}:
  +rs = Grammar.runs(xs)
  +wire = Trace.wire(rs,plain,tail)
  +g = Space.fuel(n)
  +f : Nat = 3n+reserve(rs,n)
  +h = Trace.fuel(rs,f)
  +i = Offset.advance(Scan.len(w),0)
  +k = Trace.advance(rs,plain,U32.add(i,1))
  +m = U32.to_nat(n)
  +lead = Suffix.cursor_after(w,34 <> wire,t,n,0,cur)
  +size = Scan.cur.len(34 <> wire,t,n,i,lead)
  +room : N.le(1n+Scan.len(wire),m) = (%size : N.le(1n+Scan.len(wire),_); N.le_add_right(1n+Scan.len(wire),U32.to_nat(i)))
  -done = Space.run(f,g,t,n,Ref.BAfter{value(xs,plain),k,Nil{}},0)
  +bf : {g == 1n+h : Nat} = budget(rs,n,fits(Trace.fuel(rs,3n),Scan.len(wire),n,Trace.fuel_room(rs,plain,tail,3n),room))
  Root.production(1n+h,t,n,done,bf,drive(w,xs,plain,tail,t,n,f,g,0,Nil{},0,Space.enough(m),white,cur,good))
