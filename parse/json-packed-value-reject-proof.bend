import Base
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-packed-container-space-proof.bend as White
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-byte-bound-proof.bend as Bound
import ./json-byte-dispatch-proof.bend as Word
import ./json-packed-value-dispatch-proof.bend as Dispatch
import ./json-number-packed-miss-proof.bend as Miss
import ../json/hub/value-lead-proof.bend as Lead
import ../json/hub/scan-proof.bend as Read
import ../json/number-scan-proof.bend as Config
import ../json/value-model.bend as Model
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def unknown(+c: U32,minus: {U32.is_eq(c,45) == False{} : Bool},+digit: {Ref.digit(c) == False{} : Bool}) -> {Ref.num.trans(0,c) == 99 : U32}:
  %Equal.sym(Bool,U32.is_eq(c,45),False{},minus) : {Bool.pick(U32,_,1,Bool.pick(U32,U32.is_eq(c,48),2,Bool.pick(U32,Ref.digit(c),3,99))) == 99 : U32}
  %Equal.sym(Bool,U32.is_eq(c,48),False{},Miss.not_zero(U32.is_eq(c,48),c,{==},digit)) : {Bool.pick(U32,_,2,Bool.pick(U32,Ref.digit(c),3,99)) == 99 : U32}
  %Equal.sym(Bool,Ref.digit(c),False{},digit) : {Bool.pick(U32,_,3,99) == 99 : U32}
  {==}

def after_number(f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    +xs: List<&2,U32>,cur: Scan.Cur(xs,t,n,i),minus: {U32.is_eq(Scan.first(xs),45) == False{} : Bool},digit: {Ref.digit(Scan.first(xs)) == False{} : Bool}) ->
    {Space.run(f,g,t,n,Ref.BNum{i,i,0,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  match f:
    case 0n: {==}
    case 1n+ +left:
      +c = Scan.first(xs)
      -a = Tree.reify(U32,t)
      %Equal.sym(Array<U32> & U32 & U32,Ref.pos(a,n,i),(a,i,c),Read.pos.first(xs,t,n,i,cur)) :
        {Ref.runb(left,g,Ref.level.r(d,Ref.num.r(i,0,stack,_)),n,False{},n) == None{} : Maybe<&1,Ref.Val>}
      %Equal.sym(U32,Ref.num.trans(0,c),99,unknown(c,minus,digit)) :
        {Ref.runb(left,g,Ref.level.r(d,Ref.num.b.if(U32.is_eq(_,99),a,i,i,0,_,stack)),n,False{},n) == None{} : Maybe<&1,Ref.Val>}
      Space.packed_fail(left,g,t,n,d)

def at_lead(+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,+cur: Scan.Cur(xs,t,n,i),
    +stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},others: Dispatch.NonValue<Scan.first(xs)>,octets: Model.octets(xs),
    minus: {U32.is_eq(Scan.first(xs),45) == False{} : Bool},digit: {Ref.digit(Scan.first(xs)) == False{} : Bool}) ->
    {Space.run(1n+f,g,t,n,Ref.BValue{i,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  +c = Scan.first(xs)
  -q : Ref.Sb = Ref.BNum{i,i,0,stack}
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+f,g,t,n,Ref.BValue{i,stack},d),Space.run(f,g,t,n,q,d),None{},
    Lead.value.step(Config.Loose{},f,g,t,n,i,xs,stack,d,q,cur,stop,Dispatch.route(c,t,n,i,stack,stop,others,Word.byte(c,Bound.head(xs,octets)))),
    after_number(f,g,t,n,i,d,stack,xs,cur,minus,digit))

def reject(+p: List<&2,U32>,+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),white: Scan.Oks(~Ref.is_ws,p),room: N.le(U32.to_nat(n),g),
    +stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},others: Dispatch.NonValue<Scan.first(xs)>,octets: Model.octets(xs),
    minus: {U32.is_eq(Scan.first(xs),45) == False{} : Bool},digit: {Ref.digit(Scan.first(xs)) == False{} : Bool}) ->
    {Space.run(1n+f,g,t,n,Ref.BValue{i,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  +j = White.after(p,i)
  +next = Trace.skip(p,xs,t,n,i,cur)
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+f,g,t,n,Ref.BValue{i,stack},d),Space.run(1n+f,g,t,n,Ref.BValue{j,stack},d),None{},
    Space.packed_value(p,xs,t,n,g,f,i,j,stack,d,cur,white,Suffix.run_room(p,xs,t,n,i,g,cur,room),stop,Scan.cur.len(xs,t,n,j,next)),
    at_lead(xs,f,g,t,n,j,d,stack,next,stop,others,octets,minus,digit))
