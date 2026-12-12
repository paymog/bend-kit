import Base
import ./json-whitespace-proof.bend as Space
import ../json/hub/number-scan-proof.bend as Hub
import ../json/hub/number-proof.bend as Num
import ../json/hub/scan-proof.bend as HubScan
import ../json/number-scan-proof.bend as Shared
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import ./json-number-boundary-proof.bend as Boundary
import ./json-number-string-proof.bend as Text
import ./json-ascii-dispatch-proof.bend as Wire
import ./json-valid.bend as Domain
import ./json-input-cursor-proof.bend as Input
import ./json-suffix-agreement-proof.bend as Suffix
import ./json.bend as J
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../encoding/utf8-spec.bend as Utf8
import ../bytes/append-proof.bend as Word
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Pairs(+st: U32,+rest: List<&2,U32>) -> Data:
  Sigma<&2,&2,{Ref.num.accepts(st) == False{} : Bool},_ => {99 == Num.next(rest,st) : U32}>

def Missing(xs: List<&2,U32>,+st: U32,+rest: List<&2,U32>) -> Data:
  match xs:
    case Nil{}: Pairs(st,rest)
    case Con{+h,t}:
      Sigma<&2,&2,{U32.is_eq(Ref.num.trans(st,h),99) == False{} : Bool},_ => Missing(t,Ref.num.trans(st,h),rest)>

def reject_step(+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+st: U32,+start: U32,+at: U32,+x: U32,-stack: List<&1,Ref.Open>,+d: U32,
    stop: {99 == Ref.num.trans(st,x) : U32},reject: {Ref.num.accepts(st) == False{} : Bool}) ->
    {Ref.runb(f,g,Ref.level.r(d,Ref.num.b((Tree.reify(U32,t),x),at,start,st,stack)),n,False{},n) == None{} : Maybe<&1,Ref.Val>}:
  %Equal.sym(Bool,U32.is_eq(Ref.num.trans(st,x),99),True{},Shared.is99(Ref.num.trans(st,x),stop)) :
    {Ref.runb(f,g,Ref.level.r(d,Ref.num.b.if(_,Tree.reify(U32,t),at,start,st,Ref.num.trans(st,x),stack)),n,False{},n) == None{} : Maybe<&1,Ref.Val>}
  %Equal.sym(Bool,Ref.num.accepts(st),False{},reject) :
    {Ref.runb(f,g,Ref.level.r(d,Ref.num.b.stop(_,Tree.reify(U32,t),at,start,stack)),n,False{},n) == None{} : Maybe<&1,Ref.Val>}
  Space.packed_fail(f,g,t,n,d)

def end(+lp: Bool,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+st: U32,+start: U32,+i0: U32,+i: U32,+gi: Nat,-stack: List<&1,Ref.Open>,+d: U32,
    +rest: List<&2,U32>,+el: {Shared.loop(st) == lp : Bool},+pend: Hub.Pend(lp,g,t,n,i0,i,gi,0n),+cur: Scan.Cur(rest,t,n,i),bad: Pairs(st,rest)) ->
    {Space.run(1n+f,g,t,n,Ref.BNum{i0,start,st,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  (reject,e) = bad
  +c = Scan.first(rest)
  +stop = Hub.next.stop(rest,st,e)
  +scan = Hub.run.at(lp,st,g,t,n,i0,i,gi,0n,rest,el,pend,cur,Hub.stop.if(lp,st,c,el,stop))
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+f,g,t,n,Ref.BNum{i0,start,st,stack},d),
    Ref.runb(f,g,Ref.level.r(d,Ref.num.b((Tree.reify(U32,t),c),i,start,st,stack)),n,False{},n),None{},
    Hub.step.run(Shared.Loose{},f,g,t,n,start,st,stack,d,i0,i,c,scan),reject_step(f,g,t,n,st,start,i,c,stack,d,stop,reject))

def walk(xs: List<&2,U32>,lp: Bool,dg: Bool,gi: Nat,+st: U32,+i0: U32,+i: U32,+f: Nat,
    +rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+g: Nat,+start: U32,-stack: List<&1,Ref.Open>,+d: U32,
    +el: {Shared.loop(st) == lp : Bool},+ed: {Ref.digit(Scan.first(xs)) == dg : Bool},
    +pend: Hub.Pend(lp,g,t,n,i0,i,gi,Scan.len(xs)),+room: N.le(Scan.len(xs),g),
    +cur: Scan.Cur(List.append(&2,U32,xs,rest),t,n,i),bad: Missing(xs,st,rest)) ->
    {Space.run(Nat.add(Hub.steps(xs,st),f),g,t,n,Ref.BNum{i0,start,st,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  match xs lp dg gi:
    case Nil{} _ _ _: end(lp,f,g,t,n,st,start,i0,i,gi,stack,d,rest,el,pend,cur,bad)
    case Con{+c,+more} True{} True{} 0n:
      (same,missing) = pend
      Empty.absurd({Space.run(Nat.add(Hub.steps(c <> more,st),f),g,t,n,Ref.BNum{i0,start,st,stack},d) == None{} : Maybe<&1,Ref.Val>},
        Shared.false_true(missing))
    case Con{+c,+more} True{} True{} 1n+ +h:
      match pend bad:
        case Tuple{same,le} Tuple{go,tail}:
          +j = U32.add(i,1)
          +x = List.append(&2,U32,more,rest)
          +stays = Hub.stay(st,c,el,ed)
          +run = Equal.trans(Array<U32> & U32 & U32,Ref.run(~Ref.digit,g,Tree.reify(U32,t),n,i0),
            Ref.run(~Ref.digit,1n+h,Tree.reify(U32,t),n,i),Ref.run(~Ref.digit,h,Tree.reify(U32,t),n,j),same,
            HubScan.run.one(~Ref.digit,c,x,t,n,i,h,cur,ed))
          %Equal.sym(Bool,Shared.loop(st),True{},el) : {Space.run(Nat.add(Bool.pick(Nat,Bool.and(_,Ref.digit(c)),Hub.steps(more,st),1n+Hub.steps(more,Ref.num.trans(st,c))),f),g,t,n,Ref.BNum{i0,start,st,stack},d) == None{} : Maybe<&1,Ref.Val>}
          %Equal.sym(Bool,Ref.digit(c),True{},ed) : {Space.run(Nat.add(Bool.pick(Nat,Bool.and(True{},_),Hub.steps(more,st),1n+Hub.steps(more,Ref.num.trans(st,c))),f),g,t,n,Ref.BNum{i0,start,st,stack},d) == None{} : Maybe<&1,Ref.Val>}
          walk(more,True{},Ref.digit(Scan.first(more)),h,st,i0,j,f,rest,t,n,g,start,stack,d,el,{==},(run,le),Shared.le.tail(Scan.len(more),g,room),
            Scan.cur.next(c,x,t,n,i,cur),(%stays : Missing(more,_,rest); tail))
    case Con{+c,+more} True{} False{} +h:
      match bad:
        case Tuple{go,tail}:
          +st2 = Ref.num.trans(st,c)
          +j = U32.add(i,1)
          +F = Nat.add(Hub.steps(more,st2),f)
          +x = List.append(&2,U32,more,rest)
          +le = Shared.le.tail(Scan.len(more),g,room)
          %Equal.sym(Bool,Shared.loop(st),True{},el) : {Space.run(Nat.add(Bool.pick(Nat,Bool.and(_,Ref.digit(c)),Hub.steps(more,st),1n+Hub.steps(more,st2)),f),g,t,n,Ref.BNum{i0,start,st,stack},d) == None{} : Maybe<&1,Ref.Val>}
          %Equal.sym(Bool,Ref.digit(c),False{},ed) : {Space.run(Nat.add(Bool.pick(Nat,Bool.and(True{},_),Hub.steps(more,st),1n+Hub.steps(more,st2)),f),g,t,n,Ref.BNum{i0,start,st,stack},d) == None{} : Maybe<&1,Ref.Val>}
          Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+F,g,t,n,Ref.BNum{i0,start,st,stack},d),Space.run(F,g,t,n,Ref.BNum{j,start,st2,stack},d),None{},
            Hub.walk.step(Shared.Loose{},True{},F,st,i0,i,h,Scan.len(c <> more),c,x,t,n,g,start,stack,d,el,pend,cur,ed,go),
            walk(more,Shared.loop(st2),Ref.digit(Scan.first(more)),g,st2,j,j,f,rest,t,n,g,start,stack,d,{==},{==},
              Hub.pend.fresh(Shared.loop(st2),g,t,n,j,Scan.len(more),le),le,Scan.cur.next(c,x,t,n,i,cur),tail))
    case Con{+c,+more} False{} _ +h:
      match bad:
        case Tuple{go,tail}:
          +st2 = Ref.num.trans(st,c)
          +j = U32.add(i,1)
          +F = Nat.add(Hub.steps(more,st2),f)
          +x = List.append(&2,U32,more,rest)
          +le = Shared.le.tail(Scan.len(more),g,room)
          %Equal.sym(Bool,Shared.loop(st),False{},el) : {Space.run(Nat.add(Bool.pick(Nat,Bool.and(_,Ref.digit(c)),Hub.steps(more,st),1n+Hub.steps(more,st2)),f),g,t,n,Ref.BNum{i0,start,st,stack},d) == None{} : Maybe<&1,Ref.Val>}
          Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+F,g,t,n,Ref.BNum{i0,start,st,stack},d),Space.run(F,g,t,n,Ref.BNum{j,start,st2,stack},d),None{},
            Hub.walk.step(Shared.Loose{},False{},F,st,i0,i,h,Scan.len(c <> more),c,x,t,n,g,start,stack,d,el,pend,cur,Unit{},go),
            walk(more,Shared.loop(st2),Ref.digit(Scan.first(more)),g,st2,j,j,f,rest,t,n,g,start,stack,d,{==},{==},
              Hub.pend.fresh(Shared.loop(st2),g,t,n,j,Scan.len(more),le),le,Scan.cur.next(c,x,t,n,i,cur),tail))

def value_at(+c: U32,+more: List<&2,U32>,+rest: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,-stack: List<&1,Ref.Open>,+d: U32,
    +cur: Scan.Cur(List.append(&2,U32,c <> more,rest),t,n,i),+room: N.le(Scan.len(c <> more),g),+bad: Missing(c <> more,0,rest),
    first: Hub.NumFirst(c,Tree.reify(U32,t),n,i,stack)) ->
    {Space.run(1n+Nat.add(Hub.steps(c <> more,0),f),g,t,n,Ref.BValue{i,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  (ws,step) = first
  +F = Nat.add(Hub.steps(c <> more,0),f)
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+F,g,t,n,Ref.BValue{i,stack},d),Space.run(F,g,t,n,Ref.BNum{i,i,0,stack},d),None{},
    Hub.value.step(Shared.Loose{},F,g,t,n,i,c,List.append(&2,U32,more,rest),stack,d,Ref.BNum{i,i,0,stack},cur,ws,step),
    walk(c <> more,Shared.loop(0),Ref.digit(c),g,0,i,i,f,rest,t,n,g,i,stack,d,{==},{==},
      Hub.pend.fresh(Shared.loop(0),g,t,n,i,Scan.len(c <> more),room),room,cur,bad))

def value(+c: U32,+more: List<&2,U32>,+rest: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,-stack: List<&1,Ref.Open>,+d: U32,
    +cur: Scan.Cur(List.append(&2,U32,c <> more,rest),t,n,i),+room: N.le(Scan.len(c <> more),g),+bad: Missing(c <> more,0,rest)) ->
    {Space.run(1n+Nat.add(Hub.steps(c <> more,0),f),g,t,n,Ref.BValue{i,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  (+go,+tail) = bad
  value_at(c,more,rest,f,g,t,n,i,stack,d,cur,room,(go,tail),Hub.nf(c,Tree.reify(U32,t),n,i,stack,go))

def not_zero(z: Bool,+c: U32,e: {U32.is_eq(c,48) == z : Bool},no_digit: {Ref.digit(c) == False{} : Bool}) ->
    {U32.is_eq(c,48) == False{} : Bool}:
  match z:
    case False{}: e
    case True{}:
      Empty.absurd({U32.is_eq(c,48) == False{} : Bool},
        Shared.false_true(%Word.u32_eq_true(c,48,e) : {False{} == Ref.digit(_) : Bool};
          Equal.sym(Bool,Ref.digit(c),False{},no_digit)))

def state_one(+c: U32,+no_digit: {Ref.digit(c) == False{} : Bool}) -> {99 == Ref.num.trans(1,c) : U32}:
  %Equal.sym(Bool,U32.is_eq(c,48),False{},not_zero(U32.is_eq(c,48),c,{==},no_digit)) : {99 == Bool.pick(U32,_,2,Bool.pick(U32,Ref.digit(c),3,99)) : U32}
  %Equal.sym(Bool,Ref.digit(c),False{},no_digit) : {99 == Bool.pick(U32,_,3,99) : U32}
  {==}

def minus(+s: String,valid: Utf8.scalars(s),no_digit: Text.no_digit(s)) ->
    Missing(45 <> Nil{},0,Domain.codes(Utf8.encode(s))):
  +r = Domain.codes(Utf8.encode(s))
  ({==},({==},Boundary.next(r,1,state_one(Wire.wire_head(s),Boundary.wire_digit(s,valid,no_digit)))))

def packed_minus(+w: String,+s: String,+t: Tree.Tree<U32>,+n: U32,
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+valid: Utf8.scalars(s),
    cur: Scan.Cur(Domain.codes(Utf8.encode(w ++ SCon{Chr{45},s})),t,n,0),
    no_digit: Text.no_digit(s)) ->
    {Ref.parse.bytes(Bytes.Bytes{n,Tree.reify(U32,t)}) == None{} : Maybe<&1,Ref.Val>}:
  +p = Domain.codes(w)
  +r = Domain.codes(Utf8.encode(s))
  +xs : List<&2,U32> = 45 <> r
  +g = Space.fuel(n)
  +m = Nat.mul(U32.to_nat(n),4n)
  +at = Word.advance(Scan.len(p),0)
  +whole : Scan.Cur(List.append(&2,U32,p,xs),t,n,0) =
    (%Space.codes(w,SCon{Chr{45},s},Space.chars_ok(w,white)) : Scan.Cur(_,t,n,0); cur)
  +part = Suffix.cursor_after(p,xs,t,n,0,whole)
  +large = Space.enough(U32.to_nat(n))
  %Equal.sym(Nat,g,4n+m,N.add_comm(m,4n)) : {Space.run(_,g,t,n,Ref.BValue{0,Nil{}},0) == None{} : Maybe<&1,Ref.Val>}
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(4n+m,g,t,n,Ref.BValue{0,Nil{}},0),Space.run(4n+m,g,t,n,Ref.BValue{at,Nil{}},0),None{},
    Space.packed_value(p,xs,t,n,g,3n+m,0,at,Nil{},0,whole,Space.bytes_ok(w,Space.chars_ok(w,white)),
      Suffix.run_room(p,xs,t,n,0,g,whole,large),{==},Scan.cur.len(xs,t,n,at,part)),
    value(45,Nil{},r,1n+m,g,t,n,at,Nil{},0,part,Suffix.run_room(45 <> Nil{},r,t,n,at,g,part,large),minus(s,valid,no_digit)))

def packed_document(+w: String,+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    white: Scan.Oks(~J.is_ws,Domain.codes(w)),+text: Domain.Text(w ++ SCon{Chr{45},s},lim),no_digit: Text.no_digit(s)) ->
    {Ref.parse.bytes(Ref.utf8(w ++ SCon{Chr{45},s})) == None{} : Maybe<&1,Ref.Val>}:
  (+valid,+size) = text
  +r : String = SCon{Chr{45},s}
  +src = w ++ r
  +t = Input.tree(src)
  +n = Input.count(src)
  %Equal.sym(Bytes.Bytes,Ref.utf8(src),Bytes.Bytes{n,Tree.reify(U32,t)},Input.bytes(src,lim,cap,text)) :
    {Ref.parse.bytes(_) == None{} : Maybe<&1,Ref.Val>}
  packed_minus(w,s,t,n,white,Suffix.valid_tail("-",s,Suffix.valid_tail(w,r,valid)),
    Input.cursor(src,lim,cap,text),no_digit)
