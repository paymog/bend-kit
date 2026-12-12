import Base
import ./json.bend as J
import ./json-unicode-unit-proof.bend as U
import ./json-hex-agreement-proof.bend as Hex
import ./json-hex-proof.bend as Glyph
import ../json/scan-proof.bend as Scan
import ../json/hub/scan-proof.bend as Reads
import ../json/hub/string-scan-proof.bend as RefScan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def plain_class(+v: U32,valid: {U32.is_eq(v,65536) == False{} : Bool},hi: {J.is_hi(v) == False{} : Bool},lo: {J.is_lo(v) == False{} : Bool}) ->
    {Ref.u.class(v) == 3 : U32}:
  %Equal.sym(Bool,U32.is_eq(v,65536),False{},valid) :
    {Bool.pick(U32,_,0,Bool.pick(U32,Ref.is_hi(v),1,Bool.pick(U32,Ref.is_lo(v),2,3))) == 3 : U32}
  %Equal.sym(Bool,Ref.is_hi(v),False{},hi) : {Bool.pick(U32,_,1,Bool.pick(U32,Ref.is_lo(v),2,3)) == 3 : U32}
  %Equal.sym(Bool,Ref.is_lo(v),False{},lo) : {Bool.pick(U32,_,2,3) == 3 : U32}
  {==}

def plain_value(+t: Tree.Tree<U32>,+n: U32,+i: U32,+v: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    valid: {U32.is_eq(v,65536) == False{} : Bool},hi: {J.is_hi(v) == False{} : Bool},lo: {J.is_lo(v) == False{} : Bool}) ->
    {Ref.esc.b.u(False{},n,i,acc,key,stack,(Tree.reify(U32,t),v)) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,6),Ref.w.cp(v,acc),key,stack}) : Array<U32> & Ref.Sb}:
  %Equal.sym(U32,Ref.u.class(v),3,plain_class(v,valid,hi,lo)) :
    {Ref.esc.b.u.of(_,False{},Tree.reify(U32,t),n,i,v,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,6),Ref.w.cp(v,acc),key,stack}) : Array<U32> & Ref.Sb}
  {==}

def code_unit(+t: Tree.Tree<U32>,+n: U32,+i: U32,+v: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,-out: Ref.Sb,
    hex: {Ref.hex4.b(Tree.reify(U32,t),n,U32.add(i,2)) == (Tree.reify(U32,t),v) : Array<U32> & U32},
    parsed: {Ref.esc.b.u(False{},n,i,acc,key,stack,(Tree.reify(U32,t),v)) == (Tree.reify(U32,t),out) : Array<U32> & Ref.Sb}) ->
    {Ref.esc.b.one(False{},n,i,acc,key,stack,(Tree.reify(U32,t),117)) == (Tree.reify(U32,t),out) : Array<U32> & Ref.Sb}:
  %Equal.sym(Array<U32> & U32,Ref.hex4.b(Tree.reify(U32,t),n,U32.add(i,2)),(Tree.reify(U32,t),v),hex) :
    {Ref.esc.b.u(False{},n,i,acc,key,stack,_) == (Tree.reify(U32,t),out) : Array<U32> & Ref.Sb}
  parsed

def span(+a: U32,+b: U32,+c: U32,+d: U32,+rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,-out: Ref.Sb,+cur: Scan.Cur(92 <> 117 <> a <> b <> c <> d <> rest,t,n,i),
    +ha: {J.is_hex(a) == True{} : Bool},+hb: {J.is_hex(b) == True{} : Bool},
    +hc: {J.is_hex(c) == True{} : Bool},+hd: {J.is_hex(d) == True{} : Bool},
    parsed: {U32.is_eq(U.value(U.Quad{a,b,c,d}),65536) == False{} : Bool} ->
      {Ref.esc.b.u(False{},n,i,acc,key,stack,(Tree.reify(U32,t),U.value(U.Quad{a,b,c,d}))) == (Tree.reify(U32,t),out) : Array<U32> & Ref.Sb}) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),92),n,i,acc,key,stack) == (Tree.reify(U32,t),out) : Array<U32> & Ref.Sb}:
  +tail : List<&2,U32> = a <> b <> c <> d <> rest
  +at1 = Scan.cur.next(92,117 <> tail,t,n,i,cur)
  +at2 = Scan.cur.skip(92 <> 117 <> Nil{},tail,t,n,i,2,{==},cur)
  +v = J.hex.val(Glyph.four(a,b,c,d),0)
  +hex = Hex.packed(a,b,c,d,rest,t,n,U32.add(i,2),at2,ha,hb,hc,hd)
  +valid = Hex.not_equal_bounded(v,65536,L.pow2(16n),Hex.shift_literal(65536,16n,{==},{==}),Hex.four_room(a,b,c,d,ha,hb,hc,hd))
  %Reads.pk.cur(117,tail,t,n,U32.add(i,1),at1) :
    {Ref.esc.b.one(False{},n,i,acc,key,stack,_) == (Tree.reify(U32,t),out) : Array<U32> & Ref.Sb}
  code_unit(t,n,i,v,acc,key,stack,out,hex,parsed(valid))

def plain(+a: U32,+b: U32,+c: U32,+d: U32,+rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+cur: Scan.Cur(92 <> 117 <> a <> b <> c <> d <> rest,t,n,i),
    +ha: {J.is_hex(a) == True{} : Bool},+hb: {J.is_hex(b) == True{} : Bool},
    +hc: {J.is_hex(c) == True{} : Bool},+hd: {J.is_hex(d) == True{} : Bool},
    hi: {J.is_hi(U.value(U.Quad{a,b,c,d})) == False{} : Bool},lo: {J.is_lo(U.value(U.Quad{a,b,c,d})) == False{} : Bool}) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),92),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,6),Ref.w.cp(U.value(U.Quad{a,b,c,d}),acc),key,stack}) : Array<U32> & Ref.Sb}:
  +v = U.value(U.Quad{a,b,c,d})
  span(a,b,c,d,rest,t,n,i,acc,key,stack,Ref.BEsc{U32.add(i,6),Ref.w.cp(v,acc),key,stack},cur,ha,hb,hc,hd,
    valid => plain_value(t,n,i,v,acc,key,stack,valid,hi,lo))

def u_prefix(+tail: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    +cur: Scan.Cur(92 <> 117 <> tail,t,n,i)) ->
    {Ref.word(Tree.reify(U32,t),n,"\\u",i) == (Tree.reify(U32,t),True{}) : Array<U32> & Bool}:
  +j = U32.add(i,1)
  %Reads.pk.cur(92,117 <> tail,t,n,i,cur) :
    {Ref.word.go("\\u",True{},_,n,i) == (Tree.reify(U32,t),True{}) : Array<U32> & Bool}
  %Reads.pk.cur(117,tail,t,n,j,Scan.cur.next(92,117 <> tail,t,n,i,cur)) :
    {Ref.word.go("u",True{},_,n,j) == (Tree.reify(U32,t),True{}) : Array<U32> & Bool}
  %RefScan.pk.any(t,n,U32.add(j,1)) :
    {Ref.word.go("",True{},_,n,U32.add(j,1)) == (Tree.reify(U32,t),True{}) : Array<U32> & Bool}
  {==}

def high_class(+v: U32,valid: {U32.is_eq(v,65536) == False{} : Bool},hi: {J.is_hi(v) == True{} : Bool}) ->
    {Ref.u.class(v) == 1 : U32}:
  %Equal.sym(Bool,U32.is_eq(v,65536),False{},valid) :
    {Bool.pick(U32,_,0,Bool.pick(U32,Ref.is_hi(v),1,Bool.pick(U32,Ref.is_lo(v),2,3))) == 1 : U32}
  %Equal.sym(Bool,Ref.is_hi(v),True{},hi) : {Bool.pick(U32,_,1,Bool.pick(U32,Ref.is_lo(v),2,3)) == 1 : U32}
  {==}

def look_value(+t: Tree.Tree<U32>,+n: U32,+i: U32,+hi: U32,+lo: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+paired: Bool,
    valid: {U32.is_eq(hi,65536) == False{} : Bool},high: {J.is_hi(hi) == True{} : Bool},low: {J.is_lo(lo) == paired : Bool},
    prefix: {Ref.word(Tree.reify(U32,t),n,"\\u",U32.add(i,6)) == (Tree.reify(U32,t),True{}) : Array<U32> & Bool},
    next: {Ref.hex4.b(Tree.reify(U32,t),n,U32.add(i,8)) == (Tree.reify(U32,t),lo) : Array<U32> & U32}) ->
    {Ref.esc.b.u(False{},n,i,acc,key,stack,(Tree.reify(U32,t),hi)) ==
      (Tree.reify(U32,t),Ref.esc.b.lo.if(paired,False{},i,hi,lo,acc,key,stack)) : Array<U32> & Ref.Sb}:
  %Equal.sym(U32,Ref.u.class(hi),1,high_class(hi,valid,high)) :
    {Ref.esc.b.u.of(_,False{},Tree.reify(U32,t),n,i,hi,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.esc.b.lo.if(paired,False{},i,hi,lo,acc,key,stack)) : Array<U32> & Ref.Sb}
  %Equal.sym(Array<U32> & Bool,Ref.word(Tree.reify(U32,t),n,"\\u",U32.add(i,6)),(Tree.reify(U32,t),True{}),prefix) :
    {Ref.esc.b.pair(False{},n,i,hi,acc,key,stack,_) ==
      (Tree.reify(U32,t),Ref.esc.b.lo.if(paired,False{},i,hi,lo,acc,key,stack)) : Array<U32> & Ref.Sb}
  %Equal.sym(Array<U32> & U32,Ref.hex4.b(Tree.reify(U32,t),n,U32.add(i,8)),(Tree.reify(U32,t),lo),next) :
    {Ref.esc.b.lo(False{},i,hi,acc,key,stack,_) ==
      (Tree.reify(U32,t),Ref.esc.b.lo.if(paired,False{},i,hi,lo,acc,key,stack)) : Array<U32> & Ref.Sb}
  %Equal.sym(Bool,Ref.is_lo(lo),paired,low) :
    {(Tree.reify(U32,t),Ref.esc.b.lo.if(_,False{},i,hi,lo,acc,key,stack)) ==
      (Tree.reify(U32,t),Ref.esc.b.lo.if(paired,False{},i,hi,lo,acc,key,stack)) : Array<U32> & Ref.Sb}
  {==}

def low_value(+t: Tree.Tree<U32>,+n: U32,+i: U32,+v: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    valid: {U32.is_eq(v,65536) == False{} : Bool},hi: {J.is_hi(v) == False{} : Bool},lo: {J.is_lo(v) == True{} : Bool}) ->
    {Ref.esc.b.u(False{},n,i,acc,key,stack,(Tree.reify(U32,t),v)) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack}) : Array<U32> & Ref.Sb}:
  +classified : {Ref.u.class(v) == 2 : U32} = (
    %Equal.sym(Bool,U32.is_eq(v,65536),False{},valid) :
      {Bool.pick(U32,_,0,Bool.pick(U32,Ref.is_hi(v),1,Bool.pick(U32,Ref.is_lo(v),2,3))) == 2 : U32}
    %Equal.sym(Bool,Ref.is_hi(v),False{},hi) : {Bool.pick(U32,_,1,Bool.pick(U32,Ref.is_lo(v),2,3)) == 2 : U32}
    %Equal.sym(Bool,Ref.is_lo(v),True{},lo) : {Bool.pick(U32,_,2,3) == 2 : U32}
    {==})
  %Equal.sym(U32,Ref.u.class(v),2,classified) :
    {Ref.esc.b.u.of(_,False{},Tree.reify(U32,t),n,i,v,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack}) : Array<U32> & Ref.Sb}
  {==}

def high_lone_value(+t: Tree.Tree<U32>,+n: U32,+i: U32,+v: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    valid: {U32.is_eq(v,65536) == False{} : Bool},hi: {J.is_hi(v) == True{} : Bool},
    missing: {Ref.word(Tree.reify(U32,t),n,"\\u",U32.add(i,6)) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}) ->
    {Ref.esc.b.u(False{},n,i,acc,key,stack,(Tree.reify(U32,t),v)) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack}) : Array<U32> & Ref.Sb}:
  %Equal.sym(U32,Ref.u.class(v),1,high_class(v,valid,hi)) :
    {Ref.esc.b.u.of(_,False{},Tree.reify(U32,t),n,i,v,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack}) : Array<U32> & Ref.Sb}
  %Equal.sym(Array<U32> & Bool,Ref.word(Tree.reify(U32,t),n,"\\u",U32.add(i,6)),(Tree.reify(U32,t),False{}),missing) :
    {Ref.esc.b.pair(False{},n,i,v,acc,key,stack,_) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack}) : Array<U32> & Ref.Sb}
  {==}

def u_prefix_empty(+t: Tree.Tree<U32>,+n: U32,+i: U32,cur: Scan.Cur(Nil{},t,n,i)) ->
    {Ref.word(Tree.reify(U32,t),n,"\\u",i) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}:
  +j = U32.add(i,1)
  %Reads.pk.first(Nil{},t,n,i,cur) : {Ref.word.go("\\u",True{},_,n,i) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}
  %RefScan.pk.any(t,n,j) : {Ref.word.go("u",False{},_,n,j) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}
  %RefScan.pk.any(t,n,U32.add(j,1)) : {Ref.word.go("",False{},_,n,U32.add(j,1)) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}
  {==}

def high_before_eof(+a: U32,+b: U32,+c: U32,+d: U32,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+cur: Scan.Cur(92 <> 117 <> a <> b <> c <> d <> Nil{},t,n,i),
    digits: U.digits(U.Quad{a,b,c,d}),high: {J.is_hi(U.value(U.Quad{a,b,c,d})) == True{} : Bool}) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),92),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack}) : Array<U32> & Ref.Sb}:
  (ha,hb,hc,hd) = digits
  +v = U.value(U.Quad{a,b,c,d})
  +at = Scan.cur.skip(92 <> 117 <> a <> b <> c <> d <> Nil{},Nil{},t,n,i,6,{==},cur)
  span(a,b,c,d,Nil{},t,n,i,acc,key,stack,Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack},cur,ha,hb,hc,hd,
    valid => high_lone_value(t,n,i,v,acc,key,stack,valid,high,u_prefix_empty(t,n,U32.add(i,6),at)))

def u_prefix_miss(+a: U32,+tail: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    +cur: Scan.Cur(a <> tail,t,n,i),miss: {Bool.and(U32.is_eq(a,92),U32.is_eq(Scan.first(tail),117)) == False{} : Bool}) ->
    {Ref.word(Tree.reify(U32,t),n,"\\u",i) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}:
  +j = U32.add(i,1)
  +ok = U32.is_eq(a,92)
  %Reads.pk.cur(a,tail,t,n,i,cur) :
    {Ref.word.go("\\u",True{},_,n,i) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}
  %Reads.pk.first(tail,t,n,j,Scan.cur.next(a,tail,t,n,i,cur)) :
    {Ref.word.go("u",ok,_,n,j) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}
  %RefScan.pk.any(t,n,U32.add(j,1)) :
    {Ref.word.go("",Bool.and(ok,U32.is_eq(Scan.first(tail),117)),_,n,U32.add(j,1)) == (Tree.reify(U32,t),False{}) : Array<U32> & Bool}
  Equal.cong(Bool,Array<U32> & Bool,x => (Tree.reify(U32,t),x),Bool.and(ok,U32.is_eq(Scan.first(tail),117)),False{},miss)

def low(+a: U32,+b: U32,+c: U32,+d: U32,+rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+cur: Scan.Cur(92 <> 117 <> a <> b <> c <> d <> rest,t,n,i),
    +ha: {J.is_hex(a) == True{} : Bool},+hb: {J.is_hex(b) == True{} : Bool},
    +hc: {J.is_hex(c) == True{} : Bool},+hd: {J.is_hex(d) == True{} : Bool},
    hi: {J.is_hi(U.value(U.Quad{a,b,c,d})) == False{} : Bool},lo: {J.is_lo(U.value(U.Quad{a,b,c,d})) == True{} : Bool}) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),92),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack}) : Array<U32> & Ref.Sb}:
  span(a,b,c,d,rest,t,n,i,acc,key,stack,Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack},cur,ha,hb,hc,hd,
    v => low_value(t,n,i,U.value(U.Quad{a,b,c,d}),acc,key,stack,v,hi,lo))

def look(+a: U32,+b: U32,+c: U32,+d: U32,+e: U32,+f: U32,+g: U32,+h: U32,+rest: List<&2,U32>,
    +t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+paired: Bool,
    +cur: Scan.Cur(92 <> 117 <> a <> b <> c <> d <> 92 <> 117 <> e <> f <> g <> h <> rest,t,n,i),
    qa: U.digits(U.Quad{a,b,c,d}),qb: U.digits(U.Quad{e,f,g,h}),
    hi: {J.is_hi(U.value(U.Quad{a,b,c,d})) == True{} : Bool},lo: {J.is_lo(U.value(U.Quad{e,f,g,h})) == paired : Bool}) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),92),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.esc.b.lo.if(paired,False{},i,U.value(U.Quad{a,b,c,d}),U.value(U.Quad{e,f,g,h}),acc,key,stack)) : Array<U32> & Ref.Sb}:
  (ha,hb,hc,hd) = qa
  (he,hf,hg,hh) = qb
  +tail : List<&2,U32> = e <> f <> g <> h <> rest
  +after : List<&2,U32> = 92 <> 117 <> tail
  +at6 = Scan.cur.skip(92 <> 117 <> a <> b <> c <> d <> Nil{},after,t,n,i,6,{==},cur)
  +at8 = Scan.cur.skip(92 <> 117 <> a <> b <> c <> d <> 92 <> 117 <> Nil{},tail,t,n,i,8,{==},cur)
  +v = U.value(U.Quad{a,b,c,d})
  +w = U.value(U.Quad{e,f,g,h})
  +prefix = u_prefix(tail,t,n,U32.add(i,6),at6)
  +hex = Hex.packed(e,f,g,h,rest,t,n,U32.add(i,8),at8,he,hf,hg,hh)
  span(a,b,c,d,after,t,n,i,acc,key,stack,Ref.esc.b.lo.if(paired,False{},i,v,w,acc,key,stack),cur,ha,hb,hc,hd,
    valid => look_value(t,n,i,v,w,acc,key,stack,paired,valid,hi,lo,prefix,hex))

def high_before_non_unicode(+a: U32,+b: U32,+c: U32,+d: U32,+e: U32,+tail: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+cur: Scan.Cur(92 <> 117 <> a <> b <> c <> d <> e <> tail,t,n,i),
    qa: U.digits(U.Quad{a,b,c,d}),hi: {J.is_hi(U.value(U.Quad{a,b,c,d})) == True{} : Bool},
    miss: {Bool.and(U32.is_eq(e,92),U32.is_eq(Scan.first(tail),117)) == False{} : Bool}) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),92),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack}) : Array<U32> & Ref.Sb}:
  (ha,hb,hc,hd) = qa
  +at6 = Scan.cur.skip(92 <> 117 <> a <> b <> c <> d <> Nil{},e <> tail,t,n,i,6,{==},cur)
  +prefix = u_prefix_miss(e,tail,t,n,U32.add(i,6),at6,miss)
  span(a,b,c,d,e <> tail,t,n,i,acc,key,stack,Ref.BEsc{U32.add(i,6),Ref.w.cp(65533,acc),key,stack},cur,ha,hb,hc,hd,
    valid => high_lone_value(t,n,i,U.value(U.Quad{a,b,c,d}),acc,key,stack,valid,hi,prefix))
