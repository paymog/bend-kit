import Base
import bend-kit-json@0.7.3.3/json.bend as Ref
import ./json-utf8-point-proof.bend as Point
import ../regex/utf8-proof.bend as Decode
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-arithmetic-proof.bend as A
import ../json/scan-proof.bend as Scan
import ../json/number-scan-proof.bend as Config
import ../json/hub/value-model.bend as Model
import ../json/hub/string-scan-proof.bend as Packed
import ../json/hub/writer-proof.bend as Writer
import ../lemmas/array.bend as Tree

def width(+c: U32,+n: U32,ascii: {U32.is_lt(c,128) == False{} : Bool},
    sized: {Bool.pick(U32,U32.is_lt(c,2048),2,Bool.pick(U32,U32.is_lt(c,65536),3,4)) == n : U32},-w: Ref.W) ->
    {Ref.w.cp(c,w) == Ref.w.cp.of(n,c,w) : Ref.W}:
  %Equal.sym(Bool,U32.is_lt(c,128),False{},ascii) : {Ref.w.cp.of(Bool.pick(U32,_,1,Bool.pick(U32,U32.is_lt(c,2048),2,Bool.pick(U32,U32.is_lt(c,65536),3,4))),c,w) == Ref.w.cp.of(n,c,w) : Ref.W}
  Equal.cong(U32,Ref.W,x => Ref.w.cp.of(x,c,w),Bool.pick(U32,U32.is_lt(c,2048),2,Bool.pick(U32,U32.is_lt(c,65536),3,4)),n,sized)

def w2(+c: U32,lo: {U32.is_le(128,c) == True{} : Bool},hi: {U32.is_le(c,2047) == True{} : Bool},-w: Ref.W) ->
    {Ref.w.cp(c,w) == Writer.feed(Decode.two.lead(c) <> Utf8.digit(c,0n) <> Nil{},w) : Ref.W}:
  width(c,2,A.not.lt(c,128,lo),(
    %Equal.sym(Bool,U32.is_lt(c,2048),True{},A.le.under(c,2047,2048,hi,{==})) : {Bool.pick(U32,_,2,Bool.pick(U32,U32.is_lt(c,65536),3,4)) == 2 : U32}
    {==}),w)

def w3(+c: U32,+lo: {U32.is_le(2048,c) == True{} : Bool},hi: {U32.is_le(c,65535) == True{} : Bool},-w: Ref.W) ->
    {Ref.w.cp(c,w) == Writer.feed(Decode.three.lead(c) <> Utf8.digit(c,6n) <> Utf8.digit(c,0n) <> Nil{},w) : Ref.W}:
  width(c,3,A.not.lt(c,128,A.le.trans(128,2048,c,{==},lo)),(
    %Equal.sym(Bool,U32.is_lt(c,2048),False{},A.not.lt(c,2048,lo)) : {Bool.pick(U32,_,2,Bool.pick(U32,U32.is_lt(c,65536),3,4)) == 3 : U32}
    %Equal.sym(Bool,U32.is_lt(c,65536),True{},A.le.under(c,65535,65536,hi,{==})) : {Bool.pick(U32,_,3,4) == 3 : U32}
    {==}),w)

def w4(+c: U32,+lo: {U32.is_le(65536,c) == True{} : Bool},-w: Ref.W) ->
    {Ref.w.cp(c,w) == Writer.feed(Decode.four.lead(c) <> Utf8.digit(c,12n) <> Utf8.digit(c,6n) <> Utf8.digit(c,0n) <> Nil{},w) : Ref.W}:
  width(c,4,A.not.lt(c,128,A.le.trans(128,65536,c,{==},lo)),(
    %Equal.sym(Bool,U32.is_lt(c,2048),False{},A.not.lt(c,2048,A.le.trans(2048,65536,c,{==},lo))) : {Bool.pick(U32,_,2,Bool.pick(U32,U32.is_lt(c,65536),3,4)) == 4 : U32}
    %Equal.sym(Bool,U32.is_lt(c,65536),False{},A.not.lt(c,65536,lo)) : {Bool.pick(U32,_,3,4) == 4 : U32}
    {==}),w)

def two(+c: U32,+r: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(Decode.two.lead(c) <> Utf8.digit(c,0n) <> r,t,n,i),+lo: {U32.is_le(128,c) == True{} : Bool},+hi: {U32.is_le(c,2047) == True{} : Bool}) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),Decode.two.lead(c)),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,2),Ref.w.cp(c,acc),key,stack}) : Array<U32> & Ref.Sb}:
  +a = Decode.two.lead(c)
  +b = Utf8.digit(c,0n)
  +valid : {Model.width(Ref.utf8.n(a,b,256,256)) == 2 : U32} =
    Equal.cong(Ref.Cp,U32,Model.width,Ref.utf8.n(a,b,256,256),Ref.Cp{c,2},Point.two(c,256,256,lo,hi))
  %Equal.sym(Ref.W,Ref.w.cp(c,acc),Writer.feed(a <> b <> Nil{},acc),w2(c,lo,hi,acc)) :
    {Ref.esc.b(False{},(Tree.reify(U32,t),a),n,i,acc,key,stack) == (Tree.reify(U32,t),Ref.BEsc{U32.add(i,2),_,key,stack}) : Array<U32> & Ref.Sb}
  Packed.u8.two(Config.Loose{},a,b,r,t,n,i,acc,key,stack,cur,Packed.two.ok(Ref.utf8.ok2(a,b),a,b,{==},valid))

def three_checked(+a: U32,+b: U32,+c: U32,+r: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,cur: Scan.Cur(a <> b <> c <> r,t,n,i),
    test: {Ref.utf8.ok2(a,b) == False{} : Bool} & {Ref.utf8.ok3(a,b,c) == True{} : Bool}) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),a),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,3),Writer.feed(a <> b <> c <> Nil{},acc),key,stack}) : Array<U32> & Ref.Sb}:
  (no,yes) = test
  Packed.u8.k3(Config.Loose{},a,b,c,r,t,n,i,acc,key,stack,cur,no,yes)

def three(+c: U32,+r: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(Decode.three.lead(c) <> Utf8.digit(c,6n) <> Utf8.digit(c,0n) <> r,t,n,i),
    +lo: {U32.is_le(2048,c) == True{} : Bool},+hi: {U32.is_le(c,65535) == True{} : Bool},
    sc: {Bool.or(U32.is_le(c,55295),U32.is_le(57344,c)) == True{} : Bool}) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),Decode.three.lead(c)),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,3),Ref.w.cp(c,acc),key,stack}) : Array<U32> & Ref.Sb}:
  +a = Decode.three.lead(c)
  +b = Utf8.digit(c,6n)
  +d = Utf8.digit(c,0n)
  +valid : {Model.width(Ref.utf8.n(a,b,d,256)) == 3 : U32} =
    Equal.cong(Ref.Cp,U32,Model.width,Ref.utf8.n(a,b,d,256),Ref.Cp{c,3},Point.three(c,256,lo,hi,sc))
  %Equal.sym(Ref.W,Ref.w.cp(c,acc),Writer.feed(a <> b <> d <> Nil{},acc),w3(c,lo,hi,acc)) :
    {Ref.esc.b(False{},(Tree.reify(U32,t),a),n,i,acc,key,stack) == (Tree.reify(U32,t),Ref.BEsc{U32.add(i,3),_,key,stack}) : Array<U32> & Ref.Sb}
  three_checked(a,b,d,r,t,n,i,acc,key,stack,cur,Packed.three.ok(Ref.utf8.ok2(a,b),Ref.utf8.ok3(a,b,d),a,b,d,{==},{==},valid))

def four_checked(+a: U32,+b: U32,+c: U32,+d: U32,+r: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,cur: Scan.Cur(a <> b <> c <> d <> r,t,n,i),
    test: {Ref.utf8.ok2(a,b) == False{} : Bool} & {Ref.utf8.ok3(a,b,c) == False{} : Bool} & {Ref.utf8.ok4(a,b,c,d) == True{} : Bool}) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),a),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,4),Writer.feed(a <> b <> c <> d <> Nil{},acc),key,stack}) : Array<U32> & Ref.Sb}:
  (n2,n3,yes) = test
  Packed.u8.k4(Config.Loose{},a,b,c,d,r,t,n,i,acc,key,stack,cur,n2,n3,yes)

def four(+c: U32,+r: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(Decode.four.lead(c) <> Utf8.digit(c,12n) <> Utf8.digit(c,6n) <> Utf8.digit(c,0n) <> r,t,n,i),
    +lo: {U32.is_le(65536,c) == True{} : Bool},hi: {U32.is_le(c,1114111) == True{} : Bool}) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),Decode.four.lead(c)),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,4),Ref.w.cp(c,acc),key,stack}) : Array<U32> & Ref.Sb}:
  +a = Decode.four.lead(c)
  +b = Utf8.digit(c,12n)
  +d = Utf8.digit(c,6n)
  +e = Utf8.digit(c,0n)
  +valid : {Model.width(Ref.utf8.n(a,b,d,e)) == 4 : U32} =
    Equal.cong(Ref.Cp,U32,Model.width,Ref.utf8.n(a,b,d,e),Ref.Cp{c,4},Point.four(c,lo,hi))
  %Equal.sym(Ref.W,Ref.w.cp(c,acc),Writer.feed(a <> b <> d <> e <> Nil{},acc),w4(c,lo,acc)) :
    {Ref.esc.b(False{},(Tree.reify(U32,t),a),n,i,acc,key,stack) == (Tree.reify(U32,t),Ref.BEsc{U32.add(i,4),_,key,stack}) : Array<U32> & Ref.Sb}
  four_checked(a,b,d,e,r,t,n,i,acc,key,stack,cur,Packed.four.ok(Ref.utf8.ok2(a,b),Ref.utf8.ok3(a,b,d),Ref.utf8.ok4(a,b,d,e),a,b,d,e,{==},{==},{==},valid))
