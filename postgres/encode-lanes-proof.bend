import Base
import ./codec.bend as C
import ./encode-word-proof.bend as E
import ./feed-proof.bend as F
import ../bytes/append-proof.bend as P
import ../bytes/hub-proof.bend as H
import ../lemmas/array.bend as T
import ../lemmas/perfect.bend as Z
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def trace(n: Nat,+t: T.Tree<U32>,+i: U32,+acc: String,+v: U32) -> String:
  match n:
    case 0n: acc
    case 1n+p: trace(p,t,U32.sub(i,1),SCon{Chr{v},acc},P.peek(t,U32.sub(i,1)))

def walk(n: Nat,+t: T.Tree<U32>,+i: U32,+acc: String,+v: U32) ->
  {B.to.go(n,(T.reify(U32,t),v),i,acc) == trace(n,t,i,acc,v) : String}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      +j = U32.sub(i,1)
      %Equal.sym(Array<U32> & U32,B.peek(T.reify(U32,t),j),(T.reify(U32,t),P.peek(t,j)),H.peek(t,j)) :
        {B.to.go(p,_,j,SCon{Chr{v},acc}) == trace(1n+p,t,i,acc,v) : String}
      walk(p,t,j,SCon{Chr{v},acc},P.peek(t,j))

def octets(+n: U32,+t: T.Tree<U32>) -> {F.octets(n,t) == trace(U32.to_nat(n),t,U32.sub(n,1),SNil{},P.peek(t,U32.sub(n,1))) : String}:
  +i = U32.sub(n,1)
  %Equal.sym(Array<U32> & U32,B.peek(T.reify(U32,t),i),(T.reify(U32,t),P.peek(t,i)),H.peek(t,i)) :
    {B.to.go(U32.to_nat(n),_,i,SNil{}) == trace(U32.to_nat(n),t,i,SNil{},P.peek(t,i)) : String}
  walk(U32.to_nat(n),t,i,SNil{},P.peek(t,i))

def byte(+v: U32) -> {F.octets(1,E.byte_tree(v)) == SCon{Chr{B.b8(v)},SNil{}} : String}:
  +t = E.byte_tree(v)
  %Equal.sym(String,F.octets(1,t),trace(1n,t,0,SNil{},P.peek(t,0)),octets(1,t)) : {_ == SCon{Chr{B.b8(v)},SNil{}} : String}
  Equal.cong(U32,String,x => SCon{Chr{x},SNil{}},P.peek(t,0),B.b8(v),P.poke_same(E.seed(),0,v))

def byte_at(k: Nat,+v: U32) -> U32:
  match k:
    case 0n: v
    case 1n+p: byte_at(p,U32.shrn(v,8n))

def m16(+v: U32) -> String: SCon{Chr{B.b8(byte_at(1n,v))},SCon{Chr{B.b8(v)},SNil{}}}
def m32(+v: U32) -> String: SCon{Chr{B.b8(byte_at(3n,v))},SCon{Chr{B.b8(byte_at(2n,v))},m16(v)}}

def distinct(+a: Nat,+b: Nat,lt: N.lt(a,b),e: {a == b : Nat}) -> Empty:
  Z.ft(Equal.trans(Bool,False{},Nat.is_lt(a,b),True{},
    Equal.sym(Bool,Nat.is_lt(a,b),False{},N.not_lt_of_le(b,a,(%e : N.le(_,a); N.le_refl(a)))),lt))

def word2(+v: U32) -> {F.octets(2,E.big_tree(2,v)) == m16(v) : String}:
  +s = E.seed()
  +last = P.poke(s,1,v)
  +w = byte_at(1n,v)
  +t = E.big_tree(2,v)
  %Equal.sym(String,F.octets(2,t),trace(2n,t,1,SNil{},P.peek(t,1)),octets(2,t)) : {_ == m16(v) : String}
  %Equal.sym(U32,P.peek(t,1),P.peek(last,1),P.poke_other_lane(last,0,1,w,{==},e => distinct(0n,1n,{==},e))) :
    {SCon{Chr{P.peek(t,0)},SCon{Chr{_},SNil{}}} == m16(v) : String}
  %Equal.sym(U32,P.peek(last,1),B.b8(v),P.poke_same(s,1,v)) : {SCon{Chr{P.peek(t,0)},SCon{Chr{_},SNil{}}} == m16(v) : String}
  Equal.cong(U32,String,x => SCon{Chr{x},SCon{Chr{B.b8(v)},SNil{}}},P.peek(t,0),B.b8(w),P.poke_same(last,0,w))

def lane0(+v: U32) -> {P.peek(E.big_tree(4,v),0) == B.b8(byte_at(3n,v)) : U32}:
  +s = P.poke(P.poke(P.poke(E.seed(),3,v),2,byte_at(1n,v)),1,byte_at(2n,v))
  P.poke_same(s,0,byte_at(3n,v))

def lane1(+v: U32) -> {P.peek(E.big_tree(4,v),1) == B.b8(byte_at(2n,v)) : U32}:
  +s = P.poke(P.poke(E.seed(),3,v),2,byte_at(1n,v))
  +t = P.poke(s,1,byte_at(2n,v))
  %Equal.sym(U32,P.peek(E.big_tree(4,v),1),P.peek(t,1),P.poke_other_lane(t,0,1,byte_at(3n,v),{==},e => distinct(0n,1n,{==},e))) : {_ == B.b8(byte_at(2n,v)) : U32}
  P.poke_same(s,1,byte_at(2n,v))

def lane2(+v: U32) -> {P.peek(E.big_tree(4,v),2) == B.b8(byte_at(1n,v)) : U32}:
  +s = P.poke(E.seed(),3,v)
  +t = P.poke(s,2,byte_at(1n,v))
  +u = P.poke(t,1,byte_at(2n,v))
  %Equal.sym(U32,P.peek(E.big_tree(4,v),2),P.peek(u,2),P.poke_other_lane(u,0,2,byte_at(3n,v),{==},e => distinct(0n,2n,{==},e))) : {_ == B.b8(byte_at(1n,v)) : U32}
  %Equal.sym(U32,P.peek(u,2),P.peek(t,2),P.poke_other_lane(t,1,2,byte_at(2n,v),{==},e => distinct(1n,2n,{==},e))) : {_ == B.b8(byte_at(1n,v)) : U32}
  P.poke_same(s,2,byte_at(1n,v))

def lane3(+v: U32) -> {P.peek(E.big_tree(4,v),3) == B.b8(v) : U32}:
  +s = P.poke(E.seed(),3,v)
  +t = P.poke(s,2,byte_at(1n,v))
  +u = P.poke(t,1,byte_at(2n,v))
  %Equal.sym(U32,P.peek(E.big_tree(4,v),3),P.peek(u,3),P.poke_other_lane(u,0,3,byte_at(3n,v),{==},e => distinct(0n,3n,{==},e))) : {_ == B.b8(v) : U32}
  %Equal.sym(U32,P.peek(u,3),P.peek(t,3),P.poke_other_lane(t,1,3,byte_at(2n,v),{==},e => distinct(1n,3n,{==},e))) : {_ == B.b8(v) : U32}
  %Equal.sym(U32,P.peek(t,3),P.peek(s,3),P.poke_other_lane(s,2,3,byte_at(1n,v),{==},e => distinct(2n,3n,{==},e))) : {_ == B.b8(v) : U32}
  P.poke_same(E.seed(),3,v)

def string4(+a: U32,+b: U32,+c: U32,+d: U32) -> String:
  SCon{Chr{a},SCon{Chr{b},SCon{Chr{c},SCon{Chr{d},SNil{}}}}}

def word4(+v: U32) -> {F.octets(4,E.big_tree(4,v)) == m32(v) : String}:
  +t = E.big_tree(4,v)
  +a = P.peek(t,0)
  +b = P.peek(t,1)
  +c = P.peek(t,2)
  +d = P.peek(t,3)
  %Equal.sym(String,F.octets(4,t),trace(4n,t,3,SNil{},d),octets(4,t)) : {_ == m32(v) : String}
  %Equal.sym(U32,a,B.b8(byte_at(3n,v)),lane0(v)) : {string4(_,b,c,d) == m32(v) : String}
  %Equal.sym(U32,b,B.b8(byte_at(2n,v)),lane1(v)) : {string4(B.b8(byte_at(3n,v)),_,c,d) == m32(v) : String}
  %Equal.sym(U32,c,B.b8(byte_at(1n,v)),lane2(v)) : {string4(B.b8(byte_at(3n,v)),B.b8(byte_at(2n,v)),_,d) == m32(v) : String}
  %Equal.sym(U32,d,B.b8(v),lane3(v)) : {string4(B.b8(byte_at(3n,v)),B.b8(byte_at(2n,v)),B.b8(byte_at(1n,v)),_) == m32(v) : String}
  {==}
