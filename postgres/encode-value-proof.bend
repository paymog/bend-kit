import Base
import ./uint-proof.bend as U
import ./encode-lanes-proof.bend as E
import ../bits/field-proof.bend as F
import ../bytes/append-proof.bend as P
import bend-kit-bytes@0.3.3.3/bytes.bend as B

def one(+v: U32) -> String: SCon{Chr{B.b8(v)},SNil{}}
def push(+acc: U32,+v: U32) -> U32: U32.or(U32.shln(acc,8n),B.b8(v))

def join(+v: U32) -> {push(U32.shrn(v,8n),v) == v : U32}:
  +a = U32.shln(U32.shrn(v,8n),8n)
  +lo = U32.shrn(U32.shln(v,24n),24n)
  +e = F.high_field(8,v,{==})
  Equal.trans(U32,push(U32.shrn(v,8n),v),U32.or(lo,a),v,
    (%e : {U32.or(a,_) == U32.or(lo,a) : U32}; F.u32_or_comm(a,lo)),F.u32_recombine_left(24n,8n,v,{==}))

def octets(n: Nat,+v: U32) -> String:
  match n:
    case 0n: SNil{}
    case 1n+p: octets(p,U32.shrn(v,8n)) ++ one(v)

def word_add(s: String,+a: U32,+v: U32) -> {U.word(s ++ one(v),a) == push(U.word(s,a),v) : U32}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{c},tail}: word_add(tail,U32.or(U32.shln(a,8n),c),v)

def value(n: Nat,+v: U32,end: {E.byte_at(n,v) == 0 : U32}) -> {U.word(octets(n,v),0) == v : U32}:
  match n:
    case 0n: Equal.sym(U32,v,0,end)
    case 1n+ +p:
      +hi = U32.shrn(v,8n)
      %Equal.sym(U32,U.word(octets(p,hi) ++ one(v),0),push(U.word(octets(p,hi),0),v),word_add(octets(p,hi),0,v)) : {_ == v : U32}
      %Equal.sym(U32,U.word(octets(p,hi),0),hi,value(p,hi,end)) : {push(_,v) == v : U32}
      join(v)

def width4(+v: U32) -> {E.byte_at(4n,v) == 0 : U32}:
  +a = U32.shrn(v,8n)
  +b = U32.shrn(a,8n)
  %Equal.sym(U32,U32.shrn(b,8n),U32.shrn(a,16n),P.shrn_add(a,8n,8n)) : {U32.shrn(_,8n) == 0 : U32}
  %Equal.sym(U32,U32.shrn(a,16n),U32.shrn(v,24n),P.shrn_add(v,8n,16n)) : {U32.shrn(_,8n) == 0 : U32}
  F.shrn_shrn_zero(8n,24n,v,{==})

def value32(+v: U32) -> {U.word(E.m32(v),0) == v : U32}: value(4n,v,width4(v))

def value16(+v: U32,legal: {U32.shrn(v,16n) == 0 : U32}) -> {U.word(E.m16(v),0) == v : U32}:
  value(2n,v,Equal.trans(U32,E.byte_at(2n,v),U32.shrn(v,16n),0,P.shrn_add(v,8n,8n),legal))
