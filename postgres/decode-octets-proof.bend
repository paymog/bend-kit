import Base
import ./encode-value-proof.bend as W
import ./encode-lanes-proof.bend as E
import ./uint-proof.bend as U
import ../bits/field-proof.bend as F
import ../bytes/lane-proof.bend as Lane
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def Low(+bits: Nat,+v: U32) -> Data: {F.low(32n,bits,F.word(v)) == F.word(v) : Word(32n)}

def reify(+x: U32) -> {U32{F.word(x)} == x : U32}:
  match x:
    case U32{w}: {==}

def octet(+v: U32) -> Low(8n,B.b8(v)):
  +e = F.and_mask_word(B.b8(v),8)
  +idem = Lane.b8_idem(v)
  Equal.trans(Word(32n),F.low(32n,8n,F.word(B.b8(v))),F.word(B.b8(B.b8(v))),F.word(B.b8(v)),
    Equal.cong(U32,Word(32n),F.word,U32{F.low(32n,8n,F.word(B.b8(v)))},B.b8(B.b8(v)),
      Equal.sym(U32,B.b8(B.b8(v)),U32{F.low(32n,8n,F.word(B.b8(v)))},e)),
    Equal.cong(U32,Word(32n),F.word,B.b8(B.b8(v)),B.b8(v),idem))

def pack_word(+a: U32,+b: U32) -> {F.word(W.push(a,b)) == Word.or(32n,F.word(B.b8(b)),F.wshl(8n,32n,F.word(a))) : Word(32n)}:
  +hi = U32.shln(a,8n)
  +lo = B.b8(b)
  %Equal.sym(U32,W.push(a,b),U32.or(lo,hi),F.u32_or_comm(hi,lo)) : {F.word(_) == Word.or(32n,F.word(lo),F.wshl(8n,32n,F.word(a))) : Word(32n)}
  Equal.trans(Word(32n),F.word(U32.or(lo,hi)),Word.or(32n,F.word(lo),F.word(hi)),Word.or(32n,F.word(lo),F.wshl(8n,32n,F.word(a))),F.word_or(lo,hi),
    Equal.cong(Word(32n),Word(32n),z => Word.or(32n,F.word(lo),z),F.word(hi),F.wshl(8n,32n,F.word(a)),F.word_shln(8n,a)))

def low_byte(+a: U32,+b: U32) -> {B.b8(W.push(a,b)) == B.b8(b) : U32}:
  +w = W.push(a,b)
  +lo = F.word(B.b8(b))
  +hi = F.word(a)
  %Equal.sym(U32,B.b8(w),U32{F.low(32n,8n,F.word(w))},F.and_mask_word(w,8)) : {_ == B.b8(b) : U32}
  %Equal.sym(Word(32n),F.word(w),Word.or(32n,lo,F.wshl(8n,32n,hi)),pack_word(a,b)) : {U32{F.low(32n,8n,_)} == B.b8(b) : U32}
  %Equal.sym(Word(32n),F.low(32n,8n,Word.or(32n,lo,F.wshl(8n,32n,hi))),F.low(32n,8n,lo),F.low_or_shift(32n,8n,8n,lo,hi,{==})) : {U32{_} == B.b8(b) : U32}
  Equal.trans(U32,U32{F.low(32n,8n,lo)},U32{lo},B.b8(b),Equal.cong(Word(32n),U32,z => U32{z},F.low(32n,8n,lo),lo,octet(b)),reify(B.b8(b)))

def high_byte(+a: U32,+b: U32,fit: Low(24n,a)) -> {U32.shrn(W.push(a,b),8n) == a : U32}:
  +v = W.push(a,b)
  +lo = F.word(B.b8(b))
  +hi = F.wshl(8n,32n,F.word(a))
  +z = F.prefix_shr_zero(B.b8(b),8,F.prefix_clean(B.b8(b),8,octet(b)))
  +lzero = Equal.trans(Word(32n),F.wshr(8n,32n,lo),F.word(U32.shrn(B.b8(b),8n)),Word.zero(32n),
    Equal.sym(Word(32n),F.word(U32.shrn(B.b8(b),8n)),F.wshr(8n,32n,lo),F.word_shrn(8n,B.b8(b))),Equal.cong(U32,Word(32n),F.word,U32.shrn(B.b8(b),8n),0,z))
  +hfit = Equal.trans(Word(32n),F.wshr(8n,32n,hi),F.low(32n,24n,F.word(a)),F.word(a),F.shr_shl(32n,8n,24n,F.word(a),{==}),fit)
  Equal.trans(U32,U32.shrn(v,8n),U32{F.word(U32.shrn(v,8n))},a,Equal.sym(U32,U32{F.word(U32.shrn(v,8n))},U32.shrn(v,8n),reify(U32.shrn(v,8n))),
  (%Equal.sym(Word(32n),F.word(U32.shrn(v,8n)),F.wshr(8n,32n,F.word(v)),F.word_shrn(8n,v)) : {U32{_} == a : U32}
  %Equal.sym(Word(32n),F.word(v),Word.or(32n,lo,hi),pack_word(a,b)) : {U32{F.wshr(8n,32n,_)} == a : U32}
  %Equal.sym(Word(32n),F.wshr(8n,32n,Word.or(32n,lo,hi)),Word.or(32n,F.wshr(8n,32n,lo),F.wshr(8n,32n,hi)),F.wshr_or(8n,32n,lo,hi)) : {U32{_} == a : U32}
  %Equal.sym(Word(32n),F.wshr(8n,32n,lo),Word.zero(32n),lzero) : {U32{Word.or(32n,_,F.wshr(8n,32n,hi))} == a : U32}
  %Equal.sym(Word(32n),F.wshr(8n,32n,hi),F.word(a),hfit) : {U32{Word.or(32n,Word.zero(32n),_)} == a : U32}
  (%F.word_or(0,a) : {U32{_} == a : U32}; Equal.trans(U32,U32{F.word(U32.or(0,a))},U32.or(0,a),a,reify(U32.or(0,a)),F.u32_zero_or(a)))))

def grow(+bits: Nat,+a: U32,+b: U32,fit: Low(bits,a)) -> Low(Nat.add(8n,bits),W.push(a,b)):
  +d = Nat.add(8n,bits)
  +lo = F.word(B.b8(b))
  +hi = F.wshl(8n,32n,F.word(a))
  +lfit = F.prefix_grow(32n,8n,d,lo,N.le_add_right(8n,bits),octet(b))
  +hfit = Equal.trans(Word(32n),F.low(32n,d,hi),F.wshl(8n,32n,F.low(32n,bits,F.word(a))),hi,
    F.low_wshl(8n,32n,bits,F.word(a)),Equal.cong(Word(32n),Word(32n),z => F.wshl(8n,32n,z),F.low(32n,bits,F.word(a)),F.word(a),fit))
  %Equal.sym(Word(32n),F.word(W.push(a,b)),Word.or(32n,lo,hi),pack_word(a,b)) : {F.low(32n,d,_) == _ : Word(32n)}
  %Equal.sym(Word(32n),F.low(32n,d,Word.or(32n,lo,hi)),Word.or(32n,F.low(32n,d,lo),F.low(32n,d,hi)),F.low_or(32n,d,lo,hi)) : {_ == Word.or(32n,lo,hi) : Word(32n)}
  %Equal.sym(Word(32n),F.low(32n,d,lo),lo,lfit) : {Word.or(32n,_,F.low(32n,d,hi)) == Word.or(32n,lo,hi) : Word(32n)}
  %Equal.sym(Word(32n),F.low(32n,d,hi),hi,hfit) : {Word.or(32n,lo,_) == Word.or(32n,lo,hi) : Word(32n)}
  {==}

def push_wire(+k: Nat,+a: U32,+b: U32,fit: Low(24n,a)) ->
  {W.octets(1n+k,W.push(a,b)) == W.octets(k,a) ++ W.one(b) : String}:
  %Equal.sym(U32,U32.shrn(W.push(a,b),8n),a,high_byte(a,b,fit)) : {W.octets(k,_) ++ W.one(W.push(a,b)) == W.octets(k,a) ++ W.one(b) : String}
  %Equal.sym(U32,B.b8(W.push(a,b)),B.b8(b),low_byte(a,b)) : {W.octets(k,a) ++ SCon{Chr{_},SNil{}} == W.octets(k,a) ++ W.one(b) : String}
  {==}

def text2(+a: U32,+b: U32) -> String: W.one(a) ++ W.one(b)
def text3(+a: U32,+b: U32,+c: U32) -> String: text2(a,b) ++ W.one(c)
def text4(+a: U32,+b: U32,+c: U32,+d: U32) -> String: text3(a,b,c) ++ W.one(d)

def pack2(+a: U32,+b: U32) -> U32: W.push(B.b8(a),b)
def pack3(+a: U32,+b: U32,+c: U32) -> U32: W.push(pack2(a,b),c)
def pack4(+a: U32,+b: U32,+c: U32,+d: U32) -> U32: W.push(pack3(a,b,c),d)

def two(+a: U32,+b: U32) -> {E.m16(pack2(a,b)) == text2(a,b) : String}:
  +v = B.b8(a)
  +narrow = F.prefix_grow(32n,8n,24n,F.word(v),{==},octet(a))
  %Equal.sym(String,W.octets(2n,pack2(a,b)),W.octets(1n,v) ++ W.one(b),push_wire(1n,v,b,narrow)) : {_ == text2(a,b) : String}
  %Equal.sym(U32,B.b8(v),v,Lane.b8_idem(a)) : {SCon{Chr{_},W.one(b)} == text2(a,b) : String}
  {==}

def three(+a: U32,+b: U32,+c: U32) -> {W.octets(3n,pack3(a,b,c)) == text3(a,b,c) : String}:
  +v = pack2(a,b)
  +narrow = F.prefix_grow(32n,16n,24n,F.word(v),{==},grow(8n,B.b8(a),b,octet(a)))
  %Equal.sym(String,W.octets(3n,pack3(a,b,c)),W.octets(2n,v) ++ W.one(c),push_wire(2n,v,c,narrow)) : {_ == text3(a,b,c) : String}
  %Equal.sym(String,W.octets(2n,v),text2(a,b),two(a,b)) : {_ ++ W.one(c) == text3(a,b,c) : String}
  {==}

def four(+a: U32,+b: U32,+c: U32,+d: U32) -> {E.m32(pack4(a,b,c,d)) == text4(a,b,c,d) : String}:
  +v = pack3(a,b,c)
  +narrow = grow(16n,pack2(a,b),c,grow(8n,B.b8(a),b,octet(a)))
  %Equal.sym(String,W.octets(4n,pack4(a,b,c,d)),W.octets(3n,v) ++ W.one(d),push_wire(3n,v,d,narrow)) : {_ == text4(a,b,c,d) : String}
  %Equal.sym(String,W.octets(3n,v),text3(a,b,c),three(a,b,c)) : {_ ++ W.one(d) == text4(a,b,c,d) : String}
  {==}

def restore2(+a: U32,+b: U32) -> {E.m16(U.word(text2(a,b),0)) == text2(a,b) : String}:
  +w = W.word_add(W.one(a),0,b)
  %Equal.sym(U32,U.word(text2(a,b),0),W.push(U.word(W.one(a),0),b),w) : {E.m16(_) == text2(a,b) : String}
  %Equal.sym(U32,U.word(W.one(a),0),B.b8(a),F.u32_zero_or(B.b8(a))) : {E.m16(W.push(_,b)) == text2(a,b) : String}
  two(a,b)

def restore4(+a: U32,+b: U32,+c: U32,+d: U32) -> {E.m32(U.word(text4(a,b,c,d),0)) == text4(a,b,c,d) : String}:
  %Equal.sym(U32,U.word(text4(a,b,c,d),0),W.push(U.word(text3(a,b,c),0),d),W.word_add(text3(a,b,c),0,d)) : {E.m32(_) == text4(a,b,c,d) : String}
  %Equal.sym(U32,U.word(text3(a,b,c),0),W.push(U.word(text2(a,b),0),c),W.word_add(text2(a,b),0,c)) : {E.m32(W.push(_,d)) == text4(a,b,c,d) : String}
  %Equal.sym(U32,U.word(text2(a,b),0),W.push(U.word(W.one(a),0),b),W.word_add(W.one(a),0,b)) : {E.m32(W.push(W.push(_,c),d)) == text4(a,b,c,d) : String}
  %Equal.sym(U32,U.word(W.one(a),0),B.b8(a),F.u32_zero_or(B.b8(a))) : {E.m32(W.push(W.push(W.push(_,b),c),d)) == text4(a,b,c,d) : String}
  four(a,b,c,d)
