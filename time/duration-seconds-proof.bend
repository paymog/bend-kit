import Base
import ../lemmas/word-arithmetic-proof.bend as Ring
import bend-kit-int@0.3.0.0/int.bend as I
import ./word64-proof.bend as B64

def assoc(+a: I.I64,+b: I.I64,+c: I.I64) -> {I.I64.add(I.I64.add(a,b),c) == I.I64.add(a,I.I64.add(b,c)) : I.I64}:
  +x = B64.bits(a)
  +y = B64.bits(b)
  +z = B64.bits(c)
  +l = I.I64.add(I.I64.add(a,b),c)
  +r = I.I64.add(a,I.I64.add(b,c))
  B64.by_bits(l,r,
    (%Equal.sym(Word(64n),B64.bits(l),Word.add(64n,B64.bits(I.I64.add(a,b)),z),B64.add(I.I64.add(a,b),c)) : {_ == B64.bits(r) : Word(64n)};
     %Equal.sym(Word(64n),B64.bits(I.I64.add(a,b)),Word.add(64n,x,y),B64.add(a,b)) : {Word.add(64n,_,z) == B64.bits(r) : Word(64n)};
     %Equal.sym(Word(64n),B64.bits(r),Word.add(64n,x,B64.bits(I.I64.add(b,c))),B64.add(a,I.I64.add(b,c))) : {Word.add(64n,Word.add(64n,x,y),z) == _ : Word(64n)};
     %Equal.sym(Word(64n),B64.bits(I.I64.add(b,c)),Word.add(64n,y,z),B64.add(b,c)) : {Word.add(64n,Word.add(64n,x,y),z) == Word.add(64n,x,_) : Word(64n)};
     Ring.assoc.word(64n,x,y,z)))

def comm(+a: I.I64,+b: I.I64) -> {I.I64.add(a,b) == I.I64.add(b,a) : I.I64}:
  +x = B64.bits(a)
  +y = B64.bits(b)
  B64.by_bits(I.I64.add(a,b),I.I64.add(b,a),
    Equal.trans(Word(64n),B64.bits(I.I64.add(a,b)),Word.add(64n,x,y),B64.bits(I.I64.add(b,a)),B64.add(a,b),
      Equal.trans(Word(64n),Word.add(64n,x,y),Word.add(64n,y,x),B64.bits(I.I64.add(b,a)),Ring.comm.word(64n,x,y),
        Equal.sym(Word(64n),B64.bits(I.I64.add(b,a)),Word.add(64n,y,x),B64.add(b,a)))))
