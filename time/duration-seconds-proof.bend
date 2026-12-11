import Base
import ../lemmas/word-arithmetic-proof.bend as Ring
import bend-kit-int@0.2.0.0/int.bend as I

def assoc(+a: I.I64,+b: I.I64,+c: I.I64) -> {I.I64.add(I.I64.add(a,b),c) == I.I64.add(a,I.I64.add(b,c)) : I.I64}:
  match a b c:
    case I.I64{+x} I.I64{+y} I.I64{+z}:
      Equal.cong(Word(64n),I.I64,v => I.I64{v},Word.add(64n,Word.add(64n,x,y),z),Word.add(64n,x,Word.add(64n,y,z)),Ring.assoc.word(64n,x,y,z))

def comm(+a: I.I64,+b: I.I64) -> {I.I64.add(a,b) == I.I64.add(b,a) : I.I64}:
  match a b:
    case I.I64{+x} I.I64{+y}:
      Equal.cong(Word(64n),I.I64,v => I.I64{v},Word.add(64n,x,y),Word.add(64n,y,x),Ring.comm.word(64n,x,y))
