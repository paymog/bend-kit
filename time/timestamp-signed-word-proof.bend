import Base
import ./civil-epoch-proof.bend as E
import ./duration-seconds-proof.bend as A
import ./timestamp-decimal-proof.bend as Dec
import ./timestamp-products-proof.bend as M
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def neg(+n: Nat,w: Word(n)) -> Word(n):
  I.Int.neg(n,w)

def add_neg(+n: Nat,+w: Word(n)) -> {Word.add(n,neg(n,w),w) == Word.zero(n) : Word(n)}:
  E.restore.plus(n,Word.zero(n),w,True{})

def unique_neg(+n: Nat,+a: Word(n),+b: Word(n),e: {Word.add(n,a,b) == Word.zero(n) : Word(n)}) -> {a == neg(n,b) : Word(n)}:
  %e : {a == Word.sub(n,_,b) : Word(n)}
  Equal.sym(Word(n),Word.sub(n,Word.add(n,a,b),b),a,Dec.restore(n,a,b,False{}))

def neg_twice(+n: Nat,+a: Word(n)) -> {neg(n,neg(n,a)) == a : Word(n)}:
  Equal.sym(Word(n),a,neg(n,neg(n,a)),unique_neg(n,a,neg(n,a),
    Equal.trans(Word(n),Word.add(n,a,neg(n,a)),Word.add(n,neg(n,a),a),Word.zero(n),A.comm.word(n,a,neg(n,a)),add_neg(n,a))))

def left_zero(+n: Nat,+a: Word(n)) -> {Word.add(n,Word.zero(n),a) == a : Word(n)}:
  Equal.trans(Word(n),Word.add(n,Word.zero(n),a),Word.add(n,a,Word.zero(n)),a,A.comm.word(n,Word.zero(n),a),L.adc_zero(n,a,False{}))

def add_sub(+n: Nat,+a: Word(n),+b: Word(n)) -> {Word.add(n,a,neg(n,b)) == Word.sub(n,a,b) : Word(n)}:
  +t = Word.add(n,a,neg(n,b))
  +z = Word.zero(n)
  +c : {Word.add(n,t,b) == a : Word(n)} =
    (%Equal.sym(Word(n),Word.add(n,t,b),Word.add(n,a,Word.add(n,neg(n,b),b)),A.assoc.word(n,a,neg(n,b),b)) : {_ == a : Word(n)};
     %Equal.sym(Word(n),Word.add(n,neg(n,b),b),z,add_neg(n,b)) : {Word.add(n,a,_) == a : Word(n)};
     L.adc_zero(n,a,False{}))
  Equal.trans(Word(n),t,Word.sub(n,Word.add(n,t,b),b),Word.sub(n,a,b),
    Equal.sym(Word(n),Word.sub(n,Word.add(n,t,b),b),t,Dec.restore(n,t,b,False{})),
    Equal.cong(Word(n),Word(n),x => Word.sub(n,x,b),Word.add(n,t,b),a,c))

def same_diff(+n: Nat,+a: Word(n),+b: Word(n)) -> {Word.add(n,Word.sub(n,a,b),Word.sub(n,b,a)) == Word.zero(n) : Word(n)}:
  +u = Word.sub(n,a,b)
  +v = Word.sub(n,b,a)
  %add_sub(n,b,a) : {Word.add(n,u,_) == Word.zero(n) : Word(n)}
  %A.assoc.word(n,u,b,neg(n,a)) : { _ == Word.zero(n) : Word(n)}
  %Equal.sym(Word(n),Word.add(n,u,b),a,E.restore.plus(n,a,b,True{})) : {Word.add(n,_,neg(n,a)) == Word.zero(n) : Word(n)}
  Equal.trans(Word(n),Word.add(n,a,neg(n,a)),Word.add(n,neg(n,a),a),Word.zero(n),A.comm.word(n,a,neg(n,a)),add_neg(n,a))

def swap_diff(+n: Nat,+a: Word(n),+b: Word(n)) -> {Word.sub(n,a,b) == neg(n,Word.sub(n,b,a)) : Word(n)}:
  unique_neg(n,Word.sub(n,a,b),Word.sub(n,b,a),same_diff(n,a,b))

def mul_left_zero(+n: Nat,+a: Word(n)) -> {Word.mul(n,Word.zero(n),a) == Word.zero(n) : Word(n)}:
  +z = Word.zero(n)
  +v = Word.to_nat(n,a)
  +c = L.pow2(n)
  +x = Word.mul(n,z,a)
  L.word_to_nat_inj(n,x,z,Equal.trans(Nat,Word.to_nat(n,x),Nat.mod(Nat.mul(Word.to_nat(n,z),v),c),Word.to_nat(n,z),L.word_mul_mod(n,z,a),
    (%Equal.sym(Nat,Word.to_nat(n,z),0n,L.word_zero_nat(n)) : {Nat.mod(Nat.mul(_,v),c) == _ : Nat}; N.zero_mod(c))))

def neg_mul(+n: Nat,+a: Word(n),+b: Word(n)) -> {Word.mul(n,neg(n,a),b) == neg(n,Word.mul(n,a,b)) : Word(n)}:
  +d = neg(n,a)
  unique_neg(n,Word.mul(n,d,b),Word.mul(n,a,b),
    (%M.distrib(n,d,a,b) : {_ == Word.zero(n) : Word(n)};
     %Equal.sym(Word(n),Word.add(n,d,a),Word.zero(n),add_neg(n,a)) : {Word.mul(n,_,b) == Word.zero(n) : Word(n)};
     mul_left_zero(n,b)))
