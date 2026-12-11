import Base
import ./timestamp-signed-word-proof.bend as R
import ./timestamp-decimal-proof.bend as Dec
import ./timestamp-products-proof.bend as P
import ./duration-seconds-proof.bend as A
import ./civil-epoch-proof.bend as E
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def packed(+n: Nat,+q: Word(n),+b: Word(n),r: Word(n)) -> Word(n):
  Word.add(n,Word.mul(n,q,b),r)

def from_subday(+n: Nat,+a: Word(n),+q: Word(n),+b: Word(n),+r: Word(n),+s: Word(n),+one: Word(n),
  e: {Word.add(n,q,one) == a : Word(n)},dr: {Word.add(n,r,s) == b : Word(n)},one_b: {Word.mul(n,one,b) == b : Word(n)}) ->
  {Word.add(n,packed(n,q,b,r),s) == Word.mul(n,a,b) : Word(n)}:
  +p = Word.mul(n,q,b)
  %Equal.sym(Word(n),Word.add(n,packed(n,q,b,r),s),Word.add(n,p,Word.add(n,r,s)),A.assoc.word(n,p,r,s)) : {_ == Word.mul(n,a,b) : Word(n)}
  %Equal.sym(Word(n),Word.add(n,r,s),b,dr) : {Word.add(n,p,_) == Word.mul(n,a,b) : Word(n)}
  %one_b : {Word.add(n,p,_) == Word.mul(n,a,b) : Word(n)}
  %P.distrib(n,q,one,b) : {_ == Word.mul(n,a,b) : Word(n)}
  Equal.cong(Word(n),Word(n),u => Word.mul(n,u,b),Word.add(n,q,one),a,e)

def as_difference(+n: Nat,+x: Word(n),+s: Word(n),+y: Word(n),e: {Word.add(n,y,s) == x : Word(n)}) ->
  {Word.sub(n,x,s) == y : Word(n)}:
  %e : {Word.sub(n,_,s) == y : Word(n)}
  Dec.restore(n,y,s,False{})

def before_epoch(+n: Nat,+a: Word(n),+q: Word(n),+b: Word(n),+r: Word(n),+s: Word(n),+one: Word(n),
  e: {Word.add(n,q,one) == a : Word(n)},dr: {Word.add(n,r,s) == b : Word(n)},one_b: {Word.mul(n,one,b) == b : Word(n)}) ->
  {packed(n,R.neg(n,a),b,s) == R.neg(n,packed(n,q,b,r)) : Word(n)}:
  +x = Word.mul(n,a,b)
  +y = packed(n,q,b,r)
  %Equal.sym(Word(n),Word.mul(n,R.neg(n,a),b),R.neg(n,x),R.neg_mul(n,a,b)) : {Word.add(n,_,s) == R.neg(n,y) : Word(n)}
  %Equal.sym(Word(n),Word.add(n,R.neg(n,x),s),Word.add(n,s,R.neg(n,x)),A.comm.word(n,R.neg(n,x),s)) : {_ == R.neg(n,y) : Word(n)}
  %Equal.sym(Word(n),Word.add(n,s,R.neg(n,x)),Word.sub(n,s,x),R.add_sub(n,s,x)) : {_ == R.neg(n,y) : Word(n)}
  Equal.trans(Word(n),Word.sub(n,s,x),R.neg(n,Word.sub(n,x,s)),R.neg(n,y),R.swap_diff(n,s,x),
    Equal.cong(Word(n),Word(n),v => R.neg(n,v),Word.sub(n,x,s),y,as_difference(n,x,s,y,from_subday(n,a,q,b,r,s,one,e,dr,one_b))))

def subtract_one(+n: Nat,+q: Word(n),+one: Word(n),+a: Word(n),eq: {Word.add(n,q,one) == a : Word(n)}) ->
  {Word.sub(n,R.neg(n,q),one) == R.neg(n,a) : Word(n)}:
  +u = Word.sub(n,R.neg(n,q),one)
  R.unique_neg(n,u,a,(%eq : {Word.add(n,u,_) == Word.zero(n) : Word(n)};
    %A.comm.word(n,one,q) : {Word.add(n,u,_) == Word.zero(n) : Word(n)};
    %A.assoc.word(n,u,one,q) : {_ == Word.zero(n) : Word(n)};
    %Equal.sym(Word(n),Word.add(n,u,one),R.neg(n,q),E.restore.plus(n,R.neg(n,q),one,True{})) : {Word.add(n,_,q) == Word.zero(n) : Word(n)};
    R.add_neg(n,q)))

def complement(+n: Nat,+r: Word(n),+s: Word(n),+b: Word(n),eq: {Word.add(n,r,s) == b : Word(n)}) ->
  {Word.add(n,R.neg(n,r),b) == s : Word(n)}:
  %eq : {Word.add(n,R.neg(n,r),_) == s : Word(n)}
  %A.assoc.word(n,R.neg(n,r),r,s) : {_ == s : Word(n)}
  %Equal.sym(Word(n),Word.add(n,R.neg(n,r),r),Word.zero(n),R.add_neg(n,r)) : {Word.add(n,_,s) == s : Word(n)}
  R.left_zero(n,s)

def midnight(+n: Nat,+a: Word(n),+b: Word(n)) -> {packed(n,R.neg(n,a),b,Word.zero(n)) == R.neg(n,packed(n,a,b,Word.zero(n))) : Word(n)}:
  +x = Word.mul(n,a,b)
  +y = Word.mul(n,R.neg(n,a),b)
  %Equal.sym(Word(n),Word.add(n,y,Word.zero(n)),y,L.adc_zero(n,y,False{})) : {_ == R.neg(n,Word.add(n,x,Word.zero(n))) : Word(n)}
  %Equal.sym(Word(n),Word.add(n,x,Word.zero(n)),x,L.adc_zero(n,x,False{})) : {y == R.neg(n,_) : Word(n)}
  R.neg_mul(n,a,b)
