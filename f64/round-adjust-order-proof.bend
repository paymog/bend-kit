import Base
import ./f64.bend as F
import ./compare-total-proof.bend as C
import ./trunc-direction-proof.bend as D
import ./round-rank-proof.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N

def mag(+a: U32, +b: U32, +c: U32, +d: U32,
    h: N.lt(R.rank(F.F64{a,b}),R.rank(F.F64{c,d}))) -> {F.F64.lt.mag(a,b,c,d) == True{} : Bool}:
  Equal.trans(Bool,F.F64.lt.mag(a,b,c,d),Nat.is_lt(R.rank(F.F64{a,b}),R.rank(F.F64{c,d})),True{},R.ordered(a,b,c,d),h)

def positive(+a: U32, +b: U32, +c: U32, +d: U32,
    sa: {D.neg(a) == False{} : Bool}, sc: {D.neg(c) == False{} : Bool},
    na: {F.F64.is_nan(F.F64{a,b}) == False{} : Bool}, nc: {F.F64.is_nan(F.F64{c,d}) == False{} : Bool},
    h: N.lt(R.rank(F.F64{a,b}),R.rank(F.F64{c,d}))) -> {F.F64.is_le(F.F64{a,b},F.F64{c,d}) == True{} : Bool}:
  +e : {F.F64.lt.sign(D.neg(a),D.neg(c),a,b,c,d) == True{} : Bool} =
    (%Equal.sym(Bool,D.neg(a),False{},sa) : {F.F64.lt.sign(_,D.neg(c),a,b,c,d) == True{} : Bool};
     %Equal.sym(Bool,D.neg(c),False{},sc) : {F.F64.lt.sign(False{},_,a,b,c,d) == True{} : Bool};
     mag(a,b,c,d,h))
  C.non_nan_forward(a,b,c,d,na,nc,Inl{e})

def negative(+a: U32, +b: U32, +c: U32, +d: U32,
    sa: {D.neg(a) == True{} : Bool}, sc: {D.neg(c) == True{} : Bool},
    na: {F.F64.is_nan(F.F64{a,b}) == False{} : Bool}, nc: {F.F64.is_nan(F.F64{c,d}) == False{} : Bool},
    h: N.lt(R.rank(F.F64{a,b}),R.rank(F.F64{c,d}))) -> {F.F64.is_le(F.F64{c,d},F.F64{a,b}) == True{} : Bool}:
  +e : {F.F64.lt.sign(D.neg(c),D.neg(a),c,d,a,b) == True{} : Bool} =
    (%Equal.sym(Bool,D.neg(c),True{},sc) : {F.F64.lt.sign(_,D.neg(a),c,d,a,b) == True{} : Bool};
     %Equal.sym(Bool,D.neg(a),True{},sa) : {F.F64.lt.sign(True{},_,c,d,a,b) == True{} : Bool};
     mag(a,b,c,d,h))
  C.non_nan_forward(c,d,a,b,nc,na,Inl{e})
