import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./trunc-proof.bend as T
import ./trunc-integral-proof.bend as I
import ./trunc-direction-proof.bend as D
import ./trunc-order-bits.bend as B
import ./high-order-proof.bend as H
import ./compare-total-proof.bend as C
import ../bits/field-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def lower() -> F.F64:
  F.F64.neg(F.F64.one())

def upper() -> F.F64:
  F.F64.one()

def signed_zero(s: Bool) -> F.F64:
  F.F64{U32{I.sign_only(s,31n)},0}

def sign_bit(+hi: U32) -> {U32.is_ge(hi,2147483648) == B.top(31n,W.word(hi)) : Bool}:
  match hi:
    case U32{+w}:
      Equal.trans(Bool,D.neg(U32{w}),U32.is_le(2147483648,U32{w}),B.top(31n,w),B.ge_as_le(U32{w},2147483648),B.sign_ge(31n,w))

def trunc_small(+a: U32, +x: U32, nn: {F.F64.is_nan(F.F64{a,x}) == False{} : Bool},
    h: N.lt(M.exponent(a),1023n)) -> {F.F64.trunc(F.F64{a,x}) == signed_zero(D.neg(a)) : F.F64}:
  %Equal.sym(F.F64,F.F64.trunc(F.F64{a,x}),M.truncate(F.F64{a,x}),T.exact(F.F64{a,x},nn)) : {_ == signed_zero(D.neg(a)) : F.F64}
  %Equal.sym(Bool,Nat.is_lt(M.exponent(a),1023n),True{},h) : {M.choose(_,M.exponent(a),a,x) == signed_zero(D.neg(a)) : F.F64}
  %Equal.sym(Bool,D.neg(a),B.top(31n,W.word(a)),sign_bit(a)) : {M.choose(True{},M.exponent(a),a,x) == signed_zero(_) : F.F64}
  Equal.cong(Word(32n),F.F64,w => F.F64{U32{w},0},W.clear_low(32n,31n,W.word(a)),I.sign_only(B.top(31n,W.word(a)),31n),I.keep_only_sign(31n,W.word(a)))

def zero_nn(s: Bool) -> {F.F64.is_nan(signed_zero(s)) == False{} : Bool}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def add_lower(s: Bool) -> {F.F64.add(signed_zero(s),lower()) == lower() : F.F64}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def add_upper(s: Bool) -> {F.F64.add(signed_zero(s),upper()) == upper() : F.F64}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def mag_lt(+a: U32, +x: U32, +b: U32, +y: U32, h: {U32.is_lt(a,b) == True{} : Bool}) -> {F.F64.lt.mag(a,x,b,y) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(a,b),True{},h) : {F.F64.lt.hi(_,U32.is_eq(a,b),x,y) == True{} : Bool}
  {==}

def sign_lower(s: Bool, +a: U32, +x: U32, hs: {D.neg(a) == s : Bool}, h: N.lt(M.exponent(a),1023n)) ->
    {F.F64.lt.sign(True{},s,F.F64.hi(lower()),0,a,x) == True{} : Bool}:
  match s:
    case False{}:
      {==}
    case True{}:
      mag_lt(a,x,F.F64.hi(lower()),0,H.lt_exp(a,F.F64.hi(lower()),hs,h))

def sign_upper(s: Bool, +a: U32, +x: U32, hs: {D.neg(a) == s : Bool}, h: N.lt(M.exponent(a),1023n)) ->
    {F.F64.lt.sign(s,False{},a,x,F.F64.hi(upper()),0) == True{} : Bool}:
  match s:
    case False{}:
      mag_lt(a,x,F.F64.hi(upper()),0,H.lt_exp(a,F.F64.hi(upper()),hs,h))
    case True{}:
      {==}

def less_bound(+a: U32, +x: U32, nn: {F.F64.is_nan(F.F64{a,x}) == False{} : Bool}, h: N.lt(M.exponent(a),1023n)) ->
    {F.F64.is_lt(lower(),F.F64{a,x}) == True{} : Bool}:
  %Equal.sym(Bool,F.F64.is_nan(F.F64{a,x}),False{},nn) : {F.F64.lt.nan(False{},_,F.F64.hi(lower()),0,a,x) == True{} : Bool}
  sign_lower(D.neg(a),a,x,{==},h)

def upper_zero(z: Bool, +a: U32, +x: U32, h: {F.F64.lt.sign(D.neg(a),False{},a,x,F.F64.hi(upper()),0) == True{} : Bool}) ->
    {F.F64.lt.zero(z,False{},a,x,F.F64.hi(upper()),0) == True{} : Bool}:
  match z:
    case True{}:
      h
    case False{}:
      h

def greater_bound(+a: U32, +x: U32, nn: {F.F64.is_nan(F.F64{a,x}) == False{} : Bool}, h: N.lt(M.exponent(a),1023n)) ->
    {F.F64.is_lt(F.F64{a,x},upper()) == True{} : Bool}:
  %Equal.sym(Bool,F.F64.is_nan(F.F64{a,x}),False{},nn) : {F.F64.lt.nan(_,False{},a,x,F.F64.hi(upper()),0) == True{} : Bool}
  upper_zero(F.F64.zero.bits(a,x),a,x,sign_upper(D.neg(a),a,x,{==},h))

def le_of_lt(+a: F.F64, +b: F.F64, h: {F.F64.is_lt(a,b) == True{} : Bool}) -> {F.F64.is_le(a,b) == True{} : Bool}:
  %Equal.sym(Bool,F.F64.is_lt(a,b),True{},h) : {Bool.or(_,F.F64.is_eq(a,b)) == True{} : Bool}
  {==}

def floor_bound(go: Bool, +s: Bool, +v: F.F64, nn: {F.F64.is_nan(v) == False{} : Bool},
    adj: {F.F64.is_lt(v,signed_zero(s)) == go : Bool}, lt: {F.F64.is_lt(lower(),v) == True{} : Bool}) ->
    {F.F64.is_le(F.integral.adjust(go,signed_zero(s),lower()),v) == True{} : Bool}:
  match go:
    case False{}:
      C.of_not_reverse(signed_zero(s),v,zero_nn(s),nn,adj)
    case True{}:
      %Equal.sym(F.F64,F.F64.add(signed_zero(s),lower()),lower(),add_lower(s)) : {F.F64.is_le(_,v) == True{} : Bool}
      le_of_lt(lower(),v,lt)

def ceil_bound(go: Bool, +s: Bool, +v: F.F64, nn: {F.F64.is_nan(v) == False{} : Bool},
    adj: {F.F64.is_lt(signed_zero(s),v) == go : Bool}, lt: {F.F64.is_lt(v,upper()) == True{} : Bool}) ->
    {F.F64.is_le(v,F.integral.adjust(go,signed_zero(s),upper())) == True{} : Bool}:
  match go:
    case False{}:
      C.of_not_reverse(v,signed_zero(s),nn,zero_nn(s),adj)
    case True{}:
      %Equal.sym(F.F64,F.F64.add(signed_zero(s),upper()),upper(),add_upper(s)) : {F.F64.is_le(v,_) == True{} : Bool}
      le_of_lt(v,upper(),lt)

def bounds(+a: U32, +x: U32, +nn: {F.F64.is_nan(F.F64{a,x}) == False{} : Bool}, +h: N.lt(M.exponent(a),1023n)) ->
    {F.F64.is_le(F.F64.floor(F.F64{a,x}),F.F64{a,x}) == True{} : Bool} &
    {F.F64.is_le(F.F64{a,x},F.F64.ceil(F.F64{a,x})) == True{} : Bool}:
  +v = {F.F64{a,x} : F.F64}
  +s = D.neg(a)
  +z = signed_zero(s)
  %Equal.sym(F.F64,F.F64.trunc(v),z,trunc_small(a,x,nn,h)) :
    {F.F64.is_le(F.floor.truncated(v,_),v) == True{} : Bool} & {F.F64.is_le(v,F.ceil.truncated(v,_)) == True{} : Bool}
  (floor_bound(F.F64.is_lt(v,z),s,v,nn,{==},less_bound(a,x,nn,h)),
   ceil_bound(F.F64.is_lt(z,v),s,v,nn,{==},greater_bound(a,x,nn,h)))

def integral_lower(go: Bool, +s: Bool) ->
    {M.truncate(F.integral.adjust(go,signed_zero(s),lower())) == F.integral.adjust(go,signed_zero(s),lower()) : F.F64}:
  match go:
    case False{}:
      I.sign_only_fixed(s)
    case True{}:
      %Equal.sym(F.F64,F.F64.add(signed_zero(s),lower()),lower(),add_lower(s)) : {M.truncate(_) == _ : F.F64}
      {==}

def integral_upper(go: Bool, +s: Bool) ->
    {M.truncate(F.integral.adjust(go,signed_zero(s),upper())) == F.integral.adjust(go,signed_zero(s),upper()) : F.F64}:
  match go:
    case False{}:
      I.sign_only_fixed(s)
    case True{}:
      %Equal.sym(F.F64,F.F64.add(signed_zero(s),upper()),upper(),add_upper(s)) : {M.truncate(_) == _ : F.F64}
      {==}

def integral(+a: U32, +x: U32, nn: {F.F64.is_nan(F.F64{a,x}) == False{} : Bool}, h: N.lt(M.exponent(a),1023n)) ->
    {M.truncate(F.F64.floor(F.F64{a,x})) == F.F64.floor(F.F64{a,x}) : F.F64} &
    {M.truncate(F.F64.ceil(F.F64{a,x})) == F.F64.ceil(F.F64{a,x}) : F.F64}:
  +v = {F.F64{a,x} : F.F64}
  +s = D.neg(a)
  +z = signed_zero(s)
  %Equal.sym(F.F64,F.F64.trunc(v),z,trunc_small(a,x,nn,h)) :
    {M.truncate(F.floor.truncated(v,_)) == F.floor.truncated(v,_) : F.F64} &
    {M.truncate(F.ceil.truncated(v,_)) == F.ceil.truncated(v,_) : F.F64}
  (integral_lower(F.F64.is_lt(v,z),s),integral_upper(F.F64.is_lt(z,v),s))
