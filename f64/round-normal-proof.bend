import Base
import ./f64.bend as F

def packed(+s: U32, +e: U32, +a: U32, +b: U32,
    zeros: {U32.is_zero(a) == False{} : Bool}, normal: {U32.is_lt(a,1048576) == False{} : Bool},
    finite: {U32.is_ge(U32.sub(e,4096),2047) == False{} : Bool}) ->
    {F.round.pack(s,e,a,b) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}:
  %Equal.sym(Bool,U32.is_ge(U32.sub(e,4096),2047),False{},finite) :
    {F.round.inf(_,s,e,a,b) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  %Equal.sym(Bool,U32.is_zero(a),False{},zeros) :
    {F.round.zero(_,U32.is_zero(b),s,e,a,b) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  %Equal.sym(Bool,U32.is_lt(a,1048576),False{},normal) :
    {F.round.sub(_,s,U32.sub(e,4096),a,b) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  {==}

def retained(+s: U32, +e: U32, +a: U32, +b: U32,
    zeros: {U32.is_zero(a) == False{} : Bool}, normal: {U32.is_lt(a,1048576) == False{} : Bool},
    mask: {U32.and(a,2097151) == a : U32}, finite: {U32.is_ge(U32.sub(e,4096),2047) == False{} : Bool}) ->
    {F.round.go(s,e,F.W4{a,b,0,0},False{}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}:
  %Equal.sym(U32,U32.and(a,2097151),a,mask) : {F.round.sig(s,e,_,b,0,0,False{}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  packed(s,e,a,b,zeros,normal,finite)

def positive_nz(+a: U32, +b: U32, h: {U32.is_zero(a) == False{} : Bool}) -> {F.W4.nz(F.W4{a,b,0,0}) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_zero(a),False{},h) : {Bool.not(Bool.and(Bool.and(_,U32.is_zero(b)),True{})) == True{} : Bool}
  {==}

def already_aligned(+s: U32, +e: U32, +a: U32, +b: U32,
    +zeros: {U32.is_zero(a) == False{} : Bool}, normal: {U32.is_lt(a,1048576) == False{} : Bool},
    top: {F.clz(a) == 11 : U32}, mask: {U32.and(a,2097151) == a : U32}, finite: {U32.is_ge(U32.sub(e,4096),2047) == False{} : Bool}) ->
    {F.norm.go(F.Norm{s,e,F.W4{a,b,0,0},False{}}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}:
  +w = {F.W4{a,b,0,0} : F.W4}
  %Equal.sym(Bool,F.W4.nz(w),True{},positive_nz(a,b,zeros)) :
    {F.norm.z(_,s,e,w,False{}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  %Equal.sym(Bool,U32.is_zero(a),False{},zeros) :
    {F.norm.top(F.W4.msb.a(_,a,b,0,0),s,e,w,False{}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  %Equal.sym(U32,F.clz(a),11,top) :
    {F.norm.top(Some{U32.sub(127,_)},s,e,w,False{}) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}
  retained(s,e,a,b,zeros,normal,mask,finite)

def carry_align(+s: U32, +e: U32, finite: {U32.is_ge(U32.sub(U32.add(e,1),4096),2047) == False{} : Bool}) ->
    {F.norm.go(F.Norm{s,e,F.W4{2097152,0,0,0},False{}}) == F.F64.pack(s,U32.sub(U32.add(e,1),4096),1048576,0) : F.F64}:
  packed(s,U32.add(e,1),1048576,0,{==},{==},finite)
