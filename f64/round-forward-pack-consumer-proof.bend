import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./decimal-nearest-proof.bend as Near
import ./decimal-pack-proof.bend as Pack
import ./round-forward-pack-route-proof.bend as Route

def move(+s: U32,+C: Nat,+D: Nat,+z: Nat,+o: Nat,+radix: Nat,+source: F.F64,+dest: F.F64,
    step: {source == dest : F.F64},proof: M.rne_with(s,C,D,z,o,radix,dest)) -> M.rne_with(s,C,D,z,o,radix,source):
  %Equal.sym(F.F64,source,dest,step) : M.rne_with(s,C,D,z,o,radix,_)
  proof

def change_choice(+s: U32,+e: U32,+w: F.W2,+source: F.F64,+raw: Bool,+keep: Bool,
    packed: {source == Near.carry_of(s,e,w,raw) : F.F64},decision: {raw == keep : Bool}) -> {source == Near.carry_of(s,e,w,keep) : F.F64}:
  Equal.trans(F.F64,source,Near.carry_of(s,e,w,raw),Near.carry_of(s,e,w,keep),packed,
    Equal.cong(Bool,F.F64,c => Near.carry_of(s,e,w,c),raw,keep,decision))

def kept(+s: U32,+e: U32,+a: U32,+b: U32,+source: F.F64,+big: Bool,+zero: Bool,+sub: Bool,
    replay: {source == Near.carry_of(s,e,F.W2{a,b},True{}) : F.F64},high: {U32.is_ge(U32.sub(e,4096),2047) == big : Bool},
    z: {Bool.and(U32.is_zero(a),U32.is_zero(b)) == zero : Bool},tiny: {U32.is_lt(a,1048576) == sub : Bool}) ->
    {source == Pack.finish(big,zero,sub,s,e,a,b) : F.F64}:
  Equal.trans(F.F64,source,F.round.pack(s,e,a,b),Pack.finish(big,zero,sub,s,e,a,b),replay,Route.select(s,e,a,b,big,zero,sub,high,z,tiny))

def bumped(+s: U32,+e: U32,+a: U32,+b: U32,+source: F.F64,+big: Bool,
    replay: {source == Near.carry_of(s,e,F.W2{a,b},False{}) : F.F64},high: {U32.is_ge(U32.sub(U32.add(e,1),4096),2047) == big : Bool}) ->
    {source == Pack.finish(big,False{},False{},s,U32.add(e,1),1048576,0) : F.F64}:
  +out = U32.add(e,1)
  Equal.trans(F.F64,source,F.round.pack(s,out,1048576,0),Pack.finish(big,False{},False{},s,out,1048576,0),replay,
    Route.select(s,out,1048576,0,big,False{},False{},high,{==},{==}))
