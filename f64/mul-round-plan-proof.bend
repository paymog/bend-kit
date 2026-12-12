import Base
import ./f64.bend as F
import ./mul-round-radix-proof.bend as Radix
import ./mul-round-scale-proof.bend as Scale
import ./round-forward-pack-proof.bend as Pack
import ./round-forward-kept-proof.bend as Kept
import ./round-forward-finite-cases-proof.bend as Cases
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-estimate-room-proof.bend as Pow
import ./decimal-cache-product-interval-proof.bend as Cast
import ./round-increment-proof.bend as Inc
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word_rank(+base: Nat,+a: U32,+p: Nat,+m: Nat,rank: {U32.to_nat(a) == p : Nat},value: {Nat.mul(p,base) == m : Nat}) ->
    {Inc.decode(base,F.W2{a,0}) == m : Nat}:
  +x = Nat.mul(U32.to_nat(a),base)
  +y = Nat.mul(p,base)
  Equal.trans(Nat,Inc.decode(base,F.W2{a,0}),x,m,N.add_zero(x),
    Equal.trans(Nat,x,y,m,Equal.cong(Nat,Nat,t => Nat.mul(t,base),U32.to_nat(a),p,rank),value))

def predecessor(+n: Nat,pos: N.lt(0n,n)) -> {1n+Nat.sub(n,1n) == n : Nat}:
  N.add_sub_of_le(1n,n,N.succ_le_of_lt(0n,n,pos))

def coefficient(+n: Nat,pos: N.lt(0n,n)) -> N.le(Nat.sub(n,1n),n):
  +q = Nat.sub(n,1n)
  +eq = Equal.trans(Nat,Nat.add(q,1n),1n+q,n,N.add_comm(q,1n),predecessor(n,pos))
  Cast.le_right_at(q,Nat.add(q,1n),n,eq,N.le_add_right(q,1n))

def twice_rank(+a: Nat,+b: Nat,+x: Nat,+y: Nat,ae: {L.pow2(a) == x : Nat},be: {L.pow2(b) == y : Nat},step: {1n+a == b : Nat}) ->
    {Nat.double(x) == y : Nat}:
  +p = L.pow2(a)
  +q = L.pow2(b)
  Equal.trans(Nat,Nat.double(x),Nat.double(p),y,Equal.cong(Nat,Nat,Nat.double,x,p,Equal.sym(Nat,p,x,ae)),
    Equal.trans(Nat,Nat.double(p),q,y,Equal.cong(Nat,Nat,L.pow2,1n+a,b,step),be))

def plan(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+op: Nat,
    half_word: Replay.Half<half>,layout: Radix.Layout<base,radix,half,limb,cap>,exps: Scale.Scale<bias,mid,64n,63n,zp,op>) ->
    Pack.Plan<base,half,radix,limb,cap,bias,mid,64n,63n,zp,Nat.sub(L.pow2(54n),1n),op>:
  Radix.Layout{+word,digit,square,block,_,+bp,rp,hp,+twice,_,_,cut,+limb_power,room,norm_limit,cap_power,cap_rank} = layout
  Scale.Scale{split,stride,steps,position,floor,+zero_scale,sub_scale,overflow_edge,overflow_scale,pred,tie} = exps
  +hidden_limb = L.pow2(20n)
  +hidden = L.pow2(52n)
  +full = L.pow2(53n)
  +twice_full = L.pow2(54n)
  +coef = Nat.sub(twice_full,1n)
  +last = Nat.sub(full,1n)
  +hidden_cut : {U32.to_nat(1048576) == hidden_limb : Nat} = Field.shln_one_nat(20n,{==})
  +next_word = Equal.trans(Nat,U32.to_nat(2097152),L.pow2(21n),Nat.double(hidden_limb),Field.shln_one_nat(21n,{==}),{==})
  +small = Radix.product_power(20n,32n,52n,hidden_limb,base,{==},{==},word)
  +full_power = Radix.product_power(21n,32n,53n,limb,base,{==},limb_power,word)
  +hidden_scale = Equal.sym(Nat,hidden,Nat.mul(hidden_limb,base),small)
  +full_rank = Equal.sym(Nat,full,Nat.mul(limb,base),full_power)
  +hidden_full = word_rank(base,1048576,hidden_limb,hidden,hidden_cut,hidden_scale)
  +full_bits = word_rank(base,2097152,limb,full,cut,full_rank)
  +bottom = Pow.split_power(52n,64n,116n,{==})
  +top = Equal.trans(Nat,Nat.mul(full,L.pow2(64n)),L.pow2(117n),cap,Pow.split_power(53n,64n,117n,{==}),cap_power)
  +spread = twice_rank(52n,53n,hidden,full,{==},{==},{==})
  +coef_rank = Equal.trans(Nat,1n+coef,twice_full,Nat.double(full),predecessor(twice_full,Field.pow2_pos(54n)),
    Equal.sym(Nat,Nat.double(full),twice_full,twice_rank(53n,54n,full,twice_full,{==},{==},{==})))
  +fmt = Kept.Format{Cases.Basis{word,digit,square,rp},bp,twice,hidden_cut,next_word,hidden_full,bottom,floor,split,stride,steps,position,
    zero_scale,sub_scale,overflow_edge,overflow_scale,coefficient(twice_full,Field.pow2_pos(54n))}
  Pack.Plan{hidden,full,last,fmt,Field.pow2_pos(52n),word,bp,hp,twice,half_word,cut,limb_power,room,cap_rank,
    Equal.sym(Nat,L.pow2(64n),Wide.square(base),block),hidden_limb,hidden_cut,hidden_scale,bottom,top,full_rank,full_bits,
    predecessor(full,Field.pow2_pos(53n)),spread,coef_rank,pred,tie,zero_scale,{==}}
