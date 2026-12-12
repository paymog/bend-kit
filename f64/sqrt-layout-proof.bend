import Base
import ./sqrt-launch-proof.bend as Launch
import ./sqrt-loop-entry-proof.bend as Entry
import ./sqrt-stream-shift-proof.bend as Stream
import ./sqrt-restoring-math-proof.bend as Root
import ./mul-round-radix-proof.bend as Radix
import ./mul-round-constants-proof.bend as Known
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-fast-floor-proof.bend as Strict
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exact(+base: Nat,+half: Nat,+word: {L.pow2(32n) == base : Nat},+halfword: {L.pow2(31n) == half : Nat}) -> Launch.Layout<base,half>:
  +two_raw = Radix.product_power(32n,32n,64n,base,base,{==},word,word)
  +two = Equal.trans(Nat,L.pow2(64n),Nat.mul(base,base),Wide.square(base),two_raw,{==})
  +three_raw = Radix.product_power(64n,32n,96n,Wide.square(base),base,{==},two,word)
  +three = Equal.trans(Nat,L.pow2(96n),Nat.mul(Wide.square(base),base),Wide.cube(base),three_raw,{==})
  +wide = Radix.capacity_at(base,word,three)
  +stream_raw = Radix.product_power(96n,32n,128n,Wide.cube(base),base,{==},three,word)
  +stream = Equal.trans(Nat,L.pow2(128n),Nat.mul(Wide.cube(base),base),Stream.capacity(base),stream_raw,{==})
  +bp = Strict.lt_right_at(0n,L.pow2(32n),base,word,Field.pow2_pos(32n))
  +sp = Strict.lt_right_at(0n,L.pow2(128n),Stream.capacity(base),stream,Field.pow2_pos(128n))
  +radix = Radix.product_power(31n,32n,63n,half,base,{==},halfword,word)
  Launch.Layout{word,halfword,bp,two,three,wide,stream,sp,Entry.power_room(54n,base,half,56n,63n,{==},radix,{==})}

def square_power(+k: Nat,+p: Nat,lanes: {Nat.add(1n+k,1n+k) == p : Nat}) -> {Root.square(Nat.double(L.pow2(k))) == L.pow2(p) : Nat}:
  +x = L.pow2(1n+k)
  Equal.sym(Nat,L.pow2(p),Root.square(x),Radix.product_power(1n+k,1n+k,p,x,x,lanes,{==},{==}))

def constants(+base: Nat,+word: {L.pow2(32n) == base : Nat}) ->
    {Nat.add(U32.to_nat(4096),Nat.add(U32.to_nat(5119),54n)) == Nat.add(1077n,Nat.double(U32.to_nat(4096))) : Nat}:
  +bias = U32.to_nat(4096)
  +offset = U32.to_nat(5119)
  +p = U32.to_nat(5173)
  +x = Nat.add(bias,Nat.add(offset,54n))
  +v = Nat.add(bias,p)
  +y = U32.to_nat(9269)
  +u = Nat.add(p,bias)
  +r = Nat.add(Nat.add(1077n,bias),bias)
  +s = Nat.add(1077n,Nat.add(bias,bias))
  +t = Nat.add(1077n,Nat.double(bias))
  +a = Known.add_ranks(5119,54,5173,offset,54n,base,word,{==},{==},{==},{==},{==})
  +b = Known.add_ranks(1077,4096,5173,1077n,bias,base,word,{==},{==},{==},{==},{==})
  +c = Known.add_known(4096,5173,9269,base,word,{==},{==},{==})
  +d = Known.add_known(5173,4096,9269,base,word,{==},{==},{==})
  +lead = Equal.trans(Nat,x,v,y,Equal.cong(Nat,Nat,k => Nat.add(bias,k),Nat.add(offset,54n),p,a),c)
  +tail = Equal.trans(Nat,t,s,u,Equal.cong(Nat,Nat,k => Nat.add(1077n,k),Nat.double(bias),Nat.add(bias,bias),N.double_eq_add(bias)),
    Equal.trans(Nat,s,r,u,N.add_assoc_sym(1077n,bias,bias),Equal.cong(Nat,Nat,k => Nat.add(k,bias),Nat.add(1077n,bias),p,b)))
  Equal.trans(Nat,x,y,t,lead,Equal.sym(Nat,t,y,Equal.trans(Nat,t,u,y,tail,d)))
