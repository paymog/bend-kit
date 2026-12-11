import Base
import ./pure.bend as T
import ./civil-roundtrip-proof.bend as Round
import ./civil-range-proof.bend as R
import ./civil-date-proof.bend as D
import ./civil-year-proof.bend as Y
import ./civil-encode-proof.bend as Enc
import ./civil-quotient-proof.bend as Q
import ./duration-carry-proof.bend as A
import ./civil-constant-proof.bend as C
import ./civil-literals-proof.bend as Lit
import bend-mathlib@0.8.0.0/nat.bend as N

def twice1200() -> {Nat.double(1200n) == 2400n : Nat}:
  C.stretch(1024n,2048n,176n,352n,1200n,2400n,Lit.double.n1024(),{==},{==},{==})

def twice2400() -> {Nat.double(2400n) == 4800n : Nat}:
  C.stretch(2048n,4096n,352n,704n,2400n,4800n,Lit.double.n2048(),{==},{==},{==})

def twice4800() -> {Nat.double(4800n) == 9600n : Nat}:
  C.stretch(4096n,8192n,704n,1408n,4800n,9600n,Lit.double.n4096(),{==},{==},{==})

def times400() -> {Nat.mul(400n,25n) == 10000n : Nat}:
  +e = Lit.times24.compose(400n,1200n,2400n,4800n,9600n,{==},twice1200(),twice2400(),twice4800())
  Lit.scale(400n,Nat.add(400n,9600n),10000n,Lit.translated(Nat.mul(400n,24n),9600n,400n,e),{==})

def pack.value(+b: Nat,+c: Nat,+r: Nat,+p: Nat,+out: Nat,e: {Nat.mul(b,c) == p : Nat},f: {Nat.add(r,p) == out : Nat}) ->
  {A.pack(b,c,r) == out : Nat}:
  Equal.trans(Nat,A.pack(b,c,r),Nat.add(r,p),out,Equal.cong(Nat,Nat,v => Nat.add(r,v),Nat.mul(b,c),p,e),f)

def pack.top() -> {A.pack(400n,25n,399n) == 10399n : Nat}:
  pack.value(400n,25n,399n,10000n,10399n,times400(),{==})

def shifted.sum(+y: Nat,+m: Nat,+a: Nat,+out: Nat,em: {D.mshift(m) == a : Nat},e: {Nat.add(a,y) == out : Nat}) ->
  {D.shifted(y,m) == out : Nat}:
  %Equal.sym(Nat,D.mshift(m),a,em) : {Nat.add(y,_) == out : Nat}
  Equal.trans(Nat,Nat.add(y,a),Nat.add(a,y),out,N.add_comm(y,a),e)

def end.shift() -> {D.shifted(9999n,12n) == A.pack(400n,25n,399n) : Nat}:
  Equal.trans(Nat,D.shifted(9999n,12n),10399n,A.pack(400n,25n,399n),
    shifted.sum(9999n,12n,400n,10399n,{==},{==}),
    Equal.sym(Nat,A.pack(400n,25n,399n),10399n,pack.top()))

def end.era() -> {D.era(9999n,12n) == 25n : Nat}:
  +raw = D.shifted(9999n,12n)
  +pack = A.pack(400n,25n,399n)
  Equal.trans(Nat,Nat.div(raw,400n),Nat.div(pack,400n),25n,
    Equal.cong(Nat,Nat,v => Nat.div(v,400n),raw,pack,end.shift()),A.quotient(400n,25n,399n,{==}))

def end.year() -> {D.era.year(9999n,12n) == 399n : Nat}:
  +raw = D.shifted(9999n,12n)
  +pack = A.pack(400n,25n,399n)
  Equal.trans(Nat,Nat.mod(raw,400n),Nat.mod(pack,400n),399n,
    Equal.cong(Nat,Nat,v => Nat.mod(v,400n),raw,pack,end.shift()),A.remainder(400n,25n,399n,{==}))

def at.first(+base: Nat,+yr: Nat,+year: Nat,e: {Y.start(yr) == year : Nat}) ->
  {Enc.encoded(base,0n,yr,Q.start(10n)) == R.first(year) : Nat}:
  +r = R.first(Y.start(yr))
  Equal.trans(Nat,Enc.encoded(base,0n,yr,Q.start(10n)),r,R.first(year),
    pack.value(base,0n,r,0n,r,Equal.sym(Nat,0n,Nat.mul(base,0n),N.mul_zero_sym(base)),N.add_zero(r)),
    Equal.cong(Nat,Nat,v => R.first(v),Y.start(yr),year,e))

def at.last(+base: Nat,+yr: Nat,+year: Nat,e: {Y.start(yr) == year : Nat}) ->
  {Enc.encoded(base,25n,yr,305n) == A.pack(base,25n,R.last(year)) : Nat}:
  Equal.cong(Nat,Nat,v => A.pack(base,25n,R.last(v)),Y.start(yr),year,e)

def model.parts(+base: Nat,+y: U32,+m: U32,+d: U32,+era: Nat,+yr: Nat,+day: Nat,
  ex: {D.era(U32.to_nat(y),U32.to_nat(m)) == era : Nat},ey: {D.era.year(U32.to_nat(y),U32.to_nat(m)) == yr : Nat},
  ed: {D.doy(U32.to_nat(m),U32.to_nat(d)) == day : Nat}) ->
  {Round.projected(base,y,m,d) == Enc.encoded(base,era,yr,day) : Nat}:
  +x = D.era(U32.to_nat(y),U32.to_nat(m))
  +w = D.era.year(U32.to_nat(y),U32.to_nat(m))
  +z = D.doy(U32.to_nat(m),U32.to_nat(d))
  %ex : {Enc.encoded(base,x,w,z) == Enc.encoded(base,_,yr,day) : Nat}
  %ey : {Enc.encoded(base,x,w,z) == Enc.encoded(base,x,_,day) : Nat}
  %ed : {Enc.encoded(base,x,w,z) == Enc.encoded(base,x,w,_) : Nat}
  {==}

def model.first(+base: Nat,+year: Nat,e: {Y.start(399n) == year : Nat}) ->
  {Round.projected(base,0,1,1) == R.first(year) : Nat}:
  Equal.trans(Nat,Round.projected(base,0,1,1),Enc.encoded(base,0n,399n,Q.start(10n)),R.first(year),
    model.parts(base,0,1,1,0n,399n,Q.start(10n),{==},{==},{==}),at.first(base,399n,year,e))

def model.last(+base: Nat,+year: Nat,e: {Y.start(399n) == year : Nat}) ->
  {Round.projected(base,9999,12,31) == A.pack(base,25n,R.last(year)) : Nat}:
  Equal.trans(Nat,Round.projected(base,9999,12,31),Enc.encoded(base,25n,399n,305n),A.pack(base,25n,R.last(year)),
    model.parts(base,9999,12,31,25n,399n,305n,end.era(),end.year(),{==}),at.last(base,399n,year,e))

def lower(+base: Nat,+year: Nat,+u: Nat,+cap: Nat,config: Round.Settings<base,u,cap>,e: {Y.start(399n) == year : Nat}) ->
  {U32.to_nat(146037) == R.first(year) : Nat}:
  +z = Round.projected(base,0,1,1)
  +native = T.Date.to_z(T.Date{0,1,1})
  +known : {native == 146037 : U32} = {==}
  Equal.trans(Nat,U32.to_nat(146037),U32.to_nat(native),R.first(year),
    Equal.cong(U32,Nat,U32.to_nat,146037,native,Equal.sym(U32,native,146037,known)),
    Equal.trans(Nat,U32.to_nat(native),z,R.first(year),Round.encode(0,1,1,base,u,cap,config,D.valid(0,1,1,{==})),model.first(base,year,e)))

def upper(+base: Nat,+year: Nat,+u: Nat,+cap: Nat,config: Round.Settings<base,u,cap>,e: {Y.start(399n) == year : Nat}) ->
  {U32.to_nat(3798461) == A.pack(base,25n,R.last(year)) : Nat}:
  +z = Round.projected(base,9999,12,31)
  +native = T.Date.to_z(T.Date{9999,12,31})
  +known : {native == 3798461 : U32} = {==}
  Equal.trans(Nat,U32.to_nat(3798461),U32.to_nat(native),A.pack(base,25n,R.last(year)),
    Equal.cong(U32,Nat,U32.to_nat,3798461,native,Equal.sym(U32,native,3798461,known)),
    Equal.trans(Nat,U32.to_nat(native),z,A.pack(base,25n,R.last(year)),Round.encode(9999,12,31,base,u,cap,config,D.valid(9999,12,31,{==})),model.last(base,year,e)))
