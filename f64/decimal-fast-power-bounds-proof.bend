import Base
import ./f64.bend as F
import ./decimal-fallback-seed-proof.bend as Seed
import ./decimal-width-limit-proof.bend as Limit
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-fix-proof.bend as Fix
import ./decimal-power-comparison-proof.bend as Cross
import ./round-remainder-proof.bend as Rem
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def decimal87() -> {F.Big.times(87n,10,Seed.one()) == [0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2] : List<&2,U32>}:
  Limit.four_more(83n,Seed.one(),[10000],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
    Limit.four_more(79n,[10000],[57600,1525],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
      Limit.four_more(75n,[57600,1525],[4096,54437,232],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
        Limit.four_more(71n,[4096,54437,232],[0,28609,34546,35],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
          Limit.four_more(67n,[0,28609,34546,35],[0,25360,24109,27591,5],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
            Limit.four_more(63n,[0,25360,24109,27591,5],[0,41216,52461,7118,54210],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
              Limit.four_more(59n,[0,41216,52461,7118,54210],[0,4096,609,15909,52830,8271],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                Limit.four_more(55n,[0,4096,609,15909,52830,8271],[0,0,61313,34220,16731,11629,1262],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                  Limit.four_more(51n,[0,0,61313,34220,16731,11629,1262],[0,0,40720,45899,1813,31689,38862,192],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                    Limit.four_more(47n,[0,0,40720,45899,1813,31689,38862,192],[0,0,24832,47605,49067,23716,61891,25385,29],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                      Limit.four_more(43n,[0,0,24832,47605,49067,23716,61891,25385,29],[0,0,4096,285,9232,58239,57170,38515,31729,4],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                        Limit.four_more(39n,[0,0,4096,285,9232,58239,57170,38515,31729,4],[0,0,0,32577,45355,38512,38358,3651,36101,44841],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                          Limit.four_more(35n,[0,0,0,32577,45355,38512,38358,3651,36101,44841],[0,0,0,56080,45850,37384,3668,12301,38269,18196,6842],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                            Limit.four_more(31n,[0,0,0,56080,45850,37384,3668,12301,38269,18196,6842],[0,0,0,8448,18701,29652,51080,65023,27172,37903,3192,1044],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                              Limit.four_more(27n,[0,0,0,8448,18701,29652,51080,65023,27172,37903,3192,1044],[0,0,0,4096,37081,37989,16940,55138,17665,39458,9751,20263,159],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                                Limit.four_more(23n,[0,0,0,4096,37081,37989,16940,55138,17665,39458,9751,20263,159],[0,0,0,0,7937,49002,60772,28216,38893,55975,63988,59711,20227,24],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                                  Limit.four_more(19n,[0,0,0,0,7937,49002,60772,28216,38893,55975,63988,59711,20227,24],[0,0,0,0,5904,8539,12149,36793,43681,12958,60573,21267,35015,46478,3],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                                    Limit.four_more(15n,[0,0,0,0,5904,8539,12149,36793,43681,12958,60573,21267,35015,46478,3],[0,0,0,0,57600,63028,53094,12749,18174,21993,48265,14922,59933,4030,37092],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                                      Limit.four_more(11n,[0,0,0,0,57600,63028,53094,12749,18174,21993,48265,14922,59933,4030,37092],[0,0,0,0,4096,29077,42481,30581,10617,59493,46251,1892,5557,4505,52391,5659],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                                        Limit.four_more(7n,[0,0,0,0,4096,29077,42481,30581,10617,59493,46251,1892,5557,4505,52391,5659],[0,0,0,0,0,52929,10084,25506,6346,61348,31525,52689,61296,27615,15903,40426,863],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                                          Limit.four_more(3n,[0,0,0,0,0,52929,10084,25506,6346,61348,31525,52689,61296,27615,15903,40426,863],[0,0,0,0,0,21264,53708,60962,25043,64008,31200,50906,9831,56185,43877,36378,50952,131],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},
                                            {==})))))))))))))))))))))

def decimal31() -> {F.Big.times(31n,10,Seed.one()) == [0,32768,19238,49297,8226,14270,126] : List<&2,U32>}:
  Limit.four_more(27n,Seed.one(),[10000],[0,32768,19238,49297,8226,14270,126],{==},
    Limit.four_more(23n,[10000],[57600,1525],[0,32768,19238,49297,8226,14270,126],{==},
      Limit.four_more(19n,[57600,1525],[4096,54437,232],[0,32768,19238,49297,8226,14270,126],{==},
        Limit.four_more(15n,[4096,54437,232],[0,28609,34546,35],[0,32768,19238,49297,8226,14270,126],{==},
          Limit.four_more(11n,[0,28609,34546,35],[0,25360,24109,27591,5],[0,32768,19238,49297,8226,14270,126],{==},
            Limit.four_more(7n,[0,25360,24109,27591,5],[0,41216,52461,7118,54210],[0,32768,19238,49297,8226,14270,126],{==},
              Limit.four_more(3n,[0,41216,52461,7118,54210],[0,4096,609,15909,52830,8271],[0,32768,19238,49297,8226,14270,126],{==},
                {==})))))))

def greater_cmp(+a: List<&2,U32>,+b: List<&2,U32>,+x: List<&2,U32>,+y: List<&2,U32>,
    ea: {a == x : List<&2,U32>},eb: {b == y : List<&2,U32>},order: {F.Big.cmp(F.Big.norm(x),F.Big.norm(y)) == GT{} : Cmp}) ->
    {F.Big.cmp(F.Big.norm(a),F.Big.norm(b)) == GT{} : Cmp}:
  %Equal.sym(List<&2,U32>,a,x,ea) : {F.Big.cmp(F.Big.norm(_),F.Big.norm(b)) == GT{} : Cmp}
  %Equal.sym(List<&2,U32>,b,y,eb) : {F.Big.cmp(F.Big.norm(x),F.Big.norm(_)) == GT{} : Cmp}
  order

def greater(+base: Nat,+k: U32,+n: Nat,+p: Nat,+q: Nat,pos: N.lt(0n,base),
    lhs: {Seed.power(k) == p : Nat},rhs: {Nat.pow(U32.to_nat(10),n) == q : Nat},
    hit: {F.Big.cmp(F.Big.norm(F.Big.shl(Seed.one(),k)),F.Big.norm(F.Big.times(n,10,Seed.one()))) == GT{} : Cmp},
    a: {Big.value(base,F.Big.shl(Seed.one(),k)) == Nat.mul(Big.value(base,Seed.one()),Seed.power(k)) : Nat} & Big.limbs(F.Big.shl(Seed.one(),k),base),
    b: Big.Times(n,10,Seed.one(),base)) -> N.lt(q,p):
  (rank_a,limbs_a) = a
  (rank_b,limbs_b) = b
  +x = F.Big.shl(Seed.one(),k)
  +y = F.Big.times(n,10,Seed.one())
  +av = Big.value(base,x)
  +bv = Big.value(base,y)
  +power = Seed.power(k)
  +digits = Nat.pow(U32.to_nat(10),n)
  +ca = Equal.trans(Nat,av,Nat.mul(Big.value(base,Seed.one()),power),p,rank_a,
    Equal.trans(Nat,Nat.mul(Big.value(base,Seed.one()),power),power,p,Limit.one_product(base,power),lhs))
  +cb = Equal.trans(Nat,bv,Nat.mul(Big.value(base,Seed.one()),digits),q,rank_b,
    Equal.trans(Nat,Nat.mul(Big.value(base,Seed.one()),digits),digits,q,Limit.one_product(base,digits),rhs))
  +c = F.Big.cmp(F.Big.norm(x),F.Big.norm(y))
  +d = Nat.cmp(av,bv)
  +rank = Equal.trans(Cmp,d,c,GT{},Equal.sym(Cmp,c,d,Canon.cmp_norm(x,y,base,pos,limbs_a,limbs_b)),hit)
  %cb : N.lt(_,p)
  %ca : N.lt(bv,_)
  Rem.reverse_lt(av,bv,rank)

def bound_above(+base: Nat,+cap: Nat,+k: U32,+n: Nat,+p: Nat,+q: Nat,+radix: Fix.Radix<base,cap>,
    lhs: {Seed.power(k) == p : Nat},rhs: {Nat.pow(U32.to_nat(10),n) == q : Nat},
    hit: {F.Big.cmp(F.Big.norm(F.Big.shl(Seed.one(),k)),F.Big.norm(F.Big.times(n,10,Seed.one()))) == GT{} : Cmp}) -> N.lt(q,p):
  Fix.Radix{+half,+word,+square,+ten,+pos} = radix
  greater(base,k,n,p,q,pos,lhs,rhs,hit,Big.shl(Seed.one(),k,base,cap,half,word,square,pos,(N.lt_of_lt_of_le(1n,10n,base,{==},ten),Unit{})),
    Big.times(n,10,Seed.one(),base,cap,half,word,square,ten,pos,(N.lt_of_lt_of_le(1n,10n,base,{==},ten),Unit{})))

def threshold_low() -> {F.Big.cmp(F.Big.norm(F.Big.shl(Seed.one(),289)),F.Big.norm(F.Big.times(87n,10,Seed.one()))) == LT{} : Cmp}:
  Limit.by_limbs(F.Big.shl(Seed.one(),289),F.Big.times(87n,10,Seed.one()),[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],[0,0,0,0,0,30336,34340,14339,9178,45246,5840,50540,1376,20798,34273,6189,31083,705,2],{==},decimal87(),{==})

def threshold_high() -> {F.Big.cmp(F.Big.norm(F.Big.shl(Seed.one(),103)),F.Big.norm(F.Big.times(31n,10,Seed.one()))) == GT{} : Cmp}:
  greater_cmp(F.Big.shl(Seed.one(),103),F.Big.times(31n,10,Seed.one()),[0,0,0,0,0,0,128],[0,32768,19238,49297,8226,14270,126],{==},decimal31(),{==})

def power_low(+base: Nat,+cap: Nat,radix: Fix.Radix<base,cap>) -> N.le(L.pow2(289n),Nat.pow(10n,87n)):
  N.le_of_lt(L.pow2(289n),Nat.pow(10n,87n),Limit.bound_at(base,cap,289,87n,L.pow2(289n),Nat.pow(10n,87n),radix,
    Limit.binary_index(289,289n,{==}),Limit.decimal_base(87n,10n,{==}),threshold_low()))

def power_high(+base: Nat,+cap: Nat,radix: Fix.Radix<base,cap>) -> N.le(Nat.pow(10n,31n),L.pow2(103n)):
  N.le_of_lt(Nat.pow(10n,31n),L.pow2(103n),bound_above(base,cap,103,31n,L.pow2(103n),Nat.pow(10n,31n),radix,
    Limit.binary_index(103,103n,{==}),Limit.decimal_base(31n,10n,{==}),threshold_high()))

def bin_to_dec(+base: Nat,+cap: Nat,+i: Nat,+j: Nat,radix: Fix.Radix<base,cap>,room: N.le(Nat.mul(i,87n),Nat.mul(289n,j))) -> N.le(L.pow2(i),Nat.pow(10n,j)):
  Cross.from_binary(288n,87n,i,j,power_low(base,cap,radix),room)

def dec_to_bin(+base: Nat,+cap: Nat,+i: Nat,+j: Nat,radix: Fix.Radix<base,cap>,room: N.le(Nat.mul(i,103n),Nat.mul(31n,j))) -> N.le(Nat.pow(10n,i),L.pow2(j)):
  Cross.to_binary(30n,103n,i,j,power_high(base,cap,radix),room)
