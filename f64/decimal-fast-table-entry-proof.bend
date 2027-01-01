import Base
import ./powers.bend as P
import ./decimal-cache-edges.bend as E
import ./decimal-cache-narrow-proof.bend as Certified
import ./decimal-cache-lookup-proof.bend as Lookup
import ./decimal-cache-scale-proof.bend as Scale
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-fast-cache-normal-proof.bend as Normal
import ./decimal-fast-floor-join-proof.bend as Join
import ./decimal-cache-product-interval-proof.bend as Cell
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def endpoint(+exact: Bool,+a: Nat,+b: Nat,p: Certified.Endpoint<exact,a,b>) -> Cell.Endpoint(exact,a,b):
  match p:
    case Certified.Exact{flag,eq}:
      %Equal.sym(Bool,exact,True{},flag) : Cell.Endpoint(_,a,b)
      eq
    case Certified.Inexact{flag,lt}:
      %Equal.sym(Bool,exact,False{},flag) : Cell.Endpoint(_,a,b)
      lt

def convert(+w: Nat,+d: Nat,+n: Nat,+exact: Bool,p: Certified.TableCell<w,d,n,exact>) -> Cell.TableCell<w,d,n,exact>:
  Certified.TableCell{lo,hi,e} = p
  Cell.TableCell{lo,hi,endpoint(exact,Nat.mul(w,d),n,e)}

def table_at(+cap: Nat,+D: Nat,+K: Nat,+i: Nat,p: P.Power,proof: Lookup.Enclosure(cap,D,K,i,p)) ->
    Cell.TableCell<Product.power_rank(cap,p),Scale.den(D,U32.to_nat(Join.exp(p))),Scale.num(K,i),Product.power_exact(p)>:
  match p:
    case P.Power{+a,+b,+c,+d,+e,+exact}:
      convert(Product.power_rank(cap,P.Power{a,b,c,d,e,exact}),Scale.den(D,U32.to_nat(e)),Scale.num(K,i),exact,proof)

def lead_at(p: P.Power,leading: {E.leading(p) == True{} : Bool}) -> {U32.is_ge(Normal.top(p),2147483648) == True{} : Bool}:
  match p:
    case P.Power{_,_,_,_,_,_}: leading

def copy_at(+w: Nat,+d: Nat,+C: Nat,+exact: Bool,proof: Certified.TableCell<w,d,C,exact>) ->
    Cell.TableCell<w,d,C,exact> & Cell.TableCell<w,d,C,exact> & Cell.TableCell<w,d,C,exact>:
  Certified.TableCell{+lo,+hi,+flag} = proof
  (Cell.TableCell{lo,hi,endpoint(exact,Nat.mul(w,d),C,flag)},Cell.TableCell{lo,hi,endpoint(exact,Nat.mul(w,d),C,flag)},
    Cell.TableCell{lo,hi,endpoint(exact,Nat.mul(w,d),C,flag)})

def band_at(+cap: Nat,+e: Nat,+D: Nat,+C: Nat,+p: P.Power,
    half: {L.pow2(127n) == Nat.mul(Nat.mul(U32.to_nat(2147483648),cap),Product.block(cap)) : Nat},
    full: {L.pow2(128n) == Nat.mul(Product.block(cap),Product.block(cap)) : Nat},
    proof: Cell.TableCell<Product.power_rank(cap,p),Scale.den(D,e),C,Product.power_exact(p)>,
    bounds: N.le(Nat.mul(Nat.mul(U32.to_nat(2147483648),cap),Product.block(cap)),Product.power_rank(cap,p)) &
      N.le(1n+Product.power_rank(cap,p),Nat.mul(Product.block(cap),Product.block(cap)))) ->
    N.le(Nat.mul(L.pow2(Nat.add(e,127n)),D),C) & N.lt(C,Nat.mul(L.pow2(Nat.add(e,128n)),D)):
  Cell.TableCell{lo,hi,_} = proof
  (a,b) = bounds
  +lw = Nat.mul(Nat.mul(U32.to_nat(2147483648),cap),Product.block(cap))
  +hw = Nat.mul(Product.block(cap),Product.block(cap))
  +w = Product.power_rank(cap,p)
  Normal.exact_at(D,C,e,127n,128n,w,Scale.den(D,e),lw,hw,{==},Normal.scaled_power(127n,e,lw,half),Normal.scaled_power(128n,e,hw,full),a,b,lo,hi)

def band(+cap: Nat,+e: Nat,+D: Nat,+C: Nat,+p: P.Power,word: {L.pow2(32n) == cap : Nat},lead: {U32.is_ge(Normal.top(p),2147483648) == True{} : Bool},
    half: {L.pow2(127n) == Nat.mul(Nat.mul(U32.to_nat(2147483648),cap),Product.block(cap)) : Nat},
    full: {L.pow2(128n) == Nat.mul(Product.block(cap),Product.block(cap)) : Nat},
    proof: Cell.TableCell<Product.power_rank(cap,p),Scale.den(D,e),C,Product.power_exact(p)>) ->
    N.le(Nat.mul(L.pow2(Nat.add(e,127n)),D),C) & N.lt(C,Nat.mul(L.pow2(Nat.add(e,128n)),D)):
  band_at(cap,e,D,C,p,half,full,proof,Normal.band(cap,2147483648,p,word,lead))

def cells_at(+cap: Nat,+D: Nat,+K: Nat,+i: Nat,p: P.Power,proof: Lookup.Enclosure(cap,D,K,i,p)) ->
    Cell.TableCell<Product.power_rank(cap,p),Scale.den(D,U32.to_nat(Join.exp(p))),Scale.num(K,i),Product.power_exact(p)> &
    Cell.TableCell<Product.power_rank(cap,p),Scale.den(D,U32.to_nat(Join.exp(p))),Scale.num(K,i),Product.power_exact(p)> &
    Cell.TableCell<Product.power_rank(cap,p),Scale.den(D,U32.to_nat(Join.exp(p))),Scale.num(K,i),Product.power_exact(p)>:
  match p:
    case P.Power{+a,+b,+c,+d,+e,+exact}:
      copy_at(Product.power_rank(cap,P.Power{a,b,c,d,e,exact}),Scale.den(D,U32.to_nat(e)),Scale.num(K,i),exact,proof)

type Cached<-cap: Nat,-D: Nat,-K: Nat,-i: Nat,-p: P.Power> is Type:
  Cached{cell: Lookup.Enclosure(cap,D,K,i,p),
    low: N.le(Nat.mul(L.pow2(Nat.add(U32.to_nat(Join.exp(p)),127n)),D),Scale.num(K,i)),
    high: N.lt(Scale.num(K,i),Nat.mul(L.pow2(Nat.add(U32.to_nat(Join.exp(p)),128n)),D))}

def cached_at(+cap: Nat,+D: Nat,+K: Nat,+i: Nat,+p: P.Power,cell: Lookup.Enclosure(cap,D,K,i,p),
    proof: N.le(Nat.mul(L.pow2(Nat.add(U32.to_nat(Join.exp(p)),127n)),D),Scale.num(K,i)) &
      N.lt(Scale.num(K,i),Nat.mul(L.pow2(Nat.add(U32.to_nat(Join.exp(p)),128n)),D))) -> Cached<cap,D,K,i,p>:
  (lo,hi) = proof
  Cached{cell,lo,hi}

def duplicate(+cap: Nat,+D: Nat,+K: Nat,+i: Nat,+p: P.Power,proof: Lookup.Enclosure(cap,D,K,i,p)) ->
    Lookup.Enclosure(cap,D,K,i,p) & Lookup.Enclosure(cap,D,K,i,p):
  Certified.TableCell{+lo,+hi,+flag} = proof
  (Certified.TableCell{lo,hi,flag},Certified.TableCell{lo,hi,flag})

def with_cells(+cap: Nat,+D: Nat,+K: Nat,+i: Nat,+p: P.Power,word: {L.pow2(32n) == cap : Nat},
    half: {L.pow2(127n) == Nat.mul(Nat.mul(U32.to_nat(2147483648),cap),Product.block(cap)) : Nat},
    full: {L.pow2(128n) == Nat.mul(Product.block(cap),Product.block(cap)) : Nat},
    lead: {E.leading(p) == True{} : Bool},cells: Lookup.Enclosure(cap,D,K,i,p) & Lookup.Enclosure(cap,D,K,i,p)) -> Cached<cap,D,K,i,p>:
  (cell,for_band) = cells
  cached_at(cap,D,K,i,p,cell,band(cap,U32.to_nat(Join.exp(p)),D,Scale.num(K,i),p,word,lead_at(p,lead),half,full,table_at(cap,D,K,i,p,for_band)))

def certified(+cap: Nat,+D: Nat,+K: Nat,+i: Nat,+p: P.Power,word: {L.pow2(32n) == cap : Nat},
    half: {L.pow2(127n) == Nat.mul(Nat.mul(U32.to_nat(2147483648),cap),Product.block(cap)) : Nat},
    full: {L.pow2(128n) == Nat.mul(Product.block(cap),Product.block(cap)) : Nat},
    proof: Lookup.Verified(cap,D,K,i,p)) -> Cached<cap,D,K,i,p>:
  (cell,lead) = proof
  with_cells(cap,D,K,i,p,word,half,full,lead,duplicate(cap,D,K,i,p,cell))
