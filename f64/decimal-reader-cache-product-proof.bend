import Base
import ./f64.bend as F
import ./powers.bend as P
import ./decimal-cache-edges.bend as E
import ./decimal-cache-edge-proof.bend as B
import ./decimal-cache-narrow-proof.bend as Table
import ./decimal-cache-product-interval-proof.bend as Product
import ./decimal-fast-cache-product-proof.bend as Native
import ./decimal-quotient-word-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def endpoint(+exact: Bool,+a: Nat,+b: Nat,source: Table.Endpoint<exact,a,b>) -> Product.Endpoint(exact,a,b):
  match source:
    case Table.Exact{flag,eq}:
      %Equal.sym(Bool,exact,True{},flag) : Product.Endpoint(_,a,b)
      eq
    case Table.Inexact{flag,lt}:
      %Equal.sym(Bool,exact,False{},flag) : Product.Endpoint(_,a,b)
      lt

def cell(+w: Nat,+d: Nat,+n: Nat,+exact: Bool,source: Table.TableCell<w,d,n,exact>) -> Product.TableCell<w,d,n,exact>:
  Table.TableCell{lo,hi,flag} = source
  Product.TableCell{lo,hi,endpoint(exact,Nat.mul(w,d),n,flag)}

def at(+base: Nat,p: P.Power,+d: Nat,+n: Nat,
    table: Table.TableCell<W.rank(B.w4(p),base),d,n,E.exact(p)>) -> Product.TableCell<Native.power_rank(base,p),d,n,Native.power_exact(p)>:
  match p:
    case P.Power{a,b,c,e,k,z}: cell(W.rank(F.W4{a,b,c,e},base),d,n,z,table)
