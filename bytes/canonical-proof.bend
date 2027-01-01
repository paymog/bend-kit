import Base
import ./bytes.bend as Bytes

def zero_shr(n: Nat) -> {U32.shrn(0, n) == 0 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %zero_shr(p) : {U32.shr(U32.shrn(0, p)) == U32.shr(_) : U32}
      {==}

def new.go(d: Nat, +n: U32) -> {Bytes.canonical.go(d, Array.new(U32, d, 0), n) == True{} : Bool}:
  match d:
    case 0n:
      +shift = U32.to_nat(U32.mul(U32.min(n, 4), 8))
      %Equal.sym(U32, U32.shrn(0, shift), 0, zero_shr(shift)) : {U32.is_eq(_, 0) == True{} : Bool}
      {==}
    case 1n++p:
      +lo = U32.min(n, U32.shln(4, p))
      %Equal.sym(Bool, Bytes.canonical.go(p, Array.new(U32, p, 0), lo), True{}, new.go(p, lo)) : {Bool.and(_, Bytes.canonical.go(p, Array.new(U32, p, 0), U32.sub(n, lo))) == True{} : Bool}
      new.go(p, U32.sub(n, lo))

def canonical_new(+n: U32, h: {U32.is_le(n, 4294967292) == True{} : Bool}) -> {Bytes.canonical(Bytes.new(n)) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(n, 4294967292), True{}, h) : {Bool.and(_, Bytes.canonical.go(Bytes.depth(Bytes.words(n)), Bytes.alloc(n), n)) == True{} : Bool}
  new.go(Bytes.depth(Bytes.words(n)), n)
