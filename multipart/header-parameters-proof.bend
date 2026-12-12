import Base
import ./multipart.bend as Mp

type Caps is Data:
  HeaderCaps{cap: U32, pending: U32, cap_value: {Mp.MAX_HEAD() == cap : U32}, pending_value: {U32.add(Mp.MAX_HEAD(), 3) == pending : U32},
    delta: {U32.to_nat(pending) == 3n+U32.to_nat(cap) : Nat}}
