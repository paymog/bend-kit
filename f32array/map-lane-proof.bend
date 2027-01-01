import Base
import ./f32array.bend as A
import ./layout-proof.bend as G
import ./proofs.bend as P
import ../lemmas/lemmas.bend as L
import ../lemmas/perfect.bend as NatProof

def lane_nat(~f: F32 -> F32,c: A.Cell,n: Nat,h: NatProof.lt(n,8n)) -> {A.lane(A.map.cell(~f,c),U32.from_nat(n)) == f(A.lane(c,U32.from_nat(n))) : F32}:
  match c:
    case A.Cell{v0,v1,v2,v3,v4,v5,v6,v7}:
      match n:
        case 0n: {==}
        case 1n+p0:
          match p0:
            case 0n: {==}
            case 1n+p1:
              match p1:
                case 0n: {==}
                case 1n+p2:
                  match p2:
                    case 0n: {==}
                    case 1n+p3:
                      match p3:
                        case 0n: {==}
                        case 1n+p4:
                          match p4:
                            case 0n: {==}
                            case 1n+p5:
                              match p5:
                                case 0n: {==}
                                case 1n+p6:
                                  match p6:
                                    case 0n: {==}
                                    case 1n+p7:
                                      Empty.absurd({A.lane(A.map.cell(~f,A.Cell{v0,v1,v2,v3,v4,v5,v6,v7}),U32.from_nat(8n+p7)) == f(A.lane(A.Cell{v0,v1,v2,v3,v4,v5,v6,v7},U32.from_nat(8n+p7))) : F32},P.not_lt_zero(p7,h))

def lane(~f: F32 -> F32,c: A.Cell,+i: U32) -> {A.lane(A.map.cell(~f,c),U32.and(i,7)) == f(A.lane(c,U32.and(i,7))) : F32}:
  %L.u32_from_to_nat(U32.and(i,7)) : {A.lane(A.map.cell(~f,c),_) == f(A.lane(c,_)) : F32}
  lane_nat(~f,c,U32.to_nat(U32.and(i,7)),G.bound3(i))
