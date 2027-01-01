# Octet identities for CBOR heads, proved one independent Bool at a time.
# Generated from the shipped shift-and-or forms; each bit lemma splits its variables.
import Base
import ../bytes/word-proof.bend as WP

def bit0(+x0: Bool) -> {Bool.and(x0, True{}) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit1(+x0: Bool) -> {Bool.and(Bool.and(x0, True{}), True{}) == Bool.and(x0, True{}) : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit2(+x0: Bool) -> {Bool.and(Bool.and(x0, False{}), False{}) == Bool.and(x0, False{}) : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit3(+x0: Bool) -> {Bool.and(Bool.and(Bool.and(x0, True{}), True{}), True{}) == Bool.and(x0, True{}) : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit4(+x0: Bool, +x1: Bool) -> {Bool.and(Bool.and(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), True{}), False{}) == Bool.and(x1, False{}) : Bool}:
  match x0 x1:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def bit5(+x0: Bool, +x1: Bool) -> {Bool.and(Bool.and(Bool.or(Bool.and(x0, False{}), Bool.and(x1, False{})), False{}), False{}) == Bool.and(x1, False{}) : Bool}:
  match x0 x1:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def bit6(+x0: Bool, +x1: Bool) -> {Bool.and(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), True{}) == Bool.and(x0, True{}) : Bool}:
  match x0 x1:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def bit7(+x0: Bool, +x1: Bool) -> {Bool.and(Bool.or(Bool.and(x0, False{}), Bool.and(x1, False{})), False{}) == Bool.and(x0, False{}) : Bool}:
  match x0 x1:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def bit8(+x0: Bool) -> {False{} == Bool.and(x0, False{}) : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit9(+x0: Bool) -> {Bool.or(Bool.and(x0, True{}), Bool.and(x0, False{})) == Bool.and(x0, True{}) : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit10(+x0: Bool) -> {Bool.or(Bool.and(x0, False{}), Bool.and(x0, False{})) == Bool.and(x0, False{}) : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit11(+x0: Bool) -> {Bool.or(Bool.and(x0, True{}), Bool.and(x0, False{})) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit12(+x0: Bool) -> {Bool.or(Bool.or(Bool.and(x0, True{}), Bool.and(x0, False{})), Bool.and(x0, False{})) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit13(+x0: Bool) -> {Bool.or(Bool.or(Bool.or(Bool.and(x0, True{}), Bool.and(x0, False{})), Bool.and(x0, False{})), Bool.and(x0, False{})) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit14(+x0: Bool) -> {Bool.or(Bool.or(Bool.or(Bool.and(x0, True{}), False{}), False{}), False{}) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit15(+x0: Bool) -> {Bool.or(Bool.or(Bool.or(Bool.or(Bool.and(x0, True{}), Bool.and(x0, False{})), False{}), False{}), False{}) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit16(+x0: Bool) -> {Bool.or(Bool.or(Bool.or(Bool.or(Bool.or(Bool.and(x0, True{}), Bool.and(x0, False{})), Bool.and(x0, False{})), False{}), False{}), False{}) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit17(+x0: Bool) -> {Bool.or(Bool.or(Bool.or(Bool.or(Bool.or(Bool.or(Bool.and(x0, True{}), Bool.and(x0, False{})), Bool.and(x0, False{})), Bool.and(x0, False{})), False{}), False{}), False{}) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit18(+x0: Bool) -> {Bool.or(Bool.and(x0, True{}), False{}) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit19(+x0: Bool) -> {Bool.or(Bool.and(x0, False{}), x0) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit20(+x0: Bool) -> {Bool.or(Bool.and(x0, True{}), False{}) == Bool.and(x0, True{}) : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

def bit21(+x0: Bool) -> {Bool.or(Bool.and(x0, False{}), False{}) == Bool.and(x0, False{}) : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}

# A put keeps only the low octet.
def put.mask(+x: U32) -> {U32.shln(U32.and(x, 255), 24n) == U32.shln(x, 24n) : U32}:
  match x:
    case U32{WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WCon{+x8, WCon{+x9, WCon{+x10, WCon{+x11, WCon{+x12, WCon{+x13, WCon{+x14, WCon{+x15, WCon{+x16, WCon{+x17, WCon{+x18, WCon{+x19, WCon{+x20, WCon{+x21, WCon{+x22, WCon{+x23, WCon{+x24, WCon{+x25, WCon{+x26, WCon{+x27, WCon{+x28, WCon{+x29, WCon{+x30, WCon{+x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +xw : U32 = U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.shln(U32.and(xw, 255), 24n), U32.shln(xw, 24n),
        ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (bit0(x0), (bit0(x1), (bit0(x2), (bit0(x3), (bit0(x4), (bit0(x5), (bit0(x6), (bit0(x7), Unit{})))))))))))))))))))))))))))))))))

def b8.idem(+x: U32) -> {U32.and(U32.and(x, 255), 255) == U32.and(x, 255) : U32}:
  match x:
    case U32{WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WCon{+x8, WCon{+x9, WCon{+x10, WCon{+x11, WCon{+x12, WCon{+x13, WCon{+x14, WCon{+x15, WCon{+x16, WCon{+x17, WCon{+x18, WCon{+x19, WCon{+x20, WCon{+x21, WCon{+x22, WCon{+x23, WCon{+x24, WCon{+x25, WCon{+x26, WCon{+x27, WCon{+x28, WCon{+x29, WCon{+x30, WCon{+x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +xw : U32 = U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.and(U32.and(xw, 255), 255), U32.and(xw, 255),
        (bit1(x0), (bit1(x1), (bit1(x2), (bit1(x3), (bit1(x4), (bit1(x5), (bit1(x6), (bit1(x7), (bit2(x8), (bit2(x9), (bit2(x10), (bit2(x11), (bit2(x12), (bit2(x13), (bit2(x14), (bit2(x15), (bit2(x16), (bit2(x17), (bit2(x18), (bit2(x19), (bit2(x20), (bit2(x21), (bit2(x22), (bit2(x23), (bit2(x24), (bit2(x25), (bit2(x26), (bit2(x27), (bit2(x28), (bit2(x29), (bit2(x30), (bit2(x31), Unit{})))))))))))))))))))))))))))))))))

# A head's lead octet holds its major type and small argument.
def lead.ai(+m: U32, +v: U32) -> {U32.and(U32.and(U32.or(U32.shln(U32.and(m, 7), 5n), U32.and(v, 31)), 255), 31) == U32.and(v, 31) : U32}:
  match m v:
    case U32{WCon{+m0, WCon{+m1, WCon{+m2, WCon{+m3, WCon{+m4, WCon{+m5, WCon{+m6, WCon{+m7, WCon{+m8, WCon{+m9, WCon{+m10, WCon{+m11, WCon{+m12, WCon{+m13, WCon{+m14, WCon{+m15, WCon{+m16, WCon{+m17, WCon{+m18, WCon{+m19, WCon{+m20, WCon{+m21, WCon{+m22, WCon{+m23, WCon{+m24, WCon{+m25, WCon{+m26, WCon{+m27, WCon{+m28, WCon{+m29, WCon{+m30, WCon{+m31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +mw : U32 = U32{WCon{m0, WCon{m1, WCon{m2, WCon{m3, WCon{m4, WCon{m5, WCon{m6, WCon{m7, WCon{m8, WCon{m9, WCon{m10, WCon{m11, WCon{m12, WCon{m13, WCon{m14, WCon{m15, WCon{m16, WCon{m17, WCon{m18, WCon{m19, WCon{m20, WCon{m21, WCon{m22, WCon{m23, WCon{m24, WCon{m25, WCon{m26, WCon{m27, WCon{m28, WCon{m29, WCon{m30, WCon{m31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +vw : U32 = U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, WCon{v24, WCon{v25, WCon{v26, WCon{v27, WCon{v28, WCon{v29, WCon{v30, WCon{v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.and(U32.and(U32.or(U32.shln(U32.and(mw, 7), 5n), U32.and(vw, 31)), 255), 31), U32.and(vw, 31),
        (bit3(v0), (bit3(v1), (bit3(v2), (bit3(v3), (bit3(v4), (bit4(m0, v5), (bit4(m1, v6), (bit4(m2, v7), (bit5(m3, v8), (bit5(m4, v9), (bit5(m5, v10), (bit5(m6, v11), (bit5(m7, v12), (bit5(m8, v13), (bit5(m9, v14), (bit5(m10, v15), (bit5(m11, v16), (bit5(m12, v17), (bit5(m13, v18), (bit5(m14, v19), (bit5(m15, v20), (bit5(m16, v21), (bit5(m17, v22), (bit5(m18, v23), (bit5(m19, v24), (bit5(m20, v25), (bit5(m21, v26), (bit5(m22, v27), (bit5(m23, v28), (bit5(m24, v29), (bit5(m25, v30), (bit5(m26, v31), Unit{})))))))))))))))))))))))))))))))))

def lead.major(+m: U32, +v: U32) -> {U32.shrn(U32.and(U32.or(U32.shln(U32.and(m, 7), 5n), U32.and(v, 31)), 255), 5n) == U32.and(m, 7) : U32}:
  match m v:
    case U32{WCon{+m0, WCon{+m1, WCon{+m2, WCon{+m3, WCon{+m4, WCon{+m5, WCon{+m6, WCon{+m7, WCon{+m8, WCon{+m9, WCon{+m10, WCon{+m11, WCon{+m12, WCon{+m13, WCon{+m14, WCon{+m15, WCon{+m16, WCon{+m17, WCon{+m18, WCon{+m19, WCon{+m20, WCon{+m21, WCon{+m22, WCon{+m23, WCon{+m24, WCon{+m25, WCon{+m26, WCon{+m27, WCon{+m28, WCon{+m29, WCon{+m30, WCon{+m31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +mw : U32 = U32{WCon{m0, WCon{m1, WCon{m2, WCon{m3, WCon{m4, WCon{m5, WCon{m6, WCon{m7, WCon{m8, WCon{m9, WCon{m10, WCon{m11, WCon{m12, WCon{m13, WCon{m14, WCon{m15, WCon{m16, WCon{m17, WCon{m18, WCon{m19, WCon{m20, WCon{m21, WCon{m22, WCon{m23, WCon{m24, WCon{m25, WCon{m26, WCon{m27, WCon{m28, WCon{m29, WCon{m30, WCon{m31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +vw : U32 = U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, WCon{v24, WCon{v25, WCon{v26, WCon{v27, WCon{v28, WCon{v29, WCon{v30, WCon{v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.shrn(U32.and(U32.or(U32.shln(U32.and(mw, 7), 5n), U32.and(vw, 31)), 255), 5n), U32.and(mw, 7),
        (bit6(m0, v5), (bit6(m1, v6), (bit6(m2, v7), (bit7(m3, v8), (bit7(m4, v9), (bit7(m5, v10), (bit7(m6, v11), (bit7(m7, v12), (bit7(m8, v13), (bit7(m9, v14), (bit7(m10, v15), (bit7(m11, v16), (bit7(m12, v17), (bit7(m13, v18), (bit7(m14, v19), (bit7(m15, v20), (bit7(m16, v21), (bit7(m17, v22), (bit7(m18, v23), (bit7(m19, v24), (bit7(m20, v25), (bit7(m21, v26), (bit7(m22, v27), (bit7(m23, v28), (bit7(m24, v29), (bit7(m25, v30), (bit7(m26, v31), (bit8(m27), (bit8(m28), (bit8(m29), (bit8(m30), (bit8(m31), Unit{})))))))))))))))))))))))))))))))))

# Argument octets read back, most significant first.
def arg1.lo(+v: U32) -> {U32.or(U32.shln(0, 8n), U32.and(v, 255)) == U32.and(v, 255) : U32}:
  match v:
    case U32{WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, WCon{v24, WCon{v25, WCon{v26, WCon{v27, WCon{v28, WCon{v29, WCon{v30, WCon{v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.or(U32.shln(0, 8n), U32.and(vw, 255)), U32.and(vw, 255),
        ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))

def arg2.hi(+v: U32) -> {U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.shrn(0, 24n)), 8n), U32.shrn(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(v, 8n), 255)), 24n)) == 0 : U32}:
  match v:
    case U32{WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, WCon{v24, WCon{v25, WCon{v26, WCon{v27, WCon{v28, WCon{v29, WCon{v30, WCon{v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.shrn(0, 24n)), 8n), U32.shrn(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(vw, 8n), 255)), 24n)), 0,
        ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))

def arg2.lo(+v: U32) -> {U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(v, 8n), 255)), 8n), U32.and(v, 255)) == U32.and(v, 65535) : U32}:
  match v:
    case U32{WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, WCon{v24, WCon{v25, WCon{v26, WCon{v27, WCon{v28, WCon{v29, WCon{v30, WCon{v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(vw, 8n), 255)), 8n), U32.and(vw, 255)), U32.and(vw, 65535),
        ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (bit9(v8), (bit9(v9), (bit9(v10), (bit9(v11), (bit9(v12), (bit9(v13), (bit9(v14), (bit9(v15), (bit10(v16), (bit10(v17), (bit10(v18), (bit10(v19), (bit10(v20), (bit10(v21), (bit10(v22), (bit10(v23), (bit10(v24), (bit10(v25), (bit10(v26), (bit10(v27), (bit10(v28), (bit10(v29), (bit10(v30), (bit10(v31), Unit{})))))))))))))))))))))))))))))))))

def arg4.hi(+v: U32) -> {U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.shrn(0, 24n)), 8n), U32.shrn(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(v, 24n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(v, 24n), 255)), 8n), U32.and(U32.shrn(v, 16n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(v, 24n), 255)), 8n), U32.and(U32.shrn(v, 16n), 255)), 8n), U32.and(U32.shrn(v, 8n), 255)), 24n)) == 0 : U32}:
  match v:
    case U32{WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, WCon{v24, WCon{v25, WCon{v26, WCon{v27, WCon{v28, WCon{v29, WCon{v30, WCon{v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.shrn(0, 24n)), 8n), U32.shrn(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(vw, 24n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(vw, 24n), 255)), 8n), U32.and(U32.shrn(vw, 16n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(vw, 24n), 255)), 8n), U32.and(U32.shrn(vw, 16n), 255)), 8n), U32.and(U32.shrn(vw, 8n), 255)), 24n)), 0,
        ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))

def arg4.lo(+v: U32) -> {U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(v, 24n), 255)), 8n), U32.and(U32.shrn(v, 16n), 255)), 8n), U32.and(U32.shrn(v, 8n), 255)), 8n), U32.and(v, 255)) == v : U32}:
  match v:
    case U32{WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, WCon{v24, WCon{v25, WCon{v26, WCon{v27, WCon{v28, WCon{v29, WCon{v30, WCon{v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(vw, 24n), 255)), 8n), U32.and(U32.shrn(vw, 16n), 255)), 8n), U32.and(U32.shrn(vw, 8n), 255)), 8n), U32.and(vw, 255)), vw,
        (bit0(v0), (bit0(v1), (bit0(v2), (bit0(v3), (bit0(v4), (bit0(v5), (bit0(v6), (bit0(v7), (bit11(v8), (bit11(v9), (bit11(v10), (bit11(v11), (bit11(v12), (bit11(v13), (bit11(v14), (bit11(v15), (bit12(v16), (bit12(v17), (bit12(v18), (bit12(v19), (bit12(v20), (bit12(v21), (bit12(v22), (bit12(v23), (bit13(v24), (bit13(v25), (bit13(v26), (bit13(v27), (bit13(v28), (bit13(v29), (bit13(v30), (bit13(v31), Unit{})))))))))))))))))))))))))))))))))

def arg8.hi(+h: U32, +l: U32) -> {U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.shrn(0, 24n)), 8n), U32.shrn(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 8n), U32.and(U32.shrn(h, 8n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 8n), U32.and(U32.shrn(h, 8n), 255)), 8n), U32.and(h, 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 8n), U32.and(U32.shrn(h, 8n), 255)), 8n), U32.and(h, 255)), 8n), U32.and(U32.shrn(l, 24n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 8n), U32.and(U32.shrn(h, 8n), 255)), 8n), U32.and(h, 255)), 8n), U32.and(U32.shrn(l, 24n), 255)), 8n), U32.and(U32.shrn(l, 16n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 8n), U32.and(U32.shrn(h, 8n), 255)), 8n), U32.and(h, 255)), 8n), U32.and(U32.shrn(l, 24n), 255)), 8n), U32.and(U32.shrn(l, 16n), 255)), 8n), U32.and(U32.shrn(l, 8n), 255)), 24n)) == h : U32}:
  match h l:
    case U32{WCon{+h0, WCon{+h1, WCon{+h2, WCon{+h3, WCon{+h4, WCon{+h5, WCon{+h6, WCon{+h7, WCon{+h8, WCon{+h9, WCon{+h10, WCon{+h11, WCon{+h12, WCon{+h13, WCon{+h14, WCon{+h15, WCon{+h16, WCon{+h17, WCon{+h18, WCon{+h19, WCon{+h20, WCon{+h21, WCon{+h22, WCon{+h23, WCon{+h24, WCon{+h25, WCon{+h26, WCon{+h27, WCon{+h28, WCon{+h29, WCon{+h30, WCon{+h31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WCon{+l4, WCon{+l5, WCon{+l6, WCon{+l7, WCon{+l8, WCon{+l9, WCon{+l10, WCon{+l11, WCon{+l12, WCon{+l13, WCon{+l14, WCon{+l15, WCon{+l16, WCon{+l17, WCon{+l18, WCon{+l19, WCon{+l20, WCon{+l21, WCon{+l22, WCon{+l23, WCon{+l24, WCon{+l25, WCon{+l26, WCon{+l27, WCon{+l28, WCon{+l29, WCon{+l30, WCon{+l31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +hw : U32 = U32{WCon{h0, WCon{h1, WCon{h2, WCon{h3, WCon{h4, WCon{h5, WCon{h6, WCon{h7, WCon{h8, WCon{h9, WCon{h10, WCon{h11, WCon{h12, WCon{h13, WCon{h14, WCon{h15, WCon{h16, WCon{h17, WCon{h18, WCon{h19, WCon{h20, WCon{h21, WCon{h22, WCon{h23, WCon{h24, WCon{h25, WCon{h26, WCon{h27, WCon{h28, WCon{h29, WCon{h30, WCon{h31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +lw : U32 = U32{WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{l24, WCon{l25, WCon{l26, WCon{l27, WCon{l28, WCon{l29, WCon{l30, WCon{l31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.shrn(0, 24n)), 8n), U32.shrn(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(hw, 24n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(hw, 24n), 255)), 8n), U32.and(U32.shrn(hw, 16n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(hw, 24n), 255)), 8n), U32.and(U32.shrn(hw, 16n), 255)), 8n), U32.and(U32.shrn(hw, 8n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(hw, 24n), 255)), 8n), U32.and(U32.shrn(hw, 16n), 255)), 8n), U32.and(U32.shrn(hw, 8n), 255)), 8n), U32.and(hw, 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(hw, 24n), 255)), 8n), U32.and(U32.shrn(hw, 16n), 255)), 8n), U32.and(U32.shrn(hw, 8n), 255)), 8n), U32.and(hw, 255)), 8n), U32.and(U32.shrn(lw, 24n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(hw, 24n), 255)), 8n), U32.and(U32.shrn(hw, 16n), 255)), 8n), U32.and(U32.shrn(hw, 8n), 255)), 8n), U32.and(hw, 255)), 8n), U32.and(U32.shrn(lw, 24n), 255)), 8n), U32.and(U32.shrn(lw, 16n), 255)), 24n)), 8n), U32.shrn(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(hw, 24n), 255)), 8n), U32.and(U32.shrn(hw, 16n), 255)), 8n), U32.and(U32.shrn(hw, 8n), 255)), 8n), U32.and(hw, 255)), 8n), U32.and(U32.shrn(lw, 24n), 255)), 8n), U32.and(U32.shrn(lw, 16n), 255)), 8n), U32.and(U32.shrn(lw, 8n), 255)), 24n)), hw,
        (bit14(h0), (bit14(h1), (bit14(h2), (bit14(h3), (bit14(h4), (bit14(h5), (bit14(h6), (bit14(h7), (bit15(h8), (bit15(h9), (bit15(h10), (bit15(h11), (bit15(h12), (bit15(h13), (bit15(h14), (bit15(h15), (bit16(h16), (bit16(h17), (bit16(h18), (bit16(h19), (bit16(h20), (bit16(h21), (bit16(h22), (bit16(h23), (bit17(h24), (bit17(h25), (bit17(h26), (bit17(h27), (bit17(h28), (bit17(h29), (bit17(h30), (bit17(h31), Unit{})))))))))))))))))))))))))))))))))

def arg8.lo(+h: U32, +l: U32) -> {U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(h, 24n), 255)), 8n), U32.and(U32.shrn(h, 16n), 255)), 8n), U32.and(U32.shrn(h, 8n), 255)), 8n), U32.and(h, 255)), 8n), U32.and(U32.shrn(l, 24n), 255)), 8n), U32.and(U32.shrn(l, 16n), 255)), 8n), U32.and(U32.shrn(l, 8n), 255)), 8n), U32.and(l, 255)) == l : U32}:
  match h l:
    case U32{WCon{+h0, WCon{+h1, WCon{+h2, WCon{+h3, WCon{+h4, WCon{+h5, WCon{+h6, WCon{+h7, WCon{+h8, WCon{+h9, WCon{+h10, WCon{+h11, WCon{+h12, WCon{+h13, WCon{+h14, WCon{+h15, WCon{+h16, WCon{+h17, WCon{+h18, WCon{+h19, WCon{+h20, WCon{+h21, WCon{+h22, WCon{+h23, WCon{+h24, WCon{+h25, WCon{+h26, WCon{+h27, WCon{+h28, WCon{+h29, WCon{+h30, WCon{+h31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+l0, WCon{+l1, WCon{+l2, WCon{+l3, WCon{+l4, WCon{+l5, WCon{+l6, WCon{+l7, WCon{+l8, WCon{+l9, WCon{+l10, WCon{+l11, WCon{+l12, WCon{+l13, WCon{+l14, WCon{+l15, WCon{+l16, WCon{+l17, WCon{+l18, WCon{+l19, WCon{+l20, WCon{+l21, WCon{+l22, WCon{+l23, WCon{+l24, WCon{+l25, WCon{+l26, WCon{+l27, WCon{+l28, WCon{+l29, WCon{+l30, WCon{+l31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +hw : U32 = U32{WCon{h0, WCon{h1, WCon{h2, WCon{h3, WCon{h4, WCon{h5, WCon{h6, WCon{h7, WCon{h8, WCon{h9, WCon{h10, WCon{h11, WCon{h12, WCon{h13, WCon{h14, WCon{h15, WCon{h16, WCon{h17, WCon{h18, WCon{h19, WCon{h20, WCon{h21, WCon{h22, WCon{h23, WCon{h24, WCon{h25, WCon{h26, WCon{h27, WCon{h28, WCon{h29, WCon{h30, WCon{h31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +lw : U32 = U32{WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WCon{l8, WCon{l9, WCon{l10, WCon{l11, WCon{l12, WCon{l13, WCon{l14, WCon{l15, WCon{l16, WCon{l17, WCon{l18, WCon{l19, WCon{l20, WCon{l21, WCon{l22, WCon{l23, WCon{l24, WCon{l25, WCon{l26, WCon{l27, WCon{l28, WCon{l29, WCon{l30, WCon{l31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(0, 8n), U32.and(U32.shrn(hw, 24n), 255)), 8n), U32.and(U32.shrn(hw, 16n), 255)), 8n), U32.and(U32.shrn(hw, 8n), 255)), 8n), U32.and(hw, 255)), 8n), U32.and(U32.shrn(lw, 24n), 255)), 8n), U32.and(U32.shrn(lw, 16n), 255)), 8n), U32.and(U32.shrn(lw, 8n), 255)), 8n), U32.and(lw, 255)), lw,
        (bit0(l0), (bit0(l1), (bit0(l2), (bit0(l3), (bit0(l4), (bit0(l5), (bit0(l6), (bit0(l7), (bit11(l8), (bit11(l9), (bit11(l10), (bit11(l11), (bit11(l12), (bit11(l13), (bit11(l14), (bit11(l15), (bit12(l16), (bit12(l17), (bit12(l18), (bit12(l19), (bit12(l20), (bit12(l21), (bit12(l22), (bit12(l23), (bit13(l24), (bit13(l25), (bit13(l26), (bit13(l27), (bit13(l28), (bit13(l29), (bit13(l30), (bit13(l31), Unit{})))))))))))))))))))))))))))))))))

# A word is its low half and its high half.
def split16(+v: U32) -> {U32.or(U32.and(v, 65535), U32.shln(U32.shrn(v, 16n), 16n)) == v : U32}:
  match v:
    case U32{WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, WCon{v24, WCon{v25, WCon{v26, WCon{v27, WCon{v28, WCon{v29, WCon{v30, WCon{v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.or(U32.and(vw, 65535), U32.shln(U32.shrn(vw, 16n), 16n)), vw,
        (bit18(v0), (bit18(v1), (bit18(v2), (bit18(v3), (bit18(v4), (bit18(v5), (bit18(v6), (bit18(v7), (bit18(v8), (bit18(v9), (bit18(v10), (bit18(v11), (bit18(v12), (bit18(v13), (bit18(v14), (bit18(v15), (bit19(v16), (bit19(v17), (bit19(v18), (bit19(v19), (bit19(v20), (bit19(v21), (bit19(v22), (bit19(v23), (bit19(v24), (bit19(v25), (bit19(v26), (bit19(v27), (bit19(v28), (bit19(v29), (bit19(v30), (bit19(v31), Unit{})))))))))))))))))))))))))))))))))

def or0.low16(+v: U32) -> {U32.or(U32.and(v, 65535), 0) == U32.and(v, 65535) : U32}:
  match v:
    case U32{WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, WCon{v24, WCon{v25, WCon{v26, WCon{v27, WCon{v28, WCon{v29, WCon{v30, WCon{v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WP.u32_ext(U32.or(U32.and(vw, 65535), 0), U32.and(vw, 65535),
        (bit20(v0), (bit20(v1), (bit20(v2), (bit20(v3), (bit20(v4), (bit20(v5), (bit20(v6), (bit20(v7), (bit20(v8), (bit20(v9), (bit20(v10), (bit20(v11), (bit20(v12), (bit20(v13), (bit20(v14), (bit20(v15), (bit21(v16), (bit21(v17), (bit21(v18), (bit21(v19), (bit21(v20), (bit21(v21), (bit21(v22), (bit21(v23), (bit21(v24), (bit21(v25), (bit21(v26), (bit21(v27), (bit21(v28), (bit21(v29), (bit21(v30), (bit21(v31), Unit{})))))))))))))))))))))))))))))))))
