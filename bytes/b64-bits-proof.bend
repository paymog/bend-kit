# Base64 group algebra, one Bool at a time: the decoder's accumulator gives back the bytes the encoder split.
import Base
import ./bytes.bend as Bytes
import ./word-proof.bend as WProof
import ../bits/field-proof.bend as Field

# uint.go's accumulator after one, two and three bytes.
def grp1(+p0: U32) -> U32:
  U32.or(U32.shln(0, 8n), p0)

def grp2(+p0: U32, +p1: U32) -> U32:
  U32.or(U32.shln(grp1(p0), 8n), p1)

def grp3(+p0: U32, +p1: U32, +p2: U32) -> U32:
  U32.or(U32.shln(grp2(p0, p1), 8n), p2)

# The six bits of g at s, as b64.at reads them.
def sext(+g: U32, +s: Nat) -> U32:
  U32.and(U32.shrn(g, s), 63)

# unb64.go's accumulator step for a char of value d.
def acc(+x: U32, +d: U32) -> U32:
  U32.or(U32.shln(x, 6n), U32.and(d, 63))

def bit0(+x0: Bool) -> {Bool.and(Bool.and(Bool.and(x0, True{}), True{}), True{}) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}
def bit1(+x0: Bool) -> {Bool.or(Bool.and(Bool.and(Bool.and(x0, True{}), True{}), True{}), Bool.and(Bool.and(Bool.and(x0, True{}), False{}), False{})) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}
def bit2(+x0: Bool, +x1: Bool) -> {Bool.or(Bool.and(Bool.and(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), True{}), True{}), Bool.and(Bool.and(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), False{}), False{})) == x0 : Bool}:
  match x0 x1:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}
def bit3(+x0: Bool, +x1: Bool) -> {Bool.or(Bool.or(Bool.and(Bool.and(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), True{}), True{}), Bool.and(Bool.and(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), False{}), False{})), Bool.and(Bool.and(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), False{}), False{})) == x0 : Bool}:
  match x0 x1:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}
def bit4(+x0: Bool, +x1: Bool, +x2: Bool) -> {Bool.or(Bool.or(Bool.and(Bool.and(Bool.or(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), Bool.and(x2, False{})), True{}), True{}), Bool.and(Bool.and(Bool.or(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), Bool.and(x2, False{})), False{}), False{})), Bool.and(Bool.and(Bool.or(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), Bool.and(x2, False{})), False{}), False{})) == x0 : Bool}:
  match x0 x1 x2:
    case False{} False{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}
def bit5(+x0: Bool, +x1: Bool, +x2: Bool) -> {Bool.or(Bool.or(Bool.or(Bool.and(Bool.and(Bool.or(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), Bool.and(x2, False{})), True{}), True{}), Bool.and(Bool.and(Bool.or(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), Bool.and(x2, False{})), False{}), False{})), Bool.and(Bool.and(Bool.or(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), Bool.and(x2, False{})), False{}), False{})), Bool.and(Bool.and(Bool.or(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), Bool.and(x2, False{})), False{}), False{})) == x0 : Bool}:
  match x0 x1 x2:
    case False{} False{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}
def bit6(+x0: Bool) -> {Bool.or(Bool.or(Bool.and(Bool.and(Bool.and(x0, True{}), True{}), True{}), False{}), False{}) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}
def bit7(+x0: Bool) -> {Bool.or(Bool.or(Bool.or(Bool.and(Bool.and(Bool.and(x0, True{}), True{}), True{}), Bool.and(Bool.and(Bool.and(x0, True{}), False{}), False{})), False{}), False{}) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}
def bit8(+x0: Bool) -> {Bool.or(Bool.and(Bool.and(Bool.and(x0, True{}), True{}), True{}), False{}) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}
def bit9(+x0: Bool) -> {Bool.or(Bool.or(Bool.and(Bool.and(Bool.and(x0, True{}), True{}), True{}), Bool.and(Bool.and(Bool.and(x0, True{}), False{}), False{})), False{}) == x0 : Bool}:
  match x0:
    case False{}:
      {==}
    case True{}:
      {==}
def bit10(+x0: Bool, +x1: Bool) -> {Bool.or(Bool.or(Bool.and(Bool.and(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), True{}), True{}), Bool.and(Bool.and(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), False{}), False{})), False{}) == x0 : Bool}:
  match x0 x1:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}
def bit11(+x0: Bool, +x1: Bool) -> {Bool.or(Bool.or(Bool.or(Bool.and(Bool.and(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), True{}), True{}), Bool.and(Bool.and(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), False{}), False{})), Bool.and(Bool.and(Bool.or(Bool.and(x0, True{}), Bool.and(x1, False{})), False{}), False{})), False{}) == x0 : Bool}:
  match x0 x1:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def g3_2.bits(+v: U32, +c0: U32, +c1: U32, +c2: U32) -> {U32{Field.low(32n, 8n, Field.word(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n)))} == U32{Field.low(32n, 8n, Field.word(c2))} : U32}:
  match v c0 c1 c2:
    case U32{WCon{+v_0, WCon{+v_1, WCon{+v_2, WCon{+v_3, WCon{+v_4, WCon{+v_5, WCon{+v_6, WCon{+v_7, WCon{+v_8, WCon{+v_9, WCon{+v_10, WCon{+v_11, WCon{+v_12, WCon{+v_13, WCon{+v_14, WCon{+v_15, WCon{+v_16, WCon{+v_17, WCon{+v_18, WCon{+v_19, WCon{+v_20, WCon{+v_21, WCon{+v_22, WCon{+v_23, WCon{+v_24, WCon{+v_25, WCon{+v_26, WCon{+v_27, WCon{+v_28, WCon{+v_29, WCon{+v_30, WCon{+v_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c0_0, WCon{+c0_1, WCon{+c0_2, WCon{+c0_3, WCon{+c0_4, WCon{+c0_5, WCon{+c0_6, WCon{+c0_7, WCon{+c0_8, WCon{+c0_9, WCon{+c0_10, WCon{+c0_11, WCon{+c0_12, WCon{+c0_13, WCon{+c0_14, WCon{+c0_15, WCon{+c0_16, WCon{+c0_17, WCon{+c0_18, WCon{+c0_19, WCon{+c0_20, WCon{+c0_21, WCon{+c0_22, WCon{+c0_23, WCon{+c0_24, WCon{+c0_25, WCon{+c0_26, WCon{+c0_27, WCon{+c0_28, WCon{+c0_29, WCon{+c0_30, WCon{+c0_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c1_0, WCon{+c1_1, WCon{+c1_2, WCon{+c1_3, WCon{+c1_4, WCon{+c1_5, WCon{+c1_6, WCon{+c1_7, WCon{+c1_8, WCon{+c1_9, WCon{+c1_10, WCon{+c1_11, WCon{+c1_12, WCon{+c1_13, WCon{+c1_14, WCon{+c1_15, WCon{+c1_16, WCon{+c1_17, WCon{+c1_18, WCon{+c1_19, WCon{+c1_20, WCon{+c1_21, WCon{+c1_22, WCon{+c1_23, WCon{+c1_24, WCon{+c1_25, WCon{+c1_26, WCon{+c1_27, WCon{+c1_28, WCon{+c1_29, WCon{+c1_30, WCon{+c1_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c2_0, WCon{+c2_1, WCon{+c2_2, WCon{+c2_3, WCon{+c2_4, WCon{+c2_5, WCon{+c2_6, WCon{+c2_7, WCon{+c2_8, WCon{+c2_9, WCon{+c2_10, WCon{+c2_11, WCon{+c2_12, WCon{+c2_13, WCon{+c2_14, WCon{+c2_15, WCon{+c2_16, WCon{+c2_17, WCon{+c2_18, WCon{+c2_19, WCon{+c2_20, WCon{+c2_21, WCon{+c2_22, WCon{+c2_23, WCon{+c2_24, WCon{+c2_25, WCon{+c2_26, WCon{+c2_27, WCon{+c2_28, WCon{+c2_29, WCon{+c2_30, WCon{+c2_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v_0, WCon{v_1, WCon{v_2, WCon{v_3, WCon{v_4, WCon{v_5, WCon{v_6, WCon{v_7, WCon{v_8, WCon{v_9, WCon{v_10, WCon{v_11, WCon{v_12, WCon{v_13, WCon{v_14, WCon{v_15, WCon{v_16, WCon{v_17, WCon{v_18, WCon{v_19, WCon{v_20, WCon{v_21, WCon{v_22, WCon{v_23, WCon{v_24, WCon{v_25, WCon{v_26, WCon{v_27, WCon{v_28, WCon{v_29, WCon{v_30, WCon{v_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c0w : U32 = U32{WCon{c0_0, WCon{c0_1, WCon{c0_2, WCon{c0_3, WCon{c0_4, WCon{c0_5, WCon{c0_6, WCon{c0_7, WCon{c0_8, WCon{c0_9, WCon{c0_10, WCon{c0_11, WCon{c0_12, WCon{c0_13, WCon{c0_14, WCon{c0_15, WCon{c0_16, WCon{c0_17, WCon{c0_18, WCon{c0_19, WCon{c0_20, WCon{c0_21, WCon{c0_22, WCon{c0_23, WCon{c0_24, WCon{c0_25, WCon{c0_26, WCon{c0_27, WCon{c0_28, WCon{c0_29, WCon{c0_30, WCon{c0_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c1w : U32 = U32{WCon{c1_0, WCon{c1_1, WCon{c1_2, WCon{c1_3, WCon{c1_4, WCon{c1_5, WCon{c1_6, WCon{c1_7, WCon{c1_8, WCon{c1_9, WCon{c1_10, WCon{c1_11, WCon{c1_12, WCon{c1_13, WCon{c1_14, WCon{c1_15, WCon{c1_16, WCon{c1_17, WCon{c1_18, WCon{c1_19, WCon{c1_20, WCon{c1_21, WCon{c1_22, WCon{c1_23, WCon{c1_24, WCon{c1_25, WCon{c1_26, WCon{c1_27, WCon{c1_28, WCon{c1_29, WCon{c1_30, WCon{c1_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c2w : U32 = U32{WCon{c2_0, WCon{c2_1, WCon{c2_2, WCon{c2_3, WCon{c2_4, WCon{c2_5, WCon{c2_6, WCon{c2_7, WCon{c2_8, WCon{c2_9, WCon{c2_10, WCon{c2_11, WCon{c2_12, WCon{c2_13, WCon{c2_14, WCon{c2_15, WCon{c2_16, WCon{c2_17, WCon{c2_18, WCon{c2_19, WCon{c2_20, WCon{c2_21, WCon{c2_22, WCon{c2_23, WCon{c2_24, WCon{c2_25, WCon{c2_26, WCon{c2_27, WCon{c2_28, WCon{c2_29, WCon{c2_30, WCon{c2_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WProof.u32_ext(U32{Field.low(32n, 8n, Field.word(U32.shrn(acc(acc(acc(acc(vw, sext(grp3(Bytes.b8(c0w), Bytes.b8(c1w), Bytes.b8(c2w)), 18n)), sext(grp3(Bytes.b8(c0w), Bytes.b8(c1w), Bytes.b8(c2w)), 12n)), sext(grp3(Bytes.b8(c0w), Bytes.b8(c1w), Bytes.b8(c2w)), 6n)), sext(grp3(Bytes.b8(c0w), Bytes.b8(c1w), Bytes.b8(c2w)), 0n)), 0n)))}, U32{Field.low(32n, 8n, Field.word(c2w))},
        (bit0(c2_0), (bit0(c2_1), (bit0(c2_2), (bit0(c2_3), (bit0(c2_4), (bit0(c2_5), (bit1(c2_6), (bit1(c2_7), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))

def g3_2(+v: U32, +c0: U32, +c1: U32, +c2: U32) -> {Bytes.b8(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n)) == Bytes.b8(c2) : U32}:
  Equal.trans(U32, Bytes.b8(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n)), U32{Field.low(32n, 8n, Field.word(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n)))}, Bytes.b8(c2), Field.and_mask_word(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8),
    Equal.trans(U32, U32{Field.low(32n, 8n, Field.word(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n)))}, U32{Field.low(32n, 8n, Field.word(c2))}, Bytes.b8(c2), g3_2.bits(v, c0, c1, c2),
      Equal.sym(U32, Bytes.b8(c2), U32{Field.low(32n, 8n, Field.word(c2))}, Field.and_mask_word(c2, 8))))

def g3_1.bits(+v: U32, +c0: U32, +c1: U32, +c2: U32) -> {U32{Field.low(32n, 8n, Field.word(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8n)))} == U32{Field.low(32n, 8n, Field.word(c1))} : U32}:
  match v c0 c1 c2:
    case U32{WCon{+v_0, WCon{+v_1, WCon{+v_2, WCon{+v_3, WCon{+v_4, WCon{+v_5, WCon{+v_6, WCon{+v_7, WCon{+v_8, WCon{+v_9, WCon{+v_10, WCon{+v_11, WCon{+v_12, WCon{+v_13, WCon{+v_14, WCon{+v_15, WCon{+v_16, WCon{+v_17, WCon{+v_18, WCon{+v_19, WCon{+v_20, WCon{+v_21, WCon{+v_22, WCon{+v_23, WCon{+v_24, WCon{+v_25, WCon{+v_26, WCon{+v_27, WCon{+v_28, WCon{+v_29, WCon{+v_30, WCon{+v_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c0_0, WCon{+c0_1, WCon{+c0_2, WCon{+c0_3, WCon{+c0_4, WCon{+c0_5, WCon{+c0_6, WCon{+c0_7, WCon{+c0_8, WCon{+c0_9, WCon{+c0_10, WCon{+c0_11, WCon{+c0_12, WCon{+c0_13, WCon{+c0_14, WCon{+c0_15, WCon{+c0_16, WCon{+c0_17, WCon{+c0_18, WCon{+c0_19, WCon{+c0_20, WCon{+c0_21, WCon{+c0_22, WCon{+c0_23, WCon{+c0_24, WCon{+c0_25, WCon{+c0_26, WCon{+c0_27, WCon{+c0_28, WCon{+c0_29, WCon{+c0_30, WCon{+c0_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c1_0, WCon{+c1_1, WCon{+c1_2, WCon{+c1_3, WCon{+c1_4, WCon{+c1_5, WCon{+c1_6, WCon{+c1_7, WCon{+c1_8, WCon{+c1_9, WCon{+c1_10, WCon{+c1_11, WCon{+c1_12, WCon{+c1_13, WCon{+c1_14, WCon{+c1_15, WCon{+c1_16, WCon{+c1_17, WCon{+c1_18, WCon{+c1_19, WCon{+c1_20, WCon{+c1_21, WCon{+c1_22, WCon{+c1_23, WCon{+c1_24, WCon{+c1_25, WCon{+c1_26, WCon{+c1_27, WCon{+c1_28, WCon{+c1_29, WCon{+c1_30, WCon{+c1_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c2_0, WCon{+c2_1, WCon{+c2_2, WCon{+c2_3, WCon{+c2_4, WCon{+c2_5, WCon{+c2_6, WCon{+c2_7, WCon{+c2_8, WCon{+c2_9, WCon{+c2_10, WCon{+c2_11, WCon{+c2_12, WCon{+c2_13, WCon{+c2_14, WCon{+c2_15, WCon{+c2_16, WCon{+c2_17, WCon{+c2_18, WCon{+c2_19, WCon{+c2_20, WCon{+c2_21, WCon{+c2_22, WCon{+c2_23, WCon{+c2_24, WCon{+c2_25, WCon{+c2_26, WCon{+c2_27, WCon{+c2_28, WCon{+c2_29, WCon{+c2_30, WCon{+c2_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v_0, WCon{v_1, WCon{v_2, WCon{v_3, WCon{v_4, WCon{v_5, WCon{v_6, WCon{v_7, WCon{v_8, WCon{v_9, WCon{v_10, WCon{v_11, WCon{v_12, WCon{v_13, WCon{v_14, WCon{v_15, WCon{v_16, WCon{v_17, WCon{v_18, WCon{v_19, WCon{v_20, WCon{v_21, WCon{v_22, WCon{v_23, WCon{v_24, WCon{v_25, WCon{v_26, WCon{v_27, WCon{v_28, WCon{v_29, WCon{v_30, WCon{v_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c0w : U32 = U32{WCon{c0_0, WCon{c0_1, WCon{c0_2, WCon{c0_3, WCon{c0_4, WCon{c0_5, WCon{c0_6, WCon{c0_7, WCon{c0_8, WCon{c0_9, WCon{c0_10, WCon{c0_11, WCon{c0_12, WCon{c0_13, WCon{c0_14, WCon{c0_15, WCon{c0_16, WCon{c0_17, WCon{c0_18, WCon{c0_19, WCon{c0_20, WCon{c0_21, WCon{c0_22, WCon{c0_23, WCon{c0_24, WCon{c0_25, WCon{c0_26, WCon{c0_27, WCon{c0_28, WCon{c0_29, WCon{c0_30, WCon{c0_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c1w : U32 = U32{WCon{c1_0, WCon{c1_1, WCon{c1_2, WCon{c1_3, WCon{c1_4, WCon{c1_5, WCon{c1_6, WCon{c1_7, WCon{c1_8, WCon{c1_9, WCon{c1_10, WCon{c1_11, WCon{c1_12, WCon{c1_13, WCon{c1_14, WCon{c1_15, WCon{c1_16, WCon{c1_17, WCon{c1_18, WCon{c1_19, WCon{c1_20, WCon{c1_21, WCon{c1_22, WCon{c1_23, WCon{c1_24, WCon{c1_25, WCon{c1_26, WCon{c1_27, WCon{c1_28, WCon{c1_29, WCon{c1_30, WCon{c1_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c2w : U32 = U32{WCon{c2_0, WCon{c2_1, WCon{c2_2, WCon{c2_3, WCon{c2_4, WCon{c2_5, WCon{c2_6, WCon{c2_7, WCon{c2_8, WCon{c2_9, WCon{c2_10, WCon{c2_11, WCon{c2_12, WCon{c2_13, WCon{c2_14, WCon{c2_15, WCon{c2_16, WCon{c2_17, WCon{c2_18, WCon{c2_19, WCon{c2_20, WCon{c2_21, WCon{c2_22, WCon{c2_23, WCon{c2_24, WCon{c2_25, WCon{c2_26, WCon{c2_27, WCon{c2_28, WCon{c2_29, WCon{c2_30, WCon{c2_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WProof.u32_ext(U32{Field.low(32n, 8n, Field.word(U32.shrn(U32.shrn(acc(acc(acc(acc(vw, sext(grp3(Bytes.b8(c0w), Bytes.b8(c1w), Bytes.b8(c2w)), 18n)), sext(grp3(Bytes.b8(c0w), Bytes.b8(c1w), Bytes.b8(c2w)), 12n)), sext(grp3(Bytes.b8(c0w), Bytes.b8(c1w), Bytes.b8(c2w)), 6n)), sext(grp3(Bytes.b8(c0w), Bytes.b8(c1w), Bytes.b8(c2w)), 0n)), 0n), 8n)))}, U32{Field.low(32n, 8n, Field.word(c1w))},
        (bit2(c1_0, c2_8), (bit2(c1_1, c2_9), (bit2(c1_2, c2_10), (bit2(c1_3, c2_11), (bit3(c1_4, c2_12), (bit3(c1_5, c2_13), (bit3(c1_6, c2_14), (bit3(c1_7, c2_15), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))

def g3_1(+v: U32, +c0: U32, +c1: U32, +c2: U32) -> {Bytes.b8(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8n)) == Bytes.b8(c1) : U32}:
  Equal.trans(U32, Bytes.b8(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8n)), U32{Field.low(32n, 8n, Field.word(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8n)))}, Bytes.b8(c1), Field.and_mask_word(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8n), 8),
    Equal.trans(U32, U32{Field.low(32n, 8n, Field.word(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8n)))}, U32{Field.low(32n, 8n, Field.word(c1))}, Bytes.b8(c1), g3_1.bits(v, c0, c1, c2),
      Equal.sym(U32, Bytes.b8(c1), U32{Field.low(32n, 8n, Field.word(c1))}, Field.and_mask_word(c1, 8))))

def g3_0.bits(+v: U32, +c0: U32, +c1: U32, +c2: U32) -> {U32{Field.low(32n, 8n, Field.word(U32.shrn(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8n), 8n)))} == U32{Field.low(32n, 8n, Field.word(c0))} : U32}:
  match v c0 c1 c2:
    case U32{WCon{+v_0, WCon{+v_1, WCon{+v_2, WCon{+v_3, WCon{+v_4, WCon{+v_5, WCon{+v_6, WCon{+v_7, WCon{+v_8, WCon{+v_9, WCon{+v_10, WCon{+v_11, WCon{+v_12, WCon{+v_13, WCon{+v_14, WCon{+v_15, WCon{+v_16, WCon{+v_17, WCon{+v_18, WCon{+v_19, WCon{+v_20, WCon{+v_21, WCon{+v_22, WCon{+v_23, WCon{+v_24, WCon{+v_25, WCon{+v_26, WCon{+v_27, WCon{+v_28, WCon{+v_29, WCon{+v_30, WCon{+v_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c0_0, WCon{+c0_1, WCon{+c0_2, WCon{+c0_3, WCon{+c0_4, WCon{+c0_5, WCon{+c0_6, WCon{+c0_7, WCon{+c0_8, WCon{+c0_9, WCon{+c0_10, WCon{+c0_11, WCon{+c0_12, WCon{+c0_13, WCon{+c0_14, WCon{+c0_15, WCon{+c0_16, WCon{+c0_17, WCon{+c0_18, WCon{+c0_19, WCon{+c0_20, WCon{+c0_21, WCon{+c0_22, WCon{+c0_23, WCon{+c0_24, WCon{+c0_25, WCon{+c0_26, WCon{+c0_27, WCon{+c0_28, WCon{+c0_29, WCon{+c0_30, WCon{+c0_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c1_0, WCon{+c1_1, WCon{+c1_2, WCon{+c1_3, WCon{+c1_4, WCon{+c1_5, WCon{+c1_6, WCon{+c1_7, WCon{+c1_8, WCon{+c1_9, WCon{+c1_10, WCon{+c1_11, WCon{+c1_12, WCon{+c1_13, WCon{+c1_14, WCon{+c1_15, WCon{+c1_16, WCon{+c1_17, WCon{+c1_18, WCon{+c1_19, WCon{+c1_20, WCon{+c1_21, WCon{+c1_22, WCon{+c1_23, WCon{+c1_24, WCon{+c1_25, WCon{+c1_26, WCon{+c1_27, WCon{+c1_28, WCon{+c1_29, WCon{+c1_30, WCon{+c1_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c2_0, WCon{+c2_1, WCon{+c2_2, WCon{+c2_3, WCon{+c2_4, WCon{+c2_5, WCon{+c2_6, WCon{+c2_7, WCon{+c2_8, WCon{+c2_9, WCon{+c2_10, WCon{+c2_11, WCon{+c2_12, WCon{+c2_13, WCon{+c2_14, WCon{+c2_15, WCon{+c2_16, WCon{+c2_17, WCon{+c2_18, WCon{+c2_19, WCon{+c2_20, WCon{+c2_21, WCon{+c2_22, WCon{+c2_23, WCon{+c2_24, WCon{+c2_25, WCon{+c2_26, WCon{+c2_27, WCon{+c2_28, WCon{+c2_29, WCon{+c2_30, WCon{+c2_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v_0, WCon{v_1, WCon{v_2, WCon{v_3, WCon{v_4, WCon{v_5, WCon{v_6, WCon{v_7, WCon{v_8, WCon{v_9, WCon{v_10, WCon{v_11, WCon{v_12, WCon{v_13, WCon{v_14, WCon{v_15, WCon{v_16, WCon{v_17, WCon{v_18, WCon{v_19, WCon{v_20, WCon{v_21, WCon{v_22, WCon{v_23, WCon{v_24, WCon{v_25, WCon{v_26, WCon{v_27, WCon{v_28, WCon{v_29, WCon{v_30, WCon{v_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c0w : U32 = U32{WCon{c0_0, WCon{c0_1, WCon{c0_2, WCon{c0_3, WCon{c0_4, WCon{c0_5, WCon{c0_6, WCon{c0_7, WCon{c0_8, WCon{c0_9, WCon{c0_10, WCon{c0_11, WCon{c0_12, WCon{c0_13, WCon{c0_14, WCon{c0_15, WCon{c0_16, WCon{c0_17, WCon{c0_18, WCon{c0_19, WCon{c0_20, WCon{c0_21, WCon{c0_22, WCon{c0_23, WCon{c0_24, WCon{c0_25, WCon{c0_26, WCon{c0_27, WCon{c0_28, WCon{c0_29, WCon{c0_30, WCon{c0_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c1w : U32 = U32{WCon{c1_0, WCon{c1_1, WCon{c1_2, WCon{c1_3, WCon{c1_4, WCon{c1_5, WCon{c1_6, WCon{c1_7, WCon{c1_8, WCon{c1_9, WCon{c1_10, WCon{c1_11, WCon{c1_12, WCon{c1_13, WCon{c1_14, WCon{c1_15, WCon{c1_16, WCon{c1_17, WCon{c1_18, WCon{c1_19, WCon{c1_20, WCon{c1_21, WCon{c1_22, WCon{c1_23, WCon{c1_24, WCon{c1_25, WCon{c1_26, WCon{c1_27, WCon{c1_28, WCon{c1_29, WCon{c1_30, WCon{c1_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c2w : U32 = U32{WCon{c2_0, WCon{c2_1, WCon{c2_2, WCon{c2_3, WCon{c2_4, WCon{c2_5, WCon{c2_6, WCon{c2_7, WCon{c2_8, WCon{c2_9, WCon{c2_10, WCon{c2_11, WCon{c2_12, WCon{c2_13, WCon{c2_14, WCon{c2_15, WCon{c2_16, WCon{c2_17, WCon{c2_18, WCon{c2_19, WCon{c2_20, WCon{c2_21, WCon{c2_22, WCon{c2_23, WCon{c2_24, WCon{c2_25, WCon{c2_26, WCon{c2_27, WCon{c2_28, WCon{c2_29, WCon{c2_30, WCon{c2_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WProof.u32_ext(U32{Field.low(32n, 8n, Field.word(U32.shrn(U32.shrn(U32.shrn(acc(acc(acc(acc(vw, sext(grp3(Bytes.b8(c0w), Bytes.b8(c1w), Bytes.b8(c2w)), 18n)), sext(grp3(Bytes.b8(c0w), Bytes.b8(c1w), Bytes.b8(c2w)), 12n)), sext(grp3(Bytes.b8(c0w), Bytes.b8(c1w), Bytes.b8(c2w)), 6n)), sext(grp3(Bytes.b8(c0w), Bytes.b8(c1w), Bytes.b8(c2w)), 0n)), 0n), 8n), 8n)))}, U32{Field.low(32n, 8n, Field.word(c0w))},
        (bit4(c0_0, c1_8, c2_16), (bit4(c0_1, c1_9, c2_17), (bit5(c0_2, c1_10, c2_18), (bit5(c0_3, c1_11, c2_19), (bit5(c0_4, c1_12, c2_20), (bit5(c0_5, c1_13, c2_21), (bit5(c0_6, c1_14, c2_22), (bit5(c0_7, c1_15, c2_23), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))

def g3_0(+v: U32, +c0: U32, +c1: U32, +c2: U32) -> {Bytes.b8(U32.shrn(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8n), 8n)) == Bytes.b8(c0) : U32}:
  Equal.trans(U32, Bytes.b8(U32.shrn(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8n), 8n)), U32{Field.low(32n, 8n, Field.word(U32.shrn(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8n), 8n)))}, Bytes.b8(c0), Field.and_mask_word(U32.shrn(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8n), 8n), 8),
    Equal.trans(U32, U32{Field.low(32n, 8n, Field.word(U32.shrn(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 18n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 12n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 6n)), sext(grp3(Bytes.b8(c0), Bytes.b8(c1), Bytes.b8(c2)), 0n)), 0n), 8n), 8n)))}, U32{Field.low(32n, 8n, Field.word(c0))}, Bytes.b8(c0), g3_0.bits(v, c0, c1, c2),
      Equal.sym(U32, Bytes.b8(c0), U32{Field.low(32n, 8n, Field.word(c0))}, Field.and_mask_word(c0, 8))))

def t1_0.bits(+v: U32, +c0: U32) -> {U32{Field.low(32n, 8n, Field.word(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp1(Bytes.b8(c0)), 16n), 18n)), sext(U32.shln(grp1(Bytes.b8(c0)), 16n), 12n)), 64), 64), 16n)))} == U32{Field.low(32n, 8n, Field.word(c0))} : U32}:
  match v c0:
    case U32{WCon{+v_0, WCon{+v_1, WCon{+v_2, WCon{+v_3, WCon{+v_4, WCon{+v_5, WCon{+v_6, WCon{+v_7, WCon{+v_8, WCon{+v_9, WCon{+v_10, WCon{+v_11, WCon{+v_12, WCon{+v_13, WCon{+v_14, WCon{+v_15, WCon{+v_16, WCon{+v_17, WCon{+v_18, WCon{+v_19, WCon{+v_20, WCon{+v_21, WCon{+v_22, WCon{+v_23, WCon{+v_24, WCon{+v_25, WCon{+v_26, WCon{+v_27, WCon{+v_28, WCon{+v_29, WCon{+v_30, WCon{+v_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c0_0, WCon{+c0_1, WCon{+c0_2, WCon{+c0_3, WCon{+c0_4, WCon{+c0_5, WCon{+c0_6, WCon{+c0_7, WCon{+c0_8, WCon{+c0_9, WCon{+c0_10, WCon{+c0_11, WCon{+c0_12, WCon{+c0_13, WCon{+c0_14, WCon{+c0_15, WCon{+c0_16, WCon{+c0_17, WCon{+c0_18, WCon{+c0_19, WCon{+c0_20, WCon{+c0_21, WCon{+c0_22, WCon{+c0_23, WCon{+c0_24, WCon{+c0_25, WCon{+c0_26, WCon{+c0_27, WCon{+c0_28, WCon{+c0_29, WCon{+c0_30, WCon{+c0_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v_0, WCon{v_1, WCon{v_2, WCon{v_3, WCon{v_4, WCon{v_5, WCon{v_6, WCon{v_7, WCon{v_8, WCon{v_9, WCon{v_10, WCon{v_11, WCon{v_12, WCon{v_13, WCon{v_14, WCon{v_15, WCon{v_16, WCon{v_17, WCon{v_18, WCon{v_19, WCon{v_20, WCon{v_21, WCon{v_22, WCon{v_23, WCon{v_24, WCon{v_25, WCon{v_26, WCon{v_27, WCon{v_28, WCon{v_29, WCon{v_30, WCon{v_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c0w : U32 = U32{WCon{c0_0, WCon{c0_1, WCon{c0_2, WCon{c0_3, WCon{c0_4, WCon{c0_5, WCon{c0_6, WCon{c0_7, WCon{c0_8, WCon{c0_9, WCon{c0_10, WCon{c0_11, WCon{c0_12, WCon{c0_13, WCon{c0_14, WCon{c0_15, WCon{c0_16, WCon{c0_17, WCon{c0_18, WCon{c0_19, WCon{c0_20, WCon{c0_21, WCon{c0_22, WCon{c0_23, WCon{c0_24, WCon{c0_25, WCon{c0_26, WCon{c0_27, WCon{c0_28, WCon{c0_29, WCon{c0_30, WCon{c0_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WProof.u32_ext(U32{Field.low(32n, 8n, Field.word(U32.shrn(acc(acc(acc(acc(vw, sext(U32.shln(grp1(Bytes.b8(c0w)), 16n), 18n)), sext(U32.shln(grp1(Bytes.b8(c0w)), 16n), 12n)), 64), 64), 16n)))}, U32{Field.low(32n, 8n, Field.word(c0w))},
        (bit6(c0_0), (bit6(c0_1), (bit7(c0_2), (bit7(c0_3), (bit7(c0_4), (bit7(c0_5), (bit7(c0_6), (bit7(c0_7), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))

def t1_0(+v: U32, +c0: U32) -> {Bytes.b8(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp1(Bytes.b8(c0)), 16n), 18n)), sext(U32.shln(grp1(Bytes.b8(c0)), 16n), 12n)), 64), 64), 16n)) == Bytes.b8(c0) : U32}:
  Equal.trans(U32, Bytes.b8(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp1(Bytes.b8(c0)), 16n), 18n)), sext(U32.shln(grp1(Bytes.b8(c0)), 16n), 12n)), 64), 64), 16n)), U32{Field.low(32n, 8n, Field.word(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp1(Bytes.b8(c0)), 16n), 18n)), sext(U32.shln(grp1(Bytes.b8(c0)), 16n), 12n)), 64), 64), 16n)))}, Bytes.b8(c0), Field.and_mask_word(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp1(Bytes.b8(c0)), 16n), 18n)), sext(U32.shln(grp1(Bytes.b8(c0)), 16n), 12n)), 64), 64), 16n), 8),
    Equal.trans(U32, U32{Field.low(32n, 8n, Field.word(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp1(Bytes.b8(c0)), 16n), 18n)), sext(U32.shln(grp1(Bytes.b8(c0)), 16n), 12n)), 64), 64), 16n)))}, U32{Field.low(32n, 8n, Field.word(c0))}, Bytes.b8(c0), t1_0.bits(v, c0),
      Equal.sym(U32, Bytes.b8(c0), U32{Field.low(32n, 8n, Field.word(c0))}, Field.and_mask_word(c0, 8))))

def t2_1.bits(+v: U32, +c0: U32, +c1: U32) -> {U32{Field.low(32n, 8n, Field.word(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n)))} == U32{Field.low(32n, 8n, Field.word(c1))} : U32}:
  match v c0 c1:
    case U32{WCon{+v_0, WCon{+v_1, WCon{+v_2, WCon{+v_3, WCon{+v_4, WCon{+v_5, WCon{+v_6, WCon{+v_7, WCon{+v_8, WCon{+v_9, WCon{+v_10, WCon{+v_11, WCon{+v_12, WCon{+v_13, WCon{+v_14, WCon{+v_15, WCon{+v_16, WCon{+v_17, WCon{+v_18, WCon{+v_19, WCon{+v_20, WCon{+v_21, WCon{+v_22, WCon{+v_23, WCon{+v_24, WCon{+v_25, WCon{+v_26, WCon{+v_27, WCon{+v_28, WCon{+v_29, WCon{+v_30, WCon{+v_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c0_0, WCon{+c0_1, WCon{+c0_2, WCon{+c0_3, WCon{+c0_4, WCon{+c0_5, WCon{+c0_6, WCon{+c0_7, WCon{+c0_8, WCon{+c0_9, WCon{+c0_10, WCon{+c0_11, WCon{+c0_12, WCon{+c0_13, WCon{+c0_14, WCon{+c0_15, WCon{+c0_16, WCon{+c0_17, WCon{+c0_18, WCon{+c0_19, WCon{+c0_20, WCon{+c0_21, WCon{+c0_22, WCon{+c0_23, WCon{+c0_24, WCon{+c0_25, WCon{+c0_26, WCon{+c0_27, WCon{+c0_28, WCon{+c0_29, WCon{+c0_30, WCon{+c0_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c1_0, WCon{+c1_1, WCon{+c1_2, WCon{+c1_3, WCon{+c1_4, WCon{+c1_5, WCon{+c1_6, WCon{+c1_7, WCon{+c1_8, WCon{+c1_9, WCon{+c1_10, WCon{+c1_11, WCon{+c1_12, WCon{+c1_13, WCon{+c1_14, WCon{+c1_15, WCon{+c1_16, WCon{+c1_17, WCon{+c1_18, WCon{+c1_19, WCon{+c1_20, WCon{+c1_21, WCon{+c1_22, WCon{+c1_23, WCon{+c1_24, WCon{+c1_25, WCon{+c1_26, WCon{+c1_27, WCon{+c1_28, WCon{+c1_29, WCon{+c1_30, WCon{+c1_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v_0, WCon{v_1, WCon{v_2, WCon{v_3, WCon{v_4, WCon{v_5, WCon{v_6, WCon{v_7, WCon{v_8, WCon{v_9, WCon{v_10, WCon{v_11, WCon{v_12, WCon{v_13, WCon{v_14, WCon{v_15, WCon{v_16, WCon{v_17, WCon{v_18, WCon{v_19, WCon{v_20, WCon{v_21, WCon{v_22, WCon{v_23, WCon{v_24, WCon{v_25, WCon{v_26, WCon{v_27, WCon{v_28, WCon{v_29, WCon{v_30, WCon{v_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c0w : U32 = U32{WCon{c0_0, WCon{c0_1, WCon{c0_2, WCon{c0_3, WCon{c0_4, WCon{c0_5, WCon{c0_6, WCon{c0_7, WCon{c0_8, WCon{c0_9, WCon{c0_10, WCon{c0_11, WCon{c0_12, WCon{c0_13, WCon{c0_14, WCon{c0_15, WCon{c0_16, WCon{c0_17, WCon{c0_18, WCon{c0_19, WCon{c0_20, WCon{c0_21, WCon{c0_22, WCon{c0_23, WCon{c0_24, WCon{c0_25, WCon{c0_26, WCon{c0_27, WCon{c0_28, WCon{c0_29, WCon{c0_30, WCon{c0_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c1w : U32 = U32{WCon{c1_0, WCon{c1_1, WCon{c1_2, WCon{c1_3, WCon{c1_4, WCon{c1_5, WCon{c1_6, WCon{c1_7, WCon{c1_8, WCon{c1_9, WCon{c1_10, WCon{c1_11, WCon{c1_12, WCon{c1_13, WCon{c1_14, WCon{c1_15, WCon{c1_16, WCon{c1_17, WCon{c1_18, WCon{c1_19, WCon{c1_20, WCon{c1_21, WCon{c1_22, WCon{c1_23, WCon{c1_24, WCon{c1_25, WCon{c1_26, WCon{c1_27, WCon{c1_28, WCon{c1_29, WCon{c1_30, WCon{c1_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WProof.u32_ext(U32{Field.low(32n, 8n, Field.word(U32.shrn(acc(acc(acc(acc(vw, sext(U32.shln(grp2(Bytes.b8(c0w), Bytes.b8(c1w)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0w), Bytes.b8(c1w)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0w), Bytes.b8(c1w)), 8n), 6n)), 64), 8n)))}, U32{Field.low(32n, 8n, Field.word(c1w))},
        (bit8(c1_0), (bit8(c1_1), (bit8(c1_2), (bit8(c1_3), (bit9(c1_4), (bit9(c1_5), (bit9(c1_6), (bit9(c1_7), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))

def t2_1(+v: U32, +c0: U32, +c1: U32) -> {Bytes.b8(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n)) == Bytes.b8(c1) : U32}:
  Equal.trans(U32, Bytes.b8(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n)), U32{Field.low(32n, 8n, Field.word(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n)))}, Bytes.b8(c1), Field.and_mask_word(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n), 8),
    Equal.trans(U32, U32{Field.low(32n, 8n, Field.word(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n)))}, U32{Field.low(32n, 8n, Field.word(c1))}, Bytes.b8(c1), t2_1.bits(v, c0, c1),
      Equal.sym(U32, Bytes.b8(c1), U32{Field.low(32n, 8n, Field.word(c1))}, Field.and_mask_word(c1, 8))))

def t2_0.bits(+v: U32, +c0: U32, +c1: U32) -> {U32{Field.low(32n, 8n, Field.word(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n), 8n)))} == U32{Field.low(32n, 8n, Field.word(c0))} : U32}:
  match v c0 c1:
    case U32{WCon{+v_0, WCon{+v_1, WCon{+v_2, WCon{+v_3, WCon{+v_4, WCon{+v_5, WCon{+v_6, WCon{+v_7, WCon{+v_8, WCon{+v_9, WCon{+v_10, WCon{+v_11, WCon{+v_12, WCon{+v_13, WCon{+v_14, WCon{+v_15, WCon{+v_16, WCon{+v_17, WCon{+v_18, WCon{+v_19, WCon{+v_20, WCon{+v_21, WCon{+v_22, WCon{+v_23, WCon{+v_24, WCon{+v_25, WCon{+v_26, WCon{+v_27, WCon{+v_28, WCon{+v_29, WCon{+v_30, WCon{+v_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c0_0, WCon{+c0_1, WCon{+c0_2, WCon{+c0_3, WCon{+c0_4, WCon{+c0_5, WCon{+c0_6, WCon{+c0_7, WCon{+c0_8, WCon{+c0_9, WCon{+c0_10, WCon{+c0_11, WCon{+c0_12, WCon{+c0_13, WCon{+c0_14, WCon{+c0_15, WCon{+c0_16, WCon{+c0_17, WCon{+c0_18, WCon{+c0_19, WCon{+c0_20, WCon{+c0_21, WCon{+c0_22, WCon{+c0_23, WCon{+c0_24, WCon{+c0_25, WCon{+c0_26, WCon{+c0_27, WCon{+c0_28, WCon{+c0_29, WCon{+c0_30, WCon{+c0_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{+c1_0, WCon{+c1_1, WCon{+c1_2, WCon{+c1_3, WCon{+c1_4, WCon{+c1_5, WCon{+c1_6, WCon{+c1_7, WCon{+c1_8, WCon{+c1_9, WCon{+c1_10, WCon{+c1_11, WCon{+c1_12, WCon{+c1_13, WCon{+c1_14, WCon{+c1_15, WCon{+c1_16, WCon{+c1_17, WCon{+c1_18, WCon{+c1_19, WCon{+c1_20, WCon{+c1_21, WCon{+c1_22, WCon{+c1_23, WCon{+c1_24, WCon{+c1_25, WCon{+c1_26, WCon{+c1_27, WCon{+c1_28, WCon{+c1_29, WCon{+c1_30, WCon{+c1_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +vw : U32 = U32{WCon{v_0, WCon{v_1, WCon{v_2, WCon{v_3, WCon{v_4, WCon{v_5, WCon{v_6, WCon{v_7, WCon{v_8, WCon{v_9, WCon{v_10, WCon{v_11, WCon{v_12, WCon{v_13, WCon{v_14, WCon{v_15, WCon{v_16, WCon{v_17, WCon{v_18, WCon{v_19, WCon{v_20, WCon{v_21, WCon{v_22, WCon{v_23, WCon{v_24, WCon{v_25, WCon{v_26, WCon{v_27, WCon{v_28, WCon{v_29, WCon{v_30, WCon{v_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c0w : U32 = U32{WCon{c0_0, WCon{c0_1, WCon{c0_2, WCon{c0_3, WCon{c0_4, WCon{c0_5, WCon{c0_6, WCon{c0_7, WCon{c0_8, WCon{c0_9, WCon{c0_10, WCon{c0_11, WCon{c0_12, WCon{c0_13, WCon{c0_14, WCon{c0_15, WCon{c0_16, WCon{c0_17, WCon{c0_18, WCon{c0_19, WCon{c0_20, WCon{c0_21, WCon{c0_22, WCon{c0_23, WCon{c0_24, WCon{c0_25, WCon{c0_26, WCon{c0_27, WCon{c0_28, WCon{c0_29, WCon{c0_30, WCon{c0_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      +c1w : U32 = U32{WCon{c1_0, WCon{c1_1, WCon{c1_2, WCon{c1_3, WCon{c1_4, WCon{c1_5, WCon{c1_6, WCon{c1_7, WCon{c1_8, WCon{c1_9, WCon{c1_10, WCon{c1_11, WCon{c1_12, WCon{c1_13, WCon{c1_14, WCon{c1_15, WCon{c1_16, WCon{c1_17, WCon{c1_18, WCon{c1_19, WCon{c1_20, WCon{c1_21, WCon{c1_22, WCon{c1_23, WCon{c1_24, WCon{c1_25, WCon{c1_26, WCon{c1_27, WCon{c1_28, WCon{c1_29, WCon{c1_30, WCon{c1_31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WProof.u32_ext(U32{Field.low(32n, 8n, Field.word(U32.shrn(U32.shrn(acc(acc(acc(acc(vw, sext(U32.shln(grp2(Bytes.b8(c0w), Bytes.b8(c1w)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0w), Bytes.b8(c1w)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0w), Bytes.b8(c1w)), 8n), 6n)), 64), 8n), 8n)))}, U32{Field.low(32n, 8n, Field.word(c0w))},
        (bit10(c0_0, c1_8), (bit10(c0_1, c1_9), (bit11(c0_2, c1_10), (bit11(c0_3, c1_11), (bit11(c0_4, c1_12), (bit11(c0_5, c1_13), (bit11(c0_6, c1_14), (bit11(c0_7, c1_15), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))

def t2_0(+v: U32, +c0: U32, +c1: U32) -> {Bytes.b8(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n), 8n)) == Bytes.b8(c0) : U32}:
  Equal.trans(U32, Bytes.b8(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n), 8n)), U32{Field.low(32n, 8n, Field.word(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n), 8n)))}, Bytes.b8(c0), Field.and_mask_word(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n), 8n), 8),
    Equal.trans(U32, U32{Field.low(32n, 8n, Field.word(U32.shrn(U32.shrn(acc(acc(acc(acc(v, sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 18n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 12n)), sext(U32.shln(grp2(Bytes.b8(c0), Bytes.b8(c1)), 8n), 6n)), 64), 8n), 8n)))}, U32{Field.low(32n, 8n, Field.word(c0))}, Bytes.b8(c0), t2_0.bits(v, c0, c1),
      Equal.sym(U32, Bytes.b8(c0), U32{Field.low(32n, 8n, Field.word(c0))}, Field.and_mask_word(c0, 8))))
