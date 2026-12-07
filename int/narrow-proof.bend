import Base
import ./int.bend as Int
import ./LAWS.bend as Laws

def and_head(c: Cmp, a: Bool, b: Bool, h: {Cmp.is_le(c) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp.fin(Bool.and(a, b), b, c)) == True{} : Bool}:
  match c a b:
    case LT{} _ _:
      {==}
    case EQ{} False{} False{}:
      {==}
    case EQ{} False{} True{}:
      {==}
    case EQ{} True{} False{}:
      {==}
    case EQ{} True{} True{}:
      {==}
    case GT{} _ _:
      h

def and_bound(+n: Nat, a: Word(n), +b: Word(n)) ->
  {Cmp.is_le(Word.cmp(n, Word.and(n, a, b), b)) == True{} : Bool}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+ +p WCon{+a0, +at} WCon{+b0, +bt}:
      and_head(Word.cmp(p, Word.and(p, at, bt), bt), a0, b0, and_bound(p, at, bt))

def u32_mask_bound(v: U32, m: U32) -> {U32.is_le(U32.and(v, m), m) == True{} : Bool}:
  match v m:
    case U32{a} U32{b}:
      and_bound(32n, a, b)

def Laws.u8_wrap_closed(a, b):
  match a b:
    case Int.U8{+x} Int.U8{+y}:
      (u32_mask_bound(U32.add(x, y), 255), (u32_mask_bound(U32.sub(x, y), 255), u32_mask_bound(U32.mul(x, y), 255)))

def Laws.u16_wrap_closed(a, b):
  match a b:
    case Int.U16{+x} Int.U16{+y}:
      (u32_mask_bound(U32.add(x, y), 65535), (u32_mask_bound(U32.sub(x, y), 65535), u32_mask_bound(U32.mul(x, y), 65535)))
