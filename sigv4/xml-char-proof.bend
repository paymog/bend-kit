import Base
import ./xml.bend as X
import ./xml-decimal-proof.bend as Decimal
import ./LAWS.bend as Laws

def union(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool) ->
    {a || b || c || d || e || f == a || (b || (c || (d || (e || (f || False{}))))) : Bool}:
  match a b c d e f:
    case True{} _ _ _ _ _:
      {==}
    case False{} True{} _ _ _ _:
      {==}
    case False{} False{} True{} _ _ _:
      {==}
    case False{} False{} False{} True{} _ _:
      {==}
    case False{} False{} False{} False{} True{} _:
      {==}
    case False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{}:
      {==}

def char(+c: U32) -> {X.ent.char(Some{c}) == Bool.pick(Maybe<&2, U32>, Laws.legal_xml_char(c), Some{c}, None{}) : Maybe<&2, U32>}:
  %union(U32.is_eq(c, 9), U32.is_eq(c, 10), U32.is_eq(c, 13),
      U32.is_le(32, c) && U32.is_le(c, 55295),
      U32.is_le(57344, c) && U32.is_le(c, 65533),
      U32.is_le(65536, c) && U32.is_le(c, 1114111)) :
    {X.ent.char(Some{c}) == Bool.pick(Maybe<&2, U32>, _, Some{c}, None{}) : Maybe<&2, U32>}
  {==}

def decimal(+c: U32) ->
    {X.ent("#" ++ U32.show(c)) == Bool.pick(Maybe<&2, U32>, Laws.legal_xml_char(c), Some{c}, None{}) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, X.ent("#" ++ U32.show(c)), X.ent.char(Some{c}),
    Bool.pick(Maybe<&2, U32>, Laws.legal_xml_char(c), Some{c}, None{}), Decimal.ent(c), char(c))
