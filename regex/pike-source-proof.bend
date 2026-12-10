import Base
import ./ast-match-model.bend as D
import ../bytes/append-proof.bend as S

type Source is Data:
  Source{text: String, pos: U32, prev: Maybe<&2, Char>}

def Placed(src: Source, +pos: U32, +prev: Maybe<&2, Char>, +rest: String) -> Data:
  Source{+whole, +base, +before} = src
  +Sigma<String, pre => +Sigma<{whole == pre ++ rest : String}, _ =>
    +Sigma<{pos == S.advance(String.length(pre), base) : U32}, _ => {prev == D.prior(pre, before) : Maybe<&2, Char>}>>>

def start(+s: String, +pos: U32, +prev: Maybe<&2, Char>) -> Placed(Source{s, pos, prev}, pos, prev, s):
  (SNil{}, ({==}, ({==}, {==})))

def prior.snoc(pre: String, +c: Char, +before: Maybe<&2, Char>) ->
    {D.prior(pre ++ SCon{c, SNil{}}, before) == Some{c} : Maybe<&2, Char>}:
  match pre:
    case SNil{}:
      {==}
    case SCon{head, tail}:
      prior.snoc(tail, c, Some{head})

def step(src: Source, +pos: U32, +c: U32, +prev: Maybe<&2, Char>, +rest: String,
    proof: Placed(src, pos, prev, SCon{Chr{c}, rest})) -> Placed(src, (pos + 1 : U32), Some{Chr{c}}, rest):
  Source{+whole, +base, +before} = src
  (+pre, (eq, (index, _))) = proof
  +ch : String = SCon{Chr{c}, SNil{}}
  +p = String.length(pre)
  +q = String.length(pre ++ ch)
  +text : {whole == (pre ++ ch) ++ rest : String} = (
    %Equal.sym(String, (pre ++ ch) ++ rest, pre ++ SCon{Chr{c}, rest}, S.append_assoc(pre, ch, rest)) : {whole == _ : String}
    eq)
  +at : {(pos + 1 : U32) == S.advance(q, base) : U32} = (
    %Equal.sym(U32, pos, S.advance(p, base), index) : {(_ + 1 : U32) == S.advance(q, base) : U32}
    %S.advance_add(p, 1n, base) : {_ == S.advance(q, base) : U32}
    %S.length_append(pre, ch) : {S.advance(_, base) == S.advance(q, base) : U32}
    {==})
  (pre ++ ch, (text, (at, Equal.sym(Maybe<&2, Char>, D.prior(pre ++ ch, before), Some{Chr{c}}, prior.snoc(pre, Chr{c}, before)))))
