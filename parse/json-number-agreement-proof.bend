import Base
import ./json.bend as J
import ./json-reference.bend as Project
import ./json-valid.bend as Domain
import ./json-number-grammar-proof.bend as Grammar
import ./json-number-packed-proof.bend as Packed
import ./json-number-string-proof.bend as StringSide
import ../json/value-model.bend as Model
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fits(+number: Grammar.Number,+lim: Nat,h: Domain.Text(Model.byte.text(Grammar.render(number)),lim)) ->
    N.lt(String.length(Model.byte.text(Grammar.render(number))),lim):
  (scalars,size) = h
  +p = Grammar.render(number)
  +s = Model.byte.text(p)
  +n = String.length(s)
  +bound : N.lt(Nat.add(n,3n),lim) =
    (%Packed.wire_text(p,Grammar.ascii_number(number)) : N.lt(Nat.add(String.length(_),3n),lim); size)
  N.lt_of_le_of_lt(n,Nat.add(n,3n),lim,N.le_add_right(n,3n),bound)

def agreement(+number: Grammar.Number,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+h: Domain.Text(Model.byte.text(Grammar.render(number)),lim)) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(Model.byte.text(Grammar.render(number))))) == J.parse(Model.byte.text(Grammar.render(number))) : Maybe<&2,J.Val>}:
  +s = Model.byte.text(Grammar.render(number))
  Equal.trans(Maybe<&2,J.Val>,Project.result(Ref.parse.bytes(Ref.utf8(s))),Some{J.Num{s}},J.parse(s),
    Packed.projected(number,lim,cap,h),Equal.sym(Maybe<&2,J.Val>,J.parse(s),Some{J.Num{s}},StringSide.document(number,lim,cap,fits(number,lim,h))))

def document(+s: String,+number: Grammar.Number,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    spelling: {Model.byte.text(Grammar.render(number)) == s : String},
    h: Domain.Text(Model.byte.text(Grammar.render(number)),lim)) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(s))) == J.parse(s) : Maybe<&2,J.Val>}:
  %spelling : {Project.result(Ref.parse.bytes(Ref.utf8(_))) == J.parse(_) : Maybe<&2,J.Val>}
  agreement(number,lim,cap,h)
