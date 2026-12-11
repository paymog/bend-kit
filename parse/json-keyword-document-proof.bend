import Base
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-prefix-proof.bend as Prefix
import ./json-keyword-proof.bend as Good
import ./json-keyword-rejection-proof.bend as Bad
import ../json/scan-proof.bend as Scan
import ../json/parser-proof.bend as K
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def replay(+w: String,+lit: K.Literal,+tail: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    text: Domain.Text(w ++ Bad.headed(lit,tail),lim),spelling: Prefix.Prefix<K.literal.text(lit),Bad.headed(lit,tail)>) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(w ++ Bad.headed(lit,tail)))) == J.parse(w ++ Bad.headed(lit,tail)) : Maybe<&2,J.Val>}:
  match spelling:
    case Prefix.Found{+s,same}:
      +src = w ++ Bad.headed(lit,tail)
      +full = Good.source(w,lit,s)
      +eq = Equal.cong(String,String,t => w ++ t,Bad.headed(lit,tail),K.literal.text(lit) ++ s,same)
      %Equal.sym(String,src,full,eq) : {Project.result(Ref.parse.bytes(Ref.utf8(_))) == J.parse(_) : Maybe<&2,J.Val>}
      Good.document(w,lit,s,lim,cap,white,(%eq : Domain.Text(_,lim); text))
    case Prefix.Missing{miss}: Bad.document(w,lit,tail,lim,cap,white,text,miss)

def document(+w: String,+lit: K.Literal,+tail: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    text: Domain.Text(w ++ Bad.headed(lit,tail),lim)) ->
    {Project.result(Ref.parse.bytes(Ref.utf8(w ++ Bad.headed(lit,tail)))) == J.parse(w ++ Bad.headed(lit,tail)) : Maybe<&2,J.Val>}:
  replay(w,lit,tail,lim,cap,white,text,Prefix.prefix(K.literal.text(lit),Bad.headed(lit,tail)))
