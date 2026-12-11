import Base
import ./json-valid.bend as Domain
import ./json-payload-proof.bend as Payload
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-roundtrip-proof.bend as Round
import ../json/scan-proof.bend as Scan
import ../json/value-model.bend as Model
import ../json/writer-proof.bend as Writer
import ../json/roundtrip-proof.bend as Reads
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def count(+s: String) -> U32:
  Local.count(Utf8.encode(s),0)

def tree(+s: String) -> Tree.Tree<U32>:
  Packed.from_string(Utf8.encode(s))

def bytes(+s: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),h: Domain.Text(s,lim)) ->
    {Ref.utf8(s) == Bytes.Bytes{count(s),Tree.reify(U32,tree(s))} : Bytes.Bytes}:
  Equal.trans(Bytes.Bytes,Ref.utf8(s),Bytes.from_string(Utf8.encode(s)),Bytes.Bytes{count(s),Tree.reify(U32,tree(s))},
    Payload.packed(s,lim,cap,h),
    Equal.sym(Bytes.Bytes,Bytes.Bytes{count(s),Tree.reify(U32,tree(s))},Bytes.from_string(Utf8.encode(s)),Writer.canonical(Utf8.encode(s))))

def code_count(s: String) -> {Scan.len(Domain.codes(s)) == String.length(s) : Nat}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{c},+tail}:
      Equal.cong(Nat,Nat,n => 1n+n,Scan.len(Domain.codes(tail)),String.length(tail),code_count(tail))

def cursor(+s: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),h: Domain.Text(s,lim)) ->
    Scan.Cur(Domain.codes(Utf8.encode(s)),tree(s),count(s),0):
  (+valid,+bound) = h
  +b = Utf8.encode(s)
  +xs = Domain.codes(b)
  +t = tree(s)
  +n = count(s)
  read : Packed.Reads(b,t,0) = (%Round.mask(s,valid) : Packed.Reads(_,t,0); Packed.canonical_reads(b,SNil{},lim,bound,cap))
  as_text : Packed.Reads(Model.byte.text(xs),t,0) = (%Equal.sym(String,Model.byte.text(xs),b,Payload.byte_text(b)) : Packed.Reads(_,t,0); read)
  +exact : {Scan.len(xs) == U32.to_nat(n) : Nat} = Equal.trans(Nat,Scan.len(xs),String.length(b),U32.to_nat(n),code_count(b),
    Equal.sym(Nat,U32.to_nat(n),String.length(b),Packed.canonical_length(b,lim,bound,cap)))
  (Reads.at.reads(xs,t,0,as_text),Equal.trans(Nat,Nat.add(Scan.len(xs),0n),Scan.len(xs),U32.to_nat(n),N.add_zero(Scan.len(xs)),exact))
