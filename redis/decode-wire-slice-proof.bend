import Base
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./payload-prefix-proof.bend as Payload
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def drop_prefix(+prefix: String,+rest: String) -> {String.drop(prefix ++ rest,String.length(prefix)) == rest : String}:
  Equal.trans(String,String.drop(prefix ++ rest,String.length(prefix)),Lane.drop_s(String.length(prefix),prefix ++ rest),rest,
    Slice.drop_bridge(prefix ++ rest,String.length(prefix)),Model.drop_append_len(prefix,rest))

def take_field(+field: String,+rest: String) -> {String.take(field ++ rest,String.length(field)) == field : String}:
  Equal.trans(String,String.take(field ++ rest,String.length(field)),Model.take_s(String.length(field),field ++ rest),field,
    Slice.take_bridge(field ++ rest,String.length(field)),Model.take_append_len(field,rest))

def extract(+input: String,+prefix: String,+field: String,+rest: String,+start: Nat,+len: Nat,
    pos: {String.length(prefix) == start : Nat},size: {String.length(field) == len : Nat},
    joined: {prefix ++ (field ++ rest) == input : String}) -> {String.take(String.drop(input,start),len) == field : String}:
  %joined : {String.take(String.drop(_,start),len) == field : String}
  %pos : {String.take(String.drop(prefix ++ (field ++ rest),_),len) == field : String}
  %size : {String.take(String.drop(prefix ++ (field ++ rest),String.length(prefix)),_) == field : String}
  %Equal.sym(String,String.drop(prefix ++ (field ++ rest),String.length(prefix)),field ++ rest,drop_prefix(prefix,field ++ rest)) :
    {String.take(_,String.length(field)) == field : String}
  take_field(field,rest)

def payload_slice(+len: U32,+a: Tree.Tree<U32>,+start: U32,+n: U32,+b: Tree.Tree<U32>,+limit: Nat,
    +fits: N.le(limit,L.pow2(32n)),src: B.Valid<len,a,limit>,field: B.Valid<n,b,limit>,
    text: {String.take(String.drop(B.Text(len,a),U32.to_nat(start)),U32.to_nat(n)) == B.Text(n,b) : String}) ->
    {Bytes.slice(D.Buf(len,a),start,n) == (D.Buf(len,a),D.Buf(n,b)) : Bytes.Bytes & Bytes.Bytes}:
  B.Valid{ca,sa} = src
  B.Valid{cb,sb} = field
  +m = Slice.slice_count(start,n,len)
  +t = Slice.slice_tree(start,n,len,a)
  -same = D.Buf(m,t)
  -target = D.Buf(n,b)
  +s = String.take(String.drop(B.Text(len,a),U32.to_nat(start)),U32.to_nat(n))
  -packed = Bytes.from_string(s)
  to_field : {Bytes.from_string(s) == target : Bytes.Bytes} = (
    %Equal.sym(String,s,B.Text(n,b),text) : {Bytes.from_string(_) == target : Bytes.Bytes}
    Hub.repack(n,b,cb,limit,sb,fits))
  e : {same == target : Bytes.Bytes} = Equal.trans(Bytes.Bytes,same,packed,target,Payload.slice_from_text(start,n,len,a,limit,ca,sa,fits),to_field)
  Equal.trans(Bytes.Bytes & Bytes.Bytes,Bytes.slice(D.Buf(len,a),start,n),(D.Buf(len,a),same),(D.Buf(len,a),target),
    Hub.slice_bridge(len,a,start,n),Equal.cong(Bytes.Bytes,Bytes.Bytes & Bytes.Bytes,x => (D.Buf(len,a),x),same,target,e))
