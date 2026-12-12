import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-reference.bend as Project
import ./json-recursive-driver-proof.bend as Driver
import ./json-document-end-proof.bend as End
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-whitespace-split-proof.bend as Split
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-whitespace-proof.bend as Space
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N


def split(+s: String,+o: U32,+sf: Nat,+pf: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,-rv: Ref.Val,+v: J.Val,
    view: Split.Split<s>,cur: Scan.Cur(Wire.bytes(s),t,n,i),room: N.le(U32.to_nat(n),g),valid: Utf8.scalars(s),same: {Project.value(rv) == v : J.Val}) ->
    {Project.result(Space.run(3n+pf,g,t,n,Ref.BAfter{rv,i,Nil{}},0)) == Driver.after(1n+sf,P.Cur{s,o,String.length(s)},v,Nil{}) : Maybe<&2,J.Val>}:
  Split.Split{+w,+rest,+form,white,stop} = view
  +whites = Suffix.white_data(w,white)
  +nonspace = Suffix.stop_data(rest,stop)
  +full = w ++ rest
  +tail = Suffix.valid_tail(w,rest,(%form : Utf8.scalars(_); valid))
  +at : Scan.Cur(Wire.bytes(full),t,n,i) = (%form : Scan.Cur(Wire.bytes(_),t,n,i); cur)
  +result = End.at_eof(rest,v)
  -decoded = Project.value(rv)
  +text = Driver.after(1n+sf,P.Cur{s,o,String.length(s)},v,Nil{})
  +string : {text == result : Maybe<&2,J.Val>} =
    (%Equal.sym(String,s,full,form) : {Driver.after(1n+sf,P.Cur{_,o,String.length(s)},v,Nil{}) == result : Maybe<&2,J.Val>}
     End.string_split(w,rest,o,String.length(s),v,Space.chars_ok(w,whites),Suffix.string_stop(rest,nonspace)))
  -packed = Space.run(3n+pf,g,t,n,Ref.BAfter{rv,i,Nil{}},0)
  Equal.trans(Maybe<&2,J.Val>,Project.result(packed),End.at_eof(rest,decoded),text,
    Suffix.packed_suffix(w,rest,pf,g,t,n,i,rv,at,room,whites,nonspace,tail),
    Equal.trans(Maybe<&2,J.Val>,End.at_eof(rest,decoded),result,text,
      Equal.cong(J.Val,Maybe<&2,J.Val>,x => End.at_eof(rest,x),decoded,v,same),Equal.sym(Maybe<&2,J.Val>,text,result,string)))

def after(+s: String,+o: U32,+sf: Nat,+pf: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,-rv: Ref.Val,+v: J.Val,
    cur: Scan.Cur(Wire.bytes(s),t,n,i),room: N.le(U32.to_nat(n),g),valid: Utf8.scalars(s),same: {Project.value(rv) == v : J.Val}) ->
    {Project.result(Space.run(3n+pf,g,t,n,Ref.BAfter{rv,i,Nil{}},0)) == Driver.after(1n+sf,P.Cur{s,o,String.length(s)},v,Nil{}) : Maybe<&2,J.Val>}:
  split(s,o,sf,pf,g,t,n,i,rv,v,Split.split(s),cur,room,valid,same)
