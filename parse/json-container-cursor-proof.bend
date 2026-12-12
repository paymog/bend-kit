import Base
import ./json-valid.bend as Domain
import ./json-quoted-agreement-proof.bend as Quote
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../encoding/utf8-spec.bend as Utf8
import ../regex/utf8-input-proof.bend as Enc
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree

def append(+p: String,+r: String) ->
    {Wire.bytes(p ++ r) == List.append(&2,U32,Wire.bytes(p),Wire.bytes(r)) : List<&2,U32>}:
  %Equal.sym(String,Utf8.encode(p ++ r),Utf8.encode(p) ++ Utf8.encode(r),Enc.encode.append(p,r)) :
    {Domain.codes(_) == List.append(&2,U32,Wire.bytes(p),Wire.bytes(r)) : List<&2,U32>}
  Quote.code_append(Utf8.encode(p),Utf8.encode(r))

def drop(+p: String,+r: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,cur: Scan.Cur(Wire.bytes(p ++ r),t,n,i)) ->
    Scan.Cur(Wire.bytes(r),t,n,Offset.advance(Scan.len(Wire.bytes(p)),i)):
  Suffix.cursor_after(Wire.bytes(p),Wire.bytes(r),t,n,i,(%append(p,r) : Scan.Cur(_,t,n,i); cur))
