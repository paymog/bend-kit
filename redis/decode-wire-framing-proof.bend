import Base
import ./pure.bend as R
import ./trace-buffer-proof.bend as B
import ./roundtrip-wire.bend as W
import ./encode-view.bend as V
import ./decode-wire-cursor-proof.bend as C
import ./decode-wire-split-proof.bend as Split
import ./decode-wire-aggregate-proof.bend as Agg
import ./decode-wire-aggregate-path-proof.bend as AP
import ./decode-wire-blob-path-proof.bend as BP
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as Tree

def line_end(+prefix: String,+tag: U32,+text: String) ->
    {C.after_line(prefix,tag,text) == prefix ++ SCon{Chr{tag},text ++ "\r\n"} : String}:
  +after = C.after_line(prefix,tag,text)
  Equal.trans(String,after,after ++ "",prefix ++ SCon{Chr{tag},text ++ "\r\n"},
    Equal.sym(String,after ++ "",after,P.append_nil(after)),C.frame_split(prefix,tag,text,""))

def line_input(+prefix: String,+tag: U32,+body: String,+siblings: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,
    split: {prefix ++ (W.line(SCon{Chr{tag},SNil{}},body,siblings) ++ tail) == B.Text(len,a) : String}) ->
    {prefix ++ SCon{Chr{tag},body ++ ("\r\n" ++ (siblings ++ tail))} == B.Text(len,a) : String}:
  +f = C.after_line(prefix,tag,body)
  +end : String = "\r\n"
  +x = body ++ (end ++ siblings)
  +y = body ++ (end ++ (siblings ++ tail))
  +rew : {x ++ tail == y : String} = (
    %Equal.sym(String,x ++ tail,body ++ ((end ++ siblings) ++ tail),P.append_assoc(body,end ++ siblings,tail)) : {_ == y : String}
    Equal.cong(String,String,String.append(body),(end ++ siblings) ++ tail,end ++ (siblings ++ tail),P.append_assoc(end,siblings,tail)))
  %rew : {prefix ++ SCon{Chr{tag},_} == B.Text(len,a) : String}
  split

def agg_tag(k: Agg.Shape) -> {R.kind.tag(Agg.kind(k)) == SCon{Chr{Agg.tag(k)},SNil{}} : String}:
  match k:
    case Agg.ArrayItems{}: {==}
    case Agg.PairItems{}: {==}
    case Agg.SetItems{}: {==}
    case Agg.AttrItems{}: {==}
    case Agg.PushItems{}: {==}

def agg_wire(+k: Agg.Shape,+xs: List<&2,V.V>,+next: String) ->
    {W.aggregate(Agg.kind(k),W.count(xs),W.wire(xs),next) == SCon{Chr{Agg.tag(k)},AP.header_text(k,xs) ++ ("\r\n" ++ (W.wire(xs) ++ next))} : String}:
  %Equal.sym(String,R.kind.tag(Agg.kind(k)),SCon{Chr{Agg.tag(k)},SNil{}},agg_tag(k)) :
    {(_ ++ AP.header_text(k,xs) ++ "\r\n") ++ (W.wire(xs) ++ next) == SCon{Chr{Agg.tag(k)},AP.header_text(k,xs) ++ ("\r\n" ++ (W.wire(xs) ++ next))} : String}
  Equal.cong(String,String,s => SCon{Chr{Agg.tag(k)},s},(AP.header_text(k,xs) ++ "\r\n") ++ (W.wire(xs) ++ next),
    AP.header_text(k,xs) ++ ("\r\n" ++ (W.wire(xs) ++ next)),P.append_assoc(AP.header_text(k,xs),"\r\n",W.wire(xs) ++ next))

def agg_input(+k: Agg.Shape,+xs: List<&2,V.V>,+prefix: String,+siblings: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,
    split: {prefix ++ (W.aggregate(Agg.kind(k),W.count(xs),W.wire(xs),siblings) ++ tail) == B.Text(len,a) : String}) ->
    {prefix ++ SCon{Chr{Agg.tag(k)},AP.header_text(k,xs) ++ ("\r\n" ++ (W.wire(xs) ++ (siblings ++ tail)))} == B.Text(len,a) : String}:
  +inner = W.wire(xs)
  +tag = Agg.tag(k)
  +body = AP.header_text(k,xs)
  +append0 : {prefix ++ (W.line(SCon{Chr{tag},SNil{}},body,inner ++ siblings) ++ tail) == B.Text(len,a) : String} = (
    %agg_wire(k,xs,siblings) : {prefix ++ (_ ++ tail) == B.Text(len,a) : String}
    split)
  %P.append_assoc(inner,siblings,tail) : {prefix ++ SCon{Chr{tag},body ++ ("\r\n" ++ _)} == B.Text(len,a) : String}
  line_input(prefix,tag,body,inner ++ siblings,tail,len,a,append0)

def agg_end(+k: Agg.Shape,+xs: List<&2,V.V>,+prefix: String) ->
    {AP.after(prefix,k,xs) ++ W.wire(xs) == prefix ++ W.aggregate(Agg.kind(k),W.count(xs),W.wire(xs),"") : String}:
  +body = AP.header_text(k,xs)
  +tag = Agg.tag(k)
  +w = W.wire(xs)
  +s = SCon{Chr{tag},body ++ ("\r\n" ++ w)}
  Equal.trans(String,AP.after(prefix,k,xs) ++ w,prefix ++ s,prefix ++ W.aggregate(Agg.kind(k),W.count(xs),w,""),
    C.frame_split(prefix,tag,body,w),
    (%Equal.sym(String,w ++ "",w,P.append_nil(w)) : {prefix ++ SCon{Chr{tag},body ++ ("\r\n" ++ _)} == prefix ++ W.aggregate(Agg.kind(k),W.count(xs),w,"") : String}
      Equal.cong(String,String,String.append(prefix),SCon{Chr{tag},body ++ ("\r\n" ++ (w ++ ""))},W.aggregate(Agg.kind(k),W.count(xs),w,""),
        Equal.sym(String,W.aggregate(Agg.kind(k),W.count(xs),w,""),SCon{Chr{tag},body ++ ("\r\n" ++ (w ++ ""))},agg_wire(k,xs,"")))))

def blob_wire(+tag: U32,+n: U32,+body: String,+tail: String) ->
    {W.blob(SCon{Chr{tag},SNil{}},n,body,tail) == W.line(SCon{Chr{tag},SNil{}},U32.show(n),body ++ ("\r\n" ++ tail)) : String}:
  %Equal.sym(String,(U32.show(n) ++ "\r\n") ++ (body ++ ("\r\n" ++ tail)),U32.show(n) ++ ("\r\n" ++ (body ++ ("\r\n" ++ tail))),
    P.append_assoc(U32.show(n),"\r\n",body ++ ("\r\n" ++ tail))) :
    {SCon{Chr{tag},_} == W.line(SCon{Chr{tag},SNil{}},U32.show(n),body ++ ("\r\n" ++ tail)) : String}
  {==}

def blob_input(+prefix: String,+k: BP.Shape,+n: U32,+body: String,+siblings: String,+tail: String,+len: U32,+a: Tree.Tree<U32>,
    split: {prefix ++ (W.blob(SCon{Chr{BP.tag(k)},SNil{}},n,body,siblings) ++ tail) == B.Text(len,a) : String}) ->
    {prefix ++ SCon{Chr{BP.tag(k)},U32.show(n) ++ ("\r\n" ++ (body ++ ("\r\n" ++ (siblings ++ tail))))} == B.Text(len,a) : String}:
  +tag = BP.tag(k)
  +h = U32.show(n)
  +rest = "\r\n" ++ siblings
  +bt = body ++ rest
  +m = body ++ ("\r\n" ++ (siblings ++ tail))
  +eq : {bt ++ tail == m : String} = (
    %Equal.sym(String,bt ++ tail,body ++ (rest ++ tail),P.append_assoc(body,rest,tail)) : {_ == m : String}
    Equal.cong(String,String,String.append(body),rest ++ tail,"\r\n" ++ (siblings ++ tail),P.append_assoc("\r\n",siblings,tail)))
  %eq : {prefix ++ SCon{Chr{tag},h ++ ("\r\n" ++ _)} == B.Text(len,a) : String}
  line_input(prefix,tag,h,bt,tail,len,a,
    (%blob_wire(tag,n,body,siblings) : {prefix ++ (_ ++ tail) == B.Text(len,a) : String}; split))

def blob_end(+prefix: String,+k: BP.Shape,+n: U32,+body: String) ->
    {(BP.after(prefix,k,n) ++ body) ++ "\r\n" == prefix ++ W.blob(SCon{Chr{BP.tag(k)},SNil{}},n,body,"") : String}:
  +p = BP.after(prefix,k,n)
  +tag = BP.tag(k)
  +h = U32.show(n)
  +tail = body ++ "\r\n"
  +r = prefix ++ W.blob(SCon{Chr{tag},SNil{}},n,body,"")
  Equal.trans(String,(p ++ body) ++ "\r\n",prefix ++ SCon{Chr{tag},h ++ ("\r\n" ++ tail)},r,
    Equal.trans(String,(p ++ body) ++ "\r\n",p ++ tail,prefix ++ SCon{Chr{tag},h ++ ("\r\n" ++ tail)},P.append_assoc(p,body,"\r\n"),C.frame_split(prefix,tag,h,tail)),
    Equal.cong(String,String,String.append(prefix),W.line(SCon{Chr{tag},SNil{}},h,tail),W.blob(SCon{Chr{tag},SNil{}},n,body,""),
      Equal.sym(String,W.blob(SCon{Chr{tag},SNil{}},n,body,""),W.line(SCon{Chr{tag},SNil{}},h,tail),blob_wire(tag,n,body,""))))
