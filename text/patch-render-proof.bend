import Base
import ./text.bend as T
import ./patch-header-proof.bend as H
import ./patch-body-proof.bend as B
import ./patch-physical-proof.bend as P
import ./patch-stream-proof.bend as S
import ./patch-emit-proof.bend as E
import ./patch-render-shape.bend as F
import ./patch-shape-proof.bend as Shape

def Fragment(+s: String,+cs: List<&2,S.Command>) -> Type:
  &atoms: List<&2,S.Atom> -> {S.printed(atoms) == s : String} & ({S.commands(atoms) == cs : List<&2,S.Command>} & S.Readable(atoms))

def printed_append(xs: List<&2,S.Atom>,+ys: List<&2,S.Atom>) ->
  {S.printed(List.append(&2,S.Atom,xs,ys)) == S.printed(xs) ++ S.printed(ys) : String}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}:
      +a = S.atom_text(x)
      +s = S.printed(t)
      +u = S.printed(ys)
      %Equal.sym(String,(a ++ s) ++ u,a ++ (s ++ u),H.append_assoc(a,s,u)) :
        {a ++ S.printed(List.append(&2,S.Atom,t,ys)) == _ : String}
      Equal.cong(String,String,k => a ++ k,S.printed(List.append(&2,S.Atom,t,ys)),s ++ u,printed_append(t,ys))

def commands_append(xs: List<&2,S.Atom>,+ys: List<&2,S.Atom>) ->
  {S.commands(List.append(&2,S.Atom,xs,ys)) == List.append(&2,S.Command,S.commands(xs),S.commands(ys)) : List<&2,S.Command>}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}:
      Equal.cong(List<&2,S.Command>,List<&2,S.Command>,k => S.command(x) <> k,
        S.commands(List.append(&2,S.Atom,t,ys)),List.append(&2,S.Command,S.commands(t),S.commands(ys)),commands_append(t,ys))

def readable_append(xs: List<&2,S.Atom>,+ys: List<&2,S.Atom>,a: S.Readable(xs),b: S.Readable(ys)) -> S.Readable(List.append(&2,S.Atom,xs,ys)):
  match xs:
    case Nil{}: b
    case Con{x,t}:
      (first,rest) = a
      (first,readable_append(t,ys,rest,b))

def join_parts(+s: String,+t: String,+a: List<&2,S.Command>,+b: List<&2,S.Command>,+xs: List<&2,S.Atom>,+ys: List<&2,S.Atom>,
  ea: {S.printed(xs) == s : String},eb: {S.printed(ys) == t : String},
  ca: {S.commands(xs) == a : List<&2,S.Command>},cb: {S.commands(ys) == b : List<&2,S.Command>},
  ha: S.Readable(xs),hb: S.Readable(ys)) -> Fragment(s ++ t,List.append(&2,S.Command,a,b)):
  +merged = List.append(&2,S.Atom,xs,ys)
  +emit : {S.printed(merged) == s ++ t : String} =
    (%ea : {S.printed(merged) == _ ++ t : String}; %eb : {S.printed(merged) == S.printed(xs) ++ _ : String}; printed_append(xs,ys))
  +cmds : {S.commands(merged) == List.append(&2,S.Command,a,b) : List<&2,S.Command>} =
    (%ca : {S.commands(merged) == List.append(&2,S.Command,_,b) : List<&2,S.Command>};
     %cb : {S.commands(merged) == List.append(&2,S.Command,S.commands(xs),_) : List<&2,S.Command>}; commands_append(xs,ys))
  (merged,(emit,(cmds,readable_append(xs,ys,ha,hb))))

def join(+s: String,+t: String,+a: List<&2,S.Command>,+b: List<&2,S.Command>,fx: Fragment(s,a),fy: Fragment(t,b)) ->
  Fragment(s ++ t,List.append(&2,S.Command,a,b)):
  (xs,p) = fx
  (ea,q) = p
  (ca,ha) = q
  (ys,r) = fy
  (eb,u) = r
  (cb,hb) = u
  join_parts(s,t,a,b,xs,ys,ea,eb,ca,cb,ha,hb)

def one(+x: S.Atom,h: S.WellFormed(x)) -> Fragment(S.atom_text(x),S.command(x) <> Nil{}):
  (x <> Nil{},(B.append_nil(S.atom_text(x)),({==},(h,Unit{}))))

def row_text(+l: String) -> String:
  l ++ T.eol(l)

def mode(c: Char) -> Maybe<&2,S.Mode>:
  match c:
    case Chr{32}: Some{S.Context{}}
    case Chr{45}: Some{S.Delete{}}
    case Chr{43}: Some{S.Insert{}}
    case _: None{}

def row_cmd.if(k: Maybe<&2,S.Mode>,s: String,rest: List<&2,S.Command>) -> List<&2,S.Command>:
  match k:
    case None{}: rest
    case Some{x}: S.Edit{x,s} <> rest

def row_cmd(s: String,rest: List<&2,S.Command>) -> List<&2,S.Command>:
  match s:
    case SNil{}: rest
    case SCon{c,t}: row_cmd.if(mode(c),t,rest)

def row_cmd_sign(k: S.Mode,+l: String,rest: List<&2,S.Command>) ->
  {row_cmd(SCon{S.sign(k),l},rest) == S.Edit{k,l} <> rest : List<&2,S.Command>}:
  match k:
    case S.Context{}: {==}
    case S.Delete{}: {==}
    case S.Insert{}: {==}

def body_one(+k: S.Mode,+l: String,shape: Shape.LineShape(l)) -> Fragment(B.record(S.sign(k),l),row_cmd(SCon{S.sign(k),l},Nil{})):
  (+ended,p) = shape
  (+data,q) = p
  (e,h) = q
  %Equal.sym(String,l,B.line(ended,data),e) : Fragment(B.record(S.sign(k),_),row_cmd(SCon{S.sign(k),_},Nil{}))
  %Equal.sym(List<&2,S.Command>,row_cmd(SCon{S.sign(k),B.line(ended,data)},Nil{}),S.Edit{k,B.line(ended,data)} <> Nil{},
    row_cmd_sign(k,B.line(ended,data),Nil{})) : Fragment(B.record(S.sign(k),B.line(ended,data)),_)
  one(S.Record{k,ended,data},h)

def body_row(+s: String,h: F.Signed(s)) -> Fragment(row_text(s),row_cmd(s,Nil{})):
  (+k,p) = h
  (+l,q) = p
  (e,form) = q
  %Equal.sym(String,s,SCon{S.sign(k),l},e) : Fragment(row_text(_),row_cmd(_,Nil{}))
  body_one(k,l,form)

def body_cmds(ls: List<&2,String>,acc: List<&2,S.Command>) -> List<&2,S.Command>:
  match ls:
    case Nil{}: acc
    case Con{s,t}: body_cmds(t,row_cmd(s,acc))

def row_append.if(k: Maybe<&2,S.Mode>,s: String,acc: List<&2,S.Command>) ->
  {List.append(&2,S.Command,row_cmd.if(k,s,Nil{}),acc) == row_cmd.if(k,s,acc) : List<&2,S.Command>}:
  match k:
    case None{}: {==}
    case Some{_}: {==}

def row_append(s: String,acc: List<&2,S.Command>) ->
  {List.append(&2,S.Command,row_cmd(s,Nil{}),acc) == row_cmd(s,acc) : List<&2,S.Command>}:
  match s:
    case SNil{}: {==}
    case SCon{c,t}: row_append.if(mode(c),t,acc)

def body_fragment(ls: List<&2,String>,+acc: List<&2,String>,+cmd: List<&2,S.Command>,h: F.BodyShape(ls),f: Fragment(String.concat(acc),cmd)) ->
  Fragment(String.concat(List.reverse.go(&2,String,E.body(ls),acc)),body_cmds(ls,cmd)):
  match ls:
    case Nil{}: f
    case Con{+s,+t}:
      (first,rest) = h
      +r = row_text(s)
      next : Fragment(String.concat(r <> acc),row_cmd(s,cmd)) =
        (%row_append(s,cmd) : Fragment(String.concat(r <> acc),_);
         join(r,String.concat(acc),row_cmd(s,Nil{}),cmd,body_row(s,first),f))
      body_fragment(t,r <> acc,row_cmd(s,cmd),rest,next)

def hunk_cmds(h: E.PatchHunk) -> List<&2,S.Command>:
  E.PatchHunk{+o,_,+c,_,ls} = h
  S.Seek{H.OldRange{H.written_origin(U32.is_eq(c,0),o),c}} <> body_cmds(ls,Nil{})

def hunk_compose(+o: U32,+n: U32,+c: U32,+d: U32,+rendered: List<&2,String>) ->
  {T.hunk.show(T.Hunk{o,n,c,d,Nil{}}) ++ String.concat(List.reverse(&2,String,rendered)) == T.hunk.show(T.Hunk{o,n,c,d,rendered}) : String}:
  +head = P.header_line(o,n,c,d)
  +more = String.concat(List.reverse(&2,String,rendered))
  %P.line_append(T.range(o,c),T.range(n,d),"\n") : {_ ++ more == T.hunk.show(T.Hunk{o,n,c,d,rendered}) : String}
  %Equal.sym(String,(head ++ "\n") ++ more,head ++ "\n" ++ more,H.append_assoc(head,"\n",more)) :
    {_ == T.hunk.show(T.Hunk{o,n,c,d,rendered}) : String}
  P.line_append(T.range(o,c),T.range(n,d),"\n" ++ more)

def hunk_fragment(h: E.PatchHunk,f: F.HunkShape(h)) -> Fragment(T.hunk.show(E.pack(h)),hunk_cmds(h)):
  match h:
    case E.PatchHunk{+o,+n,+c,+d,+body}:
      +head : S.Atom = S.Range{o,n,c,d}
      +text = T.hunk.show(T.Hunk{o,n,c,d,Nil{}})
      +rs = String.concat(List.reverse(&2,String,E.body(body)))
      +cs = body_cmds(body,Nil{})
      %hunk_compose(o,n,c,d,E.body(body)) : Fragment(_,hunk_cmds(E.PatchHunk{o,n,c,d,body}))
      join(text,rs,S.command(head) <> Nil{},cs,one(head,Unit{}),body_fragment(body,Nil{},Nil{},f,(Nil{},({==},({==},Unit{})))))

def hunk_stream(hs: List<&2,E.PatchHunk>,acc: List<&2,S.Command>) -> List<&2,S.Command>:
  match hs:
    case Nil{}: acc
    case Con{h,t}: hunk_stream(t,List.append(&2,S.Command,hunk_cmds(h),acc))

def hunks_fragment(hs: List<&2,E.PatchHunk>,+acc: List<&2,String>,+cmd: List<&2,S.Command>,h: F.HunksShape(hs),f: Fragment(String.concat(acc),cmd)) ->
  Fragment(String.concat(List.reverse.go(&2,String,E.render(hs),acc)),hunk_stream(hs,cmd)):
  match hs:
    case Nil{}: f
    case Con{+head,+t}:
      (current,rest) = h
      +s = T.hunk.show(E.pack(head))
      +cs = hunk_cmds(head)
      hunks_fragment(t,s <> acc,List.append(&2,S.Command,cs,cmd),rest,join(s,String.concat(acc),cs,cmd,hunk_fragment(head,current),f))
