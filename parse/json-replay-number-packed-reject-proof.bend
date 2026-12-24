import Base
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-number-document-proof.bend as Doc
import ./json-number-packed-miss-proof.bend as Bad
import ./json-number-grammar-proof.bend as G
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-replay-reject-fuel-proof.bend as Fuel
import ./json-whitespace-proof.bend as Space
import ../json/hub/number-scan-proof.bend as Hub
import ../json/number-scan-proof.bend as Config
import ../json/value-model.bend as Model
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def at(+w: List<&2,U32>,+c: U32,+more: List<&2,U32>,+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,up: List<&1,Ref.Open>,+f: Nat,+g: Nat,
    +cur: Scan.Cur(List.append(&2,U32,w,c <> List.append(&2,U32,more,xs)),t,n,i),white: Scan.Oks(~Ref.is_ws,w),+room: N.le(U32.to_nat(n),g),
    stop: {Ref.is_ws(c) == False{} : Bool},bad: Bad.Missing(c <> more,0,xs)) ->
    {Space.run(f,g,t,n,Ref.BValue{i,up},d) == None{} : Maybe<&1,Ref.Val>}:
  +p : List<&2,U32> = c <> more
  +q : List<&2,U32> = c <> List.append(&2,U32,more,xs)
  +j = Offset.advance(Scan.len(w),i)
  +k = Hub.steps(p,0)
  +left = Nat.add(k,f)
  +long : Nat = 1n+left
  +rest = Suffix.cursor_after(w,q,t,n,i,cur)
  +enough = Suffix.run_room(p,xs,t,n,j,g,rest,room)
  -mid : Ref.Sb = Ref.BValue{j,up}
  +lead : {Space.run(long,g,t,n,Ref.BValue{i,up},d) == Space.run(long,g,t,n,mid,d) : Maybe<&1,Ref.Val>} =
    Space.packed_value(w,q,t,n,g,left,i,j,up,d,cur,white,Suffix.run_room(w,q,t,n,i,g,cur,room),stop,Scan.cur.len(q,t,n,j,rest))
  +fail = Bad.value(c,more,xs,f,g,t,n,j,up,d,rest,enough,bad)
  Fuel.shorter(f,long,g,t,n,Ref.BValue{i,up},d,N.le_trans(f,left,long,N.le_add_left(f,k),N.le_succ(left)),
    Equal.trans(Maybe<&1,Ref.Val>,Space.run(long,g,t,n,Ref.BValue{i,up},d),Space.run(long,g,t,n,mid,d),None{},lead,fail))

def spelled(+w: String,p: List<&2,U32>,+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,up: List<&1,Ref.Open>,+f: Nat,+g: Nat,
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),cur: Scan.Cur(Wire.bytes(w ++ (Model.byte.text(p) ++ s)),t,n,i),room: N.le(U32.to_nat(n),g),
    ascii: G.Ascii(p),positive: N.lt(0n,Scan.len(p)),stop: {Ref.is_ws(Scan.first(p)) == False{} : Bool},bad: Bad.Missing(p,0,Wire.bytes(s))) ->
    {Space.run(f,g,t,n,Ref.BValue{i,up},d) == None{} : Maybe<&1,Ref.Val>}:
  match p:
    case Nil{}: Empty.absurd({Space.run(f,g,t,n,Ref.BValue{i,up},d) == None{} : Maybe<&1,Ref.Val>},Config.false_true(positive))
    case Con{+c,+more}:
      +pre = Domain.codes(w)
      +tail = Wire.bytes(s)
      +wire = Doc.spell(w,c <> more,s,white,ascii)
      +whole : Scan.Cur(List.append(&2,U32,pre,c <> List.append(&2,U32,more,tail)),t,n,i) = (%wire : Scan.Cur(_,t,n,i); cur)
      at(pre,c,more,tail,t,n,i,d,up,f,g,whole,Space.bytes_ok(w,Space.chars_ok(w,white)),room,stop,bad)
