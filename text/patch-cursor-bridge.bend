import Base
import ./text.bend as T
import ./patch-line-proof.bend as P
import ./patch-physical-proof.bend as R
import ./patch-emit-proof.bend as E
import ./patch-render-shape.bend as F
import ./patch-render-proof.bend as V
import ./patch-shape-proof.bend as Shape
import ./patch-stream-proof.bend as S
import ./patch-apply-proof.bend as A
import ./patch-header-proof.bend as H
import ./patch-fuel-proof.bend as Fuel
import bend-mathlib@0.8.0.0/nat.bend as N

def file_apply(+n: Nat,+a: String,+b: String,+s: String,+old: List<&2,String>,ha: P.NoLF(a),hb: P.NoLF(b)) ->
  {A.apply(n,"--- " ++ a ++ "\n+++ " ++ b ++ "\n" ++ s,old) == A.decoded(S.parse(n,s),old) : Maybe<&2,List<&2,String>>}:
  +all = "--- " ++ a ++ "\n+++ " ++ b ++ "\n" ++ s
  Equal.cong(Maybe<&2,String>,Maybe<&2,List<&2,String>>,p => A.patch_body(p,n,old),R.files(all),Some{s},R.files_written(a,b,s,ha,hb))

def parse_fragment(+s: String,+cmd: List<&2,S.Command>,+fuel: Nat,room: N.le(String.length(s),fuel),f: V.Fragment(s,cmd)) ->
  {S.parse(fuel,s) == Some{cmd} : Maybe<&2,List<&2,S.Command>>}:
  (+xs,p) = f
  (+es,q) = p
  (ec,h) = q
  %es : {S.parse(fuel,_) == Some{cmd} : Maybe<&2,List<&2,S.Command>>}
  %ec : {S.parse(fuel,S.printed(xs)) == Some{_} : Maybe<&2,List<&2,S.Command>>}
  +at = String.length(S.printed(xs))
  Fuel.parse_room(xs,fuel,N.le_trans(List.length(&2,S.Atom,xs),at,fuel,Fuel.printed_room(xs),
    (%Equal.sym(String,S.printed(xs),s,es) : N.le(String.length(_),fuel); room)),h)

def apply_fragment(+a: String,+b: String,+s: String,+cmd: List<&2,S.Command>,+old: List<&2,String>,
  ha: P.NoLF(a),hb: P.NoLF(b),f: V.Fragment(s,cmd)) ->
  {A.apply(String.length("--- " ++ a ++ "\n+++ " ++ b ++ "\n" ++ s),"--- " ++ a ++ "\n+++ " ++ b ++ "\n" ++ s,old)
    == A.replay(cmd,0n,old) : Maybe<&2,List<&2,String>>}:
  +lead = "--- " ++ a ++ "\n+++ " ++ b ++ "\n"
  +all = "--- " ++ a ++ "\n+++ " ++ b ++ "\n" ++ s
  +n = String.length(all)
  room : N.le(String.length(s),n) =
    (%H.append_assoc(b,"\n",s) : N.le(String.length(s),String.length("--- " ++ a ++ "\n+++ " ++ _));
     %H.append_assoc(a,"\n+++ " ++ b ++ "\n",s) : N.le(String.length(s),String.length("--- " ++ _));
      Fuel.prefix_le(lead,s))
  %Equal.sym(Maybe<&2,List<&2,String>>,A.apply(n,all,old),A.decoded(S.parse(n,s),old),
    file_apply(n,a,b,s,old,ha,hb)) : {_ == A.replay(cmd,0n,old) : Maybe<&2,List<&2,String>>}
  Equal.cong(Maybe<&2,List<&2,S.Command>>,Maybe<&2,List<&2,String>>,p => A.decoded(p,old),S.parse(n,s),Some{cmd},
    parse_fragment(s,cmd,n,room,f))

def apply_hunks(+a: String,+b: String,hs: List<&2,E.PatchHunk>,+old: List<&2,String>,
  ha: P.NoLF(a),hb: P.NoLF(b),h: F.HunksShape(hs)) ->
  {A.apply(String.length(T.unified.fin(E.render(hs),a,b)),T.unified.fin(E.render(hs),a,b),old)
    == A.replay(V.hunk_stream(hs,Nil{}),0n,old) : Maybe<&2,List<&2,String>>}:
  match hs:
    case Nil{}: {==}
    case Con{+first,+tail}:
      +parts : List<&2,E.PatchHunk> = first <> tail
      +cmd = V.hunk_stream(parts,Nil{})
      +raw = String.concat(List.reverse(&2,String,E.render(parts)))
      apply_fragment(a,b,raw,cmd,old,ha,hb,V.hunks_fragment(parts,Nil{},Nil{},h,(Nil{},({==},({==},Unit{})))))

def command_stream(+es: List<&2,T.Edit<String>>,+ctx: U32) -> List<&2,S.Command>:
  V.hunk_stream(E.emit(T.rows(es,T.ahead(String,es),ctx,T.far()),0,0,None{},Nil{}),Nil{})

def apply_unified(+a: String,+b: String,+es: List<&2,T.Edit<String>>,+ctx: U32,+old: List<&2,String>,
  ha: P.NoLF(a),hb: P.NoLF(b),h: Shape.EditShape(es)) ->
  {A.apply(String.length(T.unified(a,b,es,ctx)),T.unified(a,b,es,ctx),old)
    == A.replay(command_stream(es,ctx),0n,old) : Maybe<&2,List<&2,String>>}:
  +rows = T.rows(es,T.ahead(String,es),ctx,T.far())
  +hs = E.emit(rows,0,0,None{},Nil{})
  +cmd = command_stream(es,ctx)
  %Equal.sym(String,T.unified(a,b,es,ctx),T.unified.fin(E.render(hs),a,b),E.unified(a,b,es,ctx)) :
    {A.apply(String.length(_),_,old) == A.replay(cmd,0n,old) : Maybe<&2,List<&2,String>>}
  apply_hunks(a,b,hs,old,ha,hb,F.emitted_shape(rows,0,0,None{},Nil{},F.rows_shape(es,ctx,T.far(),h),Unit{},Unit{}))
