import Base
import ./text.bend as T
import ./patch-line-proof.bend as P
import ./patch-rows-proof.bend as Rows
import ./patch-cursor-bridge.bend as C
import ./patch-stream-proof.bend as S
import ./patch-apply-proof.bend as A
import ./patch-track-proof.bend as Track
import ./patch-frontier-proof.bend as Fit
import ./patch-events-proof.bend as Ev
import ./patch-emit-proof.bend as E
import ./patch-render-proof.bend as V
import ./patch-shape-proof.bend as Shape
import ../lemmas/lemmas.bend as L

def replay_edits(+cap: Nat,ce: {cap == L.pow2(32n) : Nat},+es: List<&2,T.Edit<String>>,+ctx: U32,
  equal: Rows.Aligned(es),room: Fit.Fit(cap,0n,T.before(String,es))) ->
  {A.replay(C.command_stream(es,ctx),0n,T.before(String,es)) == Some{T.after(String,es)} : Maybe<&2,List<&2,String>>}:
  +initial = T.before(String,es)
  +last = T.after(String,es)
  +back = T.far()
  +feed = Ev.events(es,ctx,back)
  +before = Ev.before(feed,Nil{})
  +after = Ev.after(feed,Nil{})
  +old = Ev.before_events(es,ctx,back,equal)
  room2 : Fit.Fit(cap,0n,before) = (%Equal.sym(List<&2,String>,before,initial,old) : Fit.Fit(cap,0n,_); room)
  %old : {A.replay(C.command_stream(es,ctx),0n,_) == Some{last} : Maybe<&2,List<&2,String>>}
  %Ev.after_events(es,ctx,back) : {A.replay(C.command_stream(es,ctx),0n,before) == Some{_} : Maybe<&2,List<&2,String>>}
  %Ev.rows_events(es,ctx,back) : {A.replay(V.hunk_stream(E.emit(_,0,0,None{},Nil{}),Nil{}),0n,before) == Some{after} : Maybe<&2,List<&2,String>>}
  Track.replay_events(cap,ce,feed,room2)

def apply_edits(+cap: Nat,ce: {cap == L.pow2(32n) : Nat},+a: String,+b: String,+es: List<&2,T.Edit<String>>,+ctx: U32,+slack: Nat,
  ha: P.NoLF(a),hb: P.NoLF(b),forms: Shape.EditShape(es),equal: Rows.Aligned(es),room: Fit.Fit(cap,0n,T.before(String,es))) ->
  {A.apply(Nat.add(List.length(&2,S.Command,C.command_stream(es,ctx)),slack),T.unified(a,b,es,ctx),T.before(String,es)) ==
    Some{T.after(String,es)} : Maybe<&2,List<&2,String>>}:
  +n = Nat.add(List.length(&2,S.Command,C.command_stream(es,ctx)),slack)
  +src = T.before(String,es)
  +want : Maybe<&2,List<&2,String>> = Some{T.after(String,es)}
  Equal.trans(Maybe<&2,List<&2,String>>,A.apply(n,T.unified(a,b,es,ctx),src),A.replay(C.command_stream(es,ctx),0n,src),want,
    C.apply_unified(a,b,es,ctx,slack,src,ha,hb,forms),replay_edits(cap,ce,es,ctx,equal,room))
