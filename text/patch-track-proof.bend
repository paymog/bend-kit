import Base
import ./patch-events-proof.bend as Ev
import ./patch-emit-proof.bend as E
import ./patch-render-proof.bend as V
import ./patch-render-shape.bend as W
import ./patch-stream-proof.bend as S
import ./patch-replay-effect.bend as R
import ./patch-frontier-proof.bend as F
import ./patch-gap-proof.bend as G
import ../lemmas/lemmas.bend as L
import ../bytes/decimal-proof.bend as D

def after_line(+cs: List<&2,S.Command>,+initial: R.Cursor,+kept: List<&2,String>,+gaps: List<&2,String>,
  +shown: List<&2,String>,+more: List<&2,String>,+tail: List<&2,String>,h: G.ReplayResult(cs,initial,kept,gaps,R.append_lines(shown,more),tail)) ->
  G.ReplayResult(cs,initial,kept,gaps,shown,R.append_lines(more,tail)):
  %R.append_assoc(String,shown,more,tail) :
    {R.replay(cs,initial) == Some{R.append_lines(kept,R.append_lines(gaps,_))} : Maybe<&2,List<&2,String>>}
  h

def add_record(+cap: Nat,+cur: Maybe<&2,E.PatchHunk>,+k: Nat,+gaps: List<&2,String>,+upto: List<&2,String>,
  +i: Nat,+old: List<&2,String>,+stop: R.Cursor,+shown: List<&2,String>,+o: U32,+n: U32,+mode: S.Mode,+l: String,+next: List<&2,String>,
  e: {U32.to_nat(o) == i : Nat},fit: F.Fit(cap,i,old),live: F.Open(cap,cur,k,gaps,upto,R.Cursor{i,old},shown),
  action: R.Effect(S.Edit{mode,l} <> Nil{},R.Cursor{i,old},stop,next)) ->
  F.Open(cap,Some{E.add(E.open_hunk(cur,o,n),SCon{S.sign(mode),l},W.old_lines(mode),W.new_lines(mode))},
    k,gaps,upto,stop,R.append_lines(shown,next)):
  +h = E.open_hunk(cur,o,n)
  +s : String = SCon{S.sign(mode),l}
  F.open_extend(cap,h,s,W.old_lines(mode),W.new_lines(mode),k,gaps,upto,R.Cursor{i,old},stop,shown,next,
    F.active_open(cap,cur,k,gaps,upto,i,old,shown,o,n,e,fit,live),
    (%Equal.sym(List<&2,S.Command>,V.row_cmd(s,Nil{}),S.Edit{mode,l} <> Nil{},V.row_cmd_sign(mode,l,Nil{})) :
      R.Effect(_,R.Cursor{i,old},stop,next); action))

def zero_word(+o: U32,+i: Nat,e: {U32.to_nat(o) == i : Nat}) -> {U32.to_nat(U32.add(o,0)) == i : Nat}:
  %Equal.sym(U32,U32.add(o,0),U32.add(0,o),U32.add_comm(o,0)) : {U32.to_nat(_) == i : Nat}
  %Equal.sym(U32,U32.add(0,o),o,D.add_zero(o)) : {U32.to_nat(_) == i : Nat}
  e

def track(
  +cap: Nat,+ce: {cap == L.pow2(32n) : Nat},feed: List<&2,Ev.RowEvent>,+o: U32,+n: U32,+cur: Maybe<&2,E.PatchHunk>,+out: List<&2,E.PatchHunk>,
  +remain: List<&2,String>,+initial: R.Cursor,+k: Nat,+gaps: List<&2,String>,+upto: List<&2,String>,+kept: List<&2,String>,+shown: List<&2,String>,+i: Nat,
  +e: {U32.to_nat(o) == i : Nat},
  +fit: {Nat.is_lt(Nat.add(1n+i,List.length(&2,String,Ev.before(feed,remain))),cap) == True{} : Bool},
  closed: F.Closed(out,initial,k,gaps,upto,kept),live: F.Open(cap,cur,k,gaps,upto,R.Cursor{i,Ev.before(feed,remain)},shown)
) -> G.ReplayResult(V.hunk_stream(E.emit(Ev.rows(feed),o,n,cur,out),Nil{}),initial,kept,gaps,shown,Ev.after(feed,remain)):
  match feed:
    case Nil{}:
      G.finish_replay(cap,ce,cur,out,initial,k,gaps,upto,i,remain,kept,shown,closed,live)
    case Con{Ev.Copy{+l},+t}:
      +old = Ev.before(t,remain)
      +nextO = U32.add(o,1)
      +nextN = U32.add(n,1)
      +nextOut = E.close_hunk(cur,out)
      +cmds = V.hunk_stream(E.emit(Ev.rows(t),nextO,nextN,None{},nextOut),Nil{})
      +eq = F.succ_word(cap,ce,o,i,e,F.room(cap,i,l <> old,fit))
      fit2 = F.next_fit(cap,i,l,old,fit)
      G.skip_gap(cap,cur,out,initial,k,gaps,upto,i,l,old,kept,shown,cmds,Ev.after(t,remain),ce,closed,live,
        k2 => gap2 => upto2 => kept2 => c2 => l2 =>
          track(cap,ce,t,nextO,nextN,None{},nextOut,remain,initial,k2,gap2,upto2,kept2,Nil{},1n+i,eq,fit2,c2,l2))
    case Con{Ev.Change{S.Context{},+l},+t}:
      +old = Ev.before(t,remain)
      +new = Ev.after(t,remain)
      +nextO = U32.add(o,1)
      +nextN = U32.add(n,1)
      +next : Maybe<&2,E.PatchHunk> = Some{E.add(E.open_hunk(cur,o,n)," " ++ l,1,1)}
      +cmds = V.hunk_stream(E.emit(Ev.rows(t),nextO,nextN,next,out),Nil{})
      l2 = add_record(cap,cur,k,gaps,upto,i,l <> old,R.Cursor{1n+i,old},shown,o,n,S.Context{},l,l <> Nil{},e,fit,live,R.context(i,l,l,old))
      +eq = F.succ_word(cap,ce,o,i,e,F.room(cap,i,l <> old,fit))
      fit2 = F.next_fit(cap,i,l,old,fit)
      after_line(cmds,initial,kept,gaps,shown,l <> Nil{},new,
        track(cap,ce,t,nextO,nextN,next,out,remain,initial,k,gaps,upto,kept,R.append_lines(shown,l <> Nil{}),1n+i,eq,fit2,closed,l2))
    case Con{Ev.Change{S.Delete{},+l},+t}:
      +old = Ev.before(t,remain)
      +new = Ev.after(t,remain)
      +nextO = U32.add(o,1)
      +nextN = U32.add(n,0)
      +next : Maybe<&2,E.PatchHunk> = Some{E.add(E.open_hunk(cur,o,n),"-" ++ l,1,0)}
      +cmds = V.hunk_stream(E.emit(Ev.rows(t),nextO,nextN,next,out),Nil{})
      l2 = add_record(cap,cur,k,gaps,upto,i,l <> old,R.Cursor{1n+i,old},shown,o,n,S.Delete{},l,Nil{},e,fit,live,R.deletion(i,l,l,old))
      +eq = F.succ_word(cap,ce,o,i,e,F.room(cap,i,l <> old,fit))
      fit2 = F.next_fit(cap,i,l,old,fit)
      after_line(cmds,initial,kept,gaps,shown,Nil{},new,
        track(cap,ce,t,nextO,nextN,next,out,remain,initial,k,gaps,upto,kept,R.append_lines(shown,Nil{}),1n+i,eq,fit2,closed,l2))
    case Con{Ev.Change{S.Insert{},+l},+t}:
      +old = Ev.before(t,remain)
      +new = Ev.after(t,remain)
      +nextO = U32.add(o,0)
      +nextN = U32.add(n,1)
      +next : Maybe<&2,E.PatchHunk> = Some{E.add(E.open_hunk(cur,o,n),"+" ++ l,0,1)}
      +cmds = V.hunk_stream(E.emit(Ev.rows(t),nextO,nextN,next,out),Nil{})
      l2 = add_record(cap,cur,k,gaps,upto,i,old,R.Cursor{i,old},shown,o,n,S.Insert{},l,l <> Nil{},e,fit,live,R.insertion(i,l,old))
      +eq = zero_word(o,i,e)
      after_line(cmds,initial,kept,gaps,shown,l <> Nil{},new,
        track(cap,ce,t,nextO,nextN,next,out,remain,initial,k,gaps,upto,kept,R.append_lines(shown,l <> Nil{}),i,eq,fit,closed,l2))

def replay_events(+cap: Nat,ce: {cap == L.pow2(32n) : Nat},+feed: List<&2,Ev.RowEvent>,fit: F.Fit(cap,0n,Ev.before(feed,Nil{}))) ->
  {R.replay(V.hunk_stream(E.emit(Ev.rows(feed),0,0,None{},Nil{}),Nil{}),R.Cursor{0n,Ev.before(feed,Nil{})}) ==
    Some{Ev.after(feed,Nil{})} : Maybe<&2,List<&2,String>>}:
  +old = Ev.before(feed,Nil{})
  +start : R.Cursor = R.Cursor{0n,old}
  track(cap,ce,feed,0,0,None{},Nil{},Nil{},start,0n,Nil{},old,Nil{},Nil{},0n,{==},fit,R.unchanged(start),({==},{==}))
