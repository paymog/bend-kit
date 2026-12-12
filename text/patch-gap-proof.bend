import Base
import ./patch-emit-proof.bend as E
import ./patch-render-proof.bend as V
import ./patch-stream-proof.bend as S
import ./patch-replay-effect.bend as R
import ./patch-frontier-proof.bend as F
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cursor_old(s: R.Cursor) -> List<&2,String>:
  R.Cursor{_,old} = s
  old

def ReplayResult(+cmd: List<&2,S.Command>,+initial: R.Cursor,+kept: List<&2,String>,+gap: List<&2,String>,+shown: List<&2,String>,+tail: List<&2,String>) -> Type:
  {R.replay(cmd,initial) == Some{R.append_lines(kept,R.append_lines(gap,R.append_lines(shown,tail)))} : Maybe<&2,List<&2,String>>}

def snoc_length(xs: List<&2,String>,+l: String) ->
  {List.length(&2,String,R.append_lines(xs,l <> Nil{})) == 1n+List.length(&2,String,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_,+t}:
      Equal.cong(Nat,Nat,n => 1n+n,List.length(&2,String,R.append_lines(t,l <> Nil{})),1n+List.length(&2,String,t),snoc_length(t,l))

def snoc_anchor(+k: Nat,+gaps: List<&2,String>,+l: String) ->
  {F.anchor(k,R.append_lines(gaps,l <> Nil{})) == 1n+F.anchor(k,gaps) : Nat}:
  +n = List.length(&2,String,gaps)
  Equal.trans(Nat,F.anchor(k,R.append_lines(gaps,l <> Nil{})),Nat.add(k,1n+n),1n+F.anchor(k,gaps),
    Equal.cong(Nat,Nat,j => Nat.add(k,j),List.length(&2,String,R.append_lines(gaps,l <> Nil{})),1n+n,snoc_length(gaps,l)),N.add_succ(k,n))

def gap_close(+out: List<&2,E.PatchHunk>,+initial: R.Cursor,+k: Nat,+gaps: List<&2,String>,+l: String,+old: List<&2,String>,
  +upto: List<&2,String>,+kept: List<&2,String>,e: {l <> old == upto : List<&2,String>},
  closed: F.Closed(out,initial,k,gaps,upto,kept)) -> F.Closed(out,initial,k,R.append_lines(gaps,l <> Nil{}),old,kept):
  %Equal.sym(List<&2,String>,R.append_lines(R.append_lines(gaps,l <> Nil{}),old),R.append_lines(gaps,l <> old),R.append_assoc(String,gaps,l <> Nil{},old)) :
    R.Effect(V.hunk_stream(out,Nil{}),initial,R.Cursor{k,_},kept)
  %Equal.sym(List<&2,String>,l <> old,upto,e) : F.Closed(out,initial,k,gaps,_,kept)
  closed

def gap_now(+k: Nat,+gaps: List<&2,String>,+l: String,+i: Nat,+old: List<&2,String>,e: {i == F.anchor(k,gaps) : Nat}) ->
  {R.Cursor{1n+i,old} == R.Cursor{F.anchor(k,R.append_lines(gaps,l <> Nil{})),old} : R.Cursor}:
  Equal.cong(Nat,R.Cursor,n => R.Cursor{n,old},1n+i,F.anchor(k,R.append_lines(gaps,l <> Nil{})),
    Equal.trans(Nat,1n+i,1n+F.anchor(k,gaps),F.anchor(k,R.append_lines(gaps,l <> Nil{})),
      Equal.cong(Nat,Nat,n => 1n+n,i,F.anchor(k,gaps),e),
      Equal.sym(Nat,F.anchor(k,R.append_lines(gaps,l <> Nil{})),1n+F.anchor(k,gaps),snoc_anchor(k,gaps,l))))

def skip_gap(+cap: Nat,cur: Maybe<&2,E.PatchHunk>,+out: List<&2,E.PatchHunk>,+initial: R.Cursor,
  +k: Nat,+gaps: List<&2,String>,+upto: List<&2,String>,+i: Nat,+l: String,+old: List<&2,String>,+kept: List<&2,String>,+shown: List<&2,String>,
  +final_cmds: List<&2,S.Command>,+tail: List<&2,String>,e: {cap == L.pow2(32n) : Nat},
  closed: F.Closed(out,initial,k,gaps,upto,kept),live: F.Open(cap,cur,k,gaps,upto,R.Cursor{i,l <> old},shown),
  go: @+k2: Nat -> @+g2: List<&2,String> -> @+upto2: List<&2,String> -> @+kept2: List<&2,String> ->
    F.Closed(E.close_hunk(cur,out),initial,k2,g2,upto2,kept2) -> F.Open(cap,None{},k2,g2,upto2,R.Cursor{1n+i,old},Nil{}) ->
    ReplayResult(final_cmds,initial,kept2,g2,Nil{},tail)) -> ReplayResult(final_cmds,initial,kept,gaps,shown,l <> tail):
  match cur:
    case None{}:
      (+at_eq,what) = live
      %Equal.sym(List<&2,String>,shown,Nil{},what) : ReplayResult(final_cmds,initial,kept,gaps,_,l <> tail)
      %R.append_assoc(String,gaps,l <> Nil{},tail) :
        {R.replay(final_cmds,initial) == Some{R.append_lines(kept,_)} : Maybe<&2,List<&2,String>>}
      go(k,R.append_lines(gaps,l <> Nil{}),old,kept,
        gap_close(out,initial,k,gaps,l,old,upto,kept,Equal.cong(R.Cursor,List<&2,String>,cursor_old,R.Cursor{i,l <> old},R.Cursor{F.anchor(k,gaps),upto},at_eq),closed),
        (gap_now(k,gaps,l,i,old,Equal.cong(R.Cursor,Nat,F.cursor_pos,R.Cursor{i,l <> old},R.Cursor{F.anchor(k,gaps),upto},at_eq)),{==}))
    case Some{+h}:
      +all = R.append_lines(gaps,shown)
      +init = R.append_lines(kept,all)
      +post : List<&2,String> = l <> tail
      %R.append_assoc(String,gaps,shown,post) :
        {R.replay(final_cmds,initial) == Some{R.append_lines(kept,_)} : Maybe<&2,List<&2,String>>}
      %R.append_assoc(String,kept,all,post) :
        {R.replay(final_cmds,initial) == Some{_} : Maybe<&2,List<&2,String>>}
      go(i,l <> Nil{},old,init,F.close_active(cap,e,h,out,initial,k,gaps,upto,R.Cursor{i,l <> old},kept,shown,closed,live),
        (Equal.cong(Nat,R.Cursor,p => R.Cursor{p,old},1n+i,F.anchor(i,l <> Nil{}),Equal.sym(Nat,F.anchor(i,l <> Nil{}),1n+i,
          Equal.trans(Nat,Nat.add(i,1n),1n+Nat.add(i,0n),1n+i,N.add_succ(i,0n),Equal.cong(Nat,Nat,n => 1n+n,Nat.add(i,0n),i,N.add_zero(i))))),{==}))

def finish_replay(+cap: Nat,e: {cap == L.pow2(32n) : Nat},cur: Maybe<&2,E.PatchHunk>,+out: List<&2,E.PatchHunk>,+initial: R.Cursor,
  +k: Nat,+gaps: List<&2,String>,+upto: List<&2,String>,+i: Nat,+old: List<&2,String>,+kept: List<&2,String>,+shown: List<&2,String>,
  closed: F.Closed(out,initial,k,gaps,upto,kept),live: F.Open(cap,cur,k,gaps,upto,R.Cursor{i,old},shown)) ->
  ReplayResult(V.hunk_stream(E.close_hunk(cur,out),Nil{}),initial,kept,gaps,shown,old):
  match cur:
    case None{}:
      (at_eq,what) = live
      +cmd = V.hunk_stream(out,Nil{})
      %Equal.sym(List<&2,S.Command>,cmd,R.append_cmds(cmd,Nil{}),Equal.sym(List<&2,S.Command>,R.append_cmds(cmd,Nil{}),cmd,R.append_nil(S.Command,cmd))) :
        {R.replay(_,initial) == Some{R.append_lines(kept,R.append_lines(gaps,R.append_lines(shown,old)))} : Maybe<&2,List<&2,String>>}
      %Equal.sym(List<&2,String>,shown,Nil{},what) :
        {R.replay(R.append_cmds(cmd,Nil{}),initial) == Some{R.append_lines(kept,R.append_lines(gaps,R.append_lines(_,old)))} : Maybe<&2,List<&2,String>>}
      %Equal.sym(List<&2,String>,old,upto,Equal.cong(R.Cursor,List<&2,String>,cursor_old,R.Cursor{i,old},R.Cursor{F.anchor(k,gaps),upto},at_eq)) :
        {R.replay(R.append_cmds(cmd,Nil{}),initial) == Some{R.append_lines(kept,R.append_lines(gaps,_))} : Maybe<&2,List<&2,String>>}
      closed(Nil{})
    case Some{+h}:
      +cmd = V.hunk_stream(h <> out,Nil{})
      +more = R.append_lines(gaps,shown)
      %Equal.sym(List<&2,S.Command>,cmd,R.append_cmds(cmd,Nil{}),Equal.sym(List<&2,S.Command>,R.append_cmds(cmd,Nil{}),cmd,R.append_nil(S.Command,cmd))) :
        {R.replay(_,initial) == Some{R.append_lines(kept,R.append_lines(gaps,R.append_lines(shown,old)))} : Maybe<&2,List<&2,String>>}
      %R.append_assoc(String,gaps,shown,old) :
        {R.replay(R.append_cmds(cmd,Nil{}),initial) == Some{R.append_lines(kept,_)} : Maybe<&2,List<&2,String>>}
      %R.append_assoc(String,kept,more,old) :
        {R.replay(R.append_cmds(cmd,Nil{}),initial) == Some{_} : Maybe<&2,List<&2,String>>}
      F.close_active(cap,e,h,out,initial,k,gaps,upto,R.Cursor{i,old},kept,shown,closed,live)(Nil{})
