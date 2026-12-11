import Base
import ./patch-emit-proof.bend as E
import ./patch-stream-proof.bend as S
import ./patch-render-proof.bend as V
import ./patch-apply-proof.bend as A
import ./patch-replay-effect.bend as R
import ./patch-hunk-effect.bend as H
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def anchor(+k: Nat,gaps: List<&2,String>) -> Nat:
  Nat.add(k,List.length(&2,String,gaps))

def Fit(+cap: Nat,+i: Nat,old: List<&2,String>) -> Type:
  N.lt(Nat.add(1n+i,List.length(&2,String,old)),cap)

def room(+cap: Nat,+i: Nat,+old: List<&2,String>,h: Fit(cap,i,old)) -> N.lt(1n+i,cap):
  N.lt_of_le_of_lt(1n+i,Nat.add(1n+i,List.length(&2,String,old)),cap,N.le_add_right(1n+i,List.length(&2,String,old)),h)

def next_fit(+cap: Nat,+i: Nat,+l: String,+old: List<&2,String>,h: Fit(cap,i,l <> old)) -> Fit(cap,1n+i,old):
  %N.add_succ(1n+i,List.length(&2,String,old)) : N.lt(_,cap)
  h

def succ_word(+cap: Nat,ec: {cap == L.pow2(32n) : Nat},+o: U32,+i: Nat,
  e: {U32.to_nat(o) == i : Nat},h: N.lt(1n+i,cap)) -> {U32.to_nat(U32.add(o,1)) == 1n+i : Nat}:
  +fit : N.lt(1n+i,L.pow2(32n)) = (%ec : N.lt(1n+i,_); h)
  %Equal.sym(U32,U32.add(o,1),U32.add(1,o),U32.add_comm(o,1)) : {U32.to_nat(_) == 1n+i : Nat}
  A.add_value(1,o,1n+i,Equal.cong(Nat,Nat,n => 1n+n,U32.to_nat(o),i,e),fit)

def Closed(+out: List<&2,E.PatchHunk>,+initial: R.Cursor,+k: Nat,+gaps: List<&2,String>,+upto: List<&2,String>,+kept: List<&2,String>) -> Type:
  R.Effect(V.hunk_stream(out,Nil{}),initial,R.Cursor{k,R.append_lines(gaps,upto)},kept)

def Active(+cap: Nat,+h: E.PatchHunk,+k: Nat,+gaps: List<&2,String>,+upto: List<&2,String>,+now: R.Cursor,+shown: List<&2,String>) -> Type:
  {U32.to_nat(H.pos(h)) == anchor(k,gaps) : Nat} & N.lt(1n+anchor(k,gaps),cap) &
    R.Effect(V.body_cmds(H.raw_body(h),Nil{}),R.Cursor{anchor(k,gaps),upto},now,shown)

def Open(+cap: Nat,cur: Maybe<&2,E.PatchHunk>,+k: Nat,+gaps: List<&2,String>,+upto: List<&2,String>,+now: R.Cursor,+shown: List<&2,String>) -> Type:
  match cur:
    case None{}: {now == R.Cursor{anchor(k,gaps),upto} : R.Cursor} & {shown == Nil{} : List<&2,String>}
    case Some{h}: Active(cap,h,k,gaps,upto,now,shown)

def cursor_pos(p: R.Cursor) -> Nat:
  R.Cursor{i,_} = p
  i

def active_empty(+cap: Nat,+at: Nat,+upto: List<&2,String>,+i: Nat,+old: List<&2,String>,
  +e: {R.Cursor{i,old} == R.Cursor{at,upto} : R.Cursor},h: N.lt(1n+i,cap)) ->
  {i == at : Nat} & N.lt(1n+at,cap) & R.Effect(Nil{},R.Cursor{at,upto},R.Cursor{i,old},Nil{}):
  (Equal.cong(R.Cursor,Nat,p => cursor_pos(p),R.Cursor{i,old},R.Cursor{at,upto},e),
   ((%Equal.cong(R.Cursor,Nat,p => cursor_pos(p),R.Cursor{i,old},R.Cursor{at,upto},e) : N.lt(1n+_,cap); h),
    (%Equal.sym(R.Cursor,R.Cursor{i,old},R.Cursor{at,upto},e) : R.Effect(Nil{},R.Cursor{at,upto},_,Nil{}); R.unchanged(R.Cursor{at,upto}))))

def active_open(+cap: Nat,cur: Maybe<&2,E.PatchHunk>,+k: Nat,+gaps: List<&2,String>,+upto: List<&2,String>,+i: Nat,+old: List<&2,String>,
  +shown: List<&2,String>,+o: U32,+n: U32,e: {U32.to_nat(o) == i : Nat},fit: Fit(cap,i,old),
  live: Open(cap,cur,k,gaps,upto,R.Cursor{i,old},shown)) -> Active(cap,E.open_hunk(cur,o,n),k,gaps,upto,R.Cursor{i,old},shown):
  match cur:
    case Some{_}: live
    case None{}:
      (+at_eq,what) = live
      +at = anchor(k,gaps)
      +saved : R.Cursor = R.Cursor{at,upto}
      +now : R.Cursor = R.Cursor{i,old}
      %Equal.sym(Nat,U32.to_nat(o),i,e) :
        ({_ == at : Nat} & N.lt(1n+at,cap) & R.Effect(Nil{},saved,now,shown))
      %Equal.sym(List<&2,String>,shown,Nil{},what) :
        ({i == at : Nat} & N.lt(1n+at,cap) & R.Effect(Nil{},saved,now,_))
      active_empty(cap,at,upto,i,old,at_eq,room(cap,i,old,fit))

def same_pos(h: E.PatchHunk,+s: String,+old: U32,+new: U32) -> {H.pos(E.add(h,s,old,new)) == H.pos(h) : U32}:
  match h:
    case E.PatchHunk{_,_,_,_,_}: {==}

def open_extend(+cap: Nat,+h: E.PatchHunk,+s: String,+old: U32,+new: U32,+k: Nat,+gaps: List<&2,String>,
  +upto: List<&2,String>,+mid: R.Cursor,+stop: R.Cursor,+shown: List<&2,String>,+next: List<&2,String>,
  live: Active(cap,h,k,gaps,upto,mid,shown),one: R.Effect(V.row_cmd(s,Nil{}),mid,stop,next)) ->
  Open(cap,Some{E.add(h,s,old,new)},k,gaps,upto,stop,R.append_lines(shown,next)):
  (pos,rest) = live
  (fit,body) = rest
  +start : R.Cursor = R.Cursor{anchor(k,gaps),upto}
  %Equal.sym(U32,H.pos(E.add(h,s,old,new)),H.pos(h),same_pos(h,s,old,new)) :
    ({U32.to_nat(_) == anchor(k,gaps) : Nat} & N.lt(1n+anchor(k,gaps),cap) &
      R.Effect(V.body_cmds(H.raw_body(E.add(h,s,old,new)),Nil{}),start,stop,R.append_lines(shown,next)))
  (pos,(fit,H.extend(h,s,old,new,start,mid,stop,shown,next,body,one)))

def range_origin(h: E.PatchHunk,+cap: Nat,e: {cap == L.pow2(32n) : Nat},+i: Nat,
  +ep: {U32.to_nat(H.pos(h)) == i : Nat},hfit: N.lt(1n+i,cap)) ->
  {A.origin(H.range(h)) == i : Nat}:
  match h:
    case E.PatchHunk{+o,_,+c,_,_}:
      +small : N.lt(1n+U32.to_nat(o),cap) =
        (%Equal.sym(Nat,U32.to_nat(o),i,ep) : N.lt(1n+_,cap); hfit)
      +fit : N.lt(1n+U32.to_nat(o),L.pow2(32n)) = (%e : N.lt(1n+U32.to_nat(o),_); small)
      Equal.trans(Nat,A.origin(H.range(E.PatchHunk{o,0,c,0,Nil{}})),U32.to_nat(o),i,A.origin_pos(o,c,U32.is_eq(c,0),{==},z => fit),ep)

def close_active(+cap: Nat,e: {cap == L.pow2(32n) : Nat},+h: E.PatchHunk,+out: List<&2,E.PatchHunk>,
  +initial: R.Cursor,+k: Nat,+gaps: List<&2,String>,+upto: List<&2,String>,+now: R.Cursor,+kept: List<&2,String>,+shown: List<&2,String>,
  closed: Closed(out,initial,k,gaps,upto,kept),live: Active(cap,h,k,gaps,upto,now,shown)) ->
  R.Effect(V.hunk_stream(E.close_hunk(Some{h},out),Nil{}),initial,now,R.append_lines(kept,R.append_lines(gaps,shown))):
  (ep,rest) = live
  (fit,body) = rest
  +at : R.Cursor = R.Cursor{k,R.append_lines(gaps,upto)}
  +more = R.append_lines(gaps,shown)
  H.flush(out,h,initial,at,now,kept,more,closed,
    H.hunk_done(h,k,gaps,upto,now,shown,range_origin(h,cap,e,anchor(k,gaps),ep,fit),body))
