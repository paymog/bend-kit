import Base
import ./codec.bend as C
import ./cursor-fault-proof.bend as F
import bend-kit-bytes@0.3.3.3/bytes.bend as B

def stop(f: Nat,buf: B.Bytes,+i: U32,+e: U32,acc: List<&1,C.Notice>) ->
  F.Fault<List<&1,C.Notice>,C.notices(f,C.Stop{F.stopped(buf,i,e),acc})>:
  match f:
    case 0n: F.here(List<&1,C.Notice>,buf,i,e,List.reverse(&1,C.Notice,acc))
    case 1n+_: F.here(List<&1,C.Notice>,buf,i,e,List.reverse(&1,C.Notice,acc))

def Continue(+f: Nat) -> Type:
  match f:
    case 0n: Unit
    case 1n+p: @+k: U32 -> @buf: B.Bytes -> @+i: U32 -> @+e: U32 -> @acc: List<&1,C.Notice> ->
      F.Fault<List<&1,C.Notice>,C.notices(p,C.notice.push(k,acc,C.cstr(F.stopped(buf,i,e))))>

def pick(zero: Bool,+f: Nat,+k: U32,buf: B.Bytes,+i: U32,+e: U32,acc: List<&1,C.Notice>,next: Continue(f)) ->
  F.Fault<List<&1,C.Notice>,C.notices(f,C.loop.pick(U32,C.Notice,zero,F.stopped(buf,i,e),k,acc))>:
  match zero:
    case True{}: stop(f,buf,i,e,acc)
    case False{}:
      match f:
        case 0n: F.here(List<&1,C.Notice>,buf,i,e,List.reverse(&1,C.Notice,acc))
        case 1n+_: next(k,buf,i,e,acc)

def word(+f: Nat,-r: C.Cur & U32,acc: List<&1,C.Notice>,bad: F.Fault<U32,r>,next: Continue(f)) ->
  F.Fault<List<&1,C.Notice>,C.notices(f,C.notice.code(acc,r))>:
  F.Fault{buf,+i,+e,+k,eq} = bad
  %Equal.sym(C.Cur & U32,r,(F.stopped(buf,i,e),k),eq) : F.Fault<List<&1,C.Notice>,C.notices(f,C.notice.code(acc,_))>
  pick(U32.is_eq(k,0),f,k,buf,i,e,acc,next)

def value(+f: Nat,+k: U32,-r: C.Cur & B.Bytes,acc: List<&1,C.Notice>,bad: F.Fault<B.Bytes,r>,next: Continue(f)) ->
  F.Fault<List<&1,C.Notice>,C.notices(f,C.notice.push(k,acc,r))>:
  F.Fault{buf,+i,+e,v,eq} = bad
  %Equal.sym(C.Cur & B.Bytes,r,(F.stopped(buf,i,e),v),eq) : F.Fault<List<&1,C.Notice>,C.notices(f,C.notice.push(k,acc,_))>
  word(f,C.uint(F.stopped(buf,i,e),1),Con{C.Notice{k,v},acc},F.uint(buf,i,e,1),next)

def more(+f: Nat,+k: U32,-r: C.Cur & B.Bytes,acc: List<&1,C.Notice>,bad: F.Fault<B.Bytes,r>) ->
  F.Fault<List<&1,C.Notice>,C.notices(f,C.notice.push(k,acc,r))>:
  match f:
    case 0n: value(0n,k,r,acc,bad,Unit{})
    case 1n+p:
      value(1n+p,k,r,acc,bad,code => buf => i => e => rest => more(p,code,C.cstr(F.stopped(buf,i,e)),rest,F.cstr(buf,i,e)))
