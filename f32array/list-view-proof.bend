import Base
import ./f32array.bend as A
import ./codec-model.bend as C
import ./trace-layout.bend as Trace
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def length(+xs: List<&2,F32>) -> Nat: P.len(F32,0.0,xs)
def nth(+xs: List<&2,F32>,+i: Nat) -> F32: P.nth(F32,0.0,xs,i)

type Source is Data:
  Packed{cells: List<&2,A.Cell>}
  Listed{xs: List<&2,F32>}
  Window{cells: List<&2,A.Cell>, start: Nat}

def observe(source: Source,+n: Nat) -> F32:
  match source:
    case Packed{cells}: C.peek(cells,U32.from_nat(n))
    case Listed{xs}: nth(xs,n)
    case Window{cells,start}: C.peek(cells,U32.from_nat(Nat.add(start,n)))

def gather(+source: Source,n: Nat,acc: List<&2,F32>) -> List<&2,F32>:
  match n:
    case 0n: acc
    case 1n++p: gather(source,p,Con{observe(source,p),acc})

def prepend(+v: F32,+xs: List<&2,F32>,+ys: List<&2,F32>,e: {xs == ys : List<&2,F32>}) -> {Con{v,xs} == Con{v,ys} : List<&2,F32>}:
  Equal.cong(List<&2,F32>,List<&2,F32>,t => Con{v,t},xs,ys,e)

def Agreement(n: Nat,+a: Source,+b: Source) -> Type:
  match n:
    case 0n: Unit
    case 1n++p: {observe(a,p) == observe(b,p) : F32} & Agreement(p,a,b)

def agree(n: Nat,+a: Source,+b: Source,+xs: List<&2,F32>,e: Agreement(n,a,b)) -> {gather(a,n,xs) == gather(b,n,xs) : List<&2,F32>}:
  match n:
    case 0n: {==}
    case 1n++p:
      (head,tail) = e
      %Equal.sym(F32,observe(a,p),observe(b,p),head) : {gather(a,p,Con{_,xs}) == gather(b,p,Con{observe(b,p),xs}) : List<&2,F32>}
      agree(p,a,b,Con{observe(b,p),xs},tail)

def shift(+x: F32,+xs: List<&2,F32>,n: Nat,+acc: List<&2,F32>) -> {gather(Listed{Con{x,xs}},1n+n,acc) == Con{x,gather(Listed{xs},n,acc)} : List<&2,F32>}:
  match n:
    case 0n: {==}
    case 1n++p: shift(x,xs,p,Con{nth(xs,p),acc})

def append(+xs: List<&2,F32>,ys: List<&2,F32>) -> List<&2,F32>:
  match xs:
    case Nil{}: ys
    case Con{x,t}: Con{x,append(t,ys)}

def gather_list(+xs: List<&2,F32>,+acc: List<&2,F32>) -> {gather(Listed{xs},length(xs),acc) == append(xs,acc) : List<&2,F32>}:
  match xs:
    case Nil{}: {==}
    case Con{x,t}:
      +p = length(t)
      %Equal.sym(List<&2,F32>,gather(Listed{Con{x,t}},1n+p,acc),Con{x,gather(Listed{t},p,acc)},shift(x,t,p,acc)) : {_ == Con{x,append(t,acc)} : List<&2,F32>}
      prepend(x,gather(Listed{t},p,acc),append(t,acc),gather_list(t,acc))

def empty_tail(+xs: List<&2,F32>) -> {append(xs,Nil{}) == xs : List<&2,F32>}:
  match xs:
    case Nil{}: {==}
    case Con{x,t}:
      %empty_tail(t) : {Con{x,append(t,Nil{})} == Con{x,_} : List<&2,F32>}
      {==}

def index_word(+i: U32,+p: Nat,+e: {U32.to_nat(i) == p : Nat}) -> {i == U32.from_nat(p) : U32}:
  +bound = L.lt_rw(p,U32.to_nat(i),L.pow2(32n),Equal.sym(Nat,U32.to_nat(i),p,e),L.u32_to_nat_lt(i))
  L.u32_to_nat_inj(i,U32.from_nat(p),Equal.trans(Nat,U32.to_nat(i),p,U32.to_nat(U32.from_nat(p)),e,
    Equal.sym(Nat,U32.to_nat(U32.from_nat(p)),p,L.u32_to_from_nat(p,bound))))

def reader(n: Nat,+out: List<&2,A.Cell>,+i: U32,+acc: List<&2,F32>,h: {n == 1n+U32.to_nat(i) : Nat}) ->
  {C.list_go(n,out,C.peek(out,i),i,acc) == gather(Packed{out},n,acc) : List<&2,F32>}:
  match n:
    case 0n: {==}
    case 1n++p:
      match p:
        case 0n:
          +at = index_word(i,0n,Equal.sym(Nat,0n,U32.to_nat(i),P.succ_inj(0n,U32.to_nat(i),h)))
          %at : {Con{C.peek(out,i),acc} == Con{C.peek(out,_),acc} : List<&2,F32>}
          {==}
        case 1n++q:
          +e = Equal.sym(Nat,1n+q,U32.to_nat(i),P.succ_inj(1n+q,U32.to_nat(i),h))
          +at = index_word(i,1n+q,e)
          %at : {C.list_go(1n+q,out,C.peek(out,(i - 1 : U32)),(i - 1 : U32),Con{C.peek(out,i),acc}) == gather(Packed{out},1n+q,Con{C.peek(out,_),acc}) : List<&2,F32>}
          +ed = Trace.pred_nat(i,q,e)
          reader(1n+q,out,(i - 1 : U32),Con{C.peek(out,i),acc},
            Equal.cong(Nat,Nat,x => 1n+x,q,U32.to_nat((i - 1 : U32)),Equal.sym(Nat,U32.to_nat((i - 1 : U32)),q,ed)))

def read_top(+len: U32,+n: Nat,+out: List<&2,A.Cell>,+e: {U32.to_nat(len) == n : Nat}) ->
  {C.to_list(len,out) == gather(Packed{out},n,Nil{}) : List<&2,F32>}:
  match n:
    case 0n:
      %Equal.sym(Nat,U32.to_nat(len),0n,e) : {C.list_go(_,out,C.peek(out,(len - 1 : U32)),(len - 1 : U32),Nil{}) == Nil{} : List<&2,F32>}
      {==}
    case 1n+p:
      +idx = (len - 1 : U32)
      +ed = Trace.pred_nat(len,p,e)
      %Equal.sym(Nat,U32.to_nat(len),1n+p,e) : {C.list_go(_,out,C.peek(out,idx),idx,Nil{}) == gather(Packed{out},1n+p,Nil{}) : List<&2,F32>}
      reader(1n+p,out,idx,Nil{},Equal.cong(Nat,Nat,q => 1n+q,p,U32.to_nat(idx),Equal.sym(Nat,U32.to_nat(idx),p,ed)))

def gather_length(+a: Source,n: Nat,+xs: List<&2,F32>) -> {length(gather(a,n,xs)) == Nat.add(n,length(xs)) : Nat}:
  match n:
    case 0n: {==}
    case 1n++p:
      %Equal.sym(Nat,1n+Nat.add(p,length(xs)),Nat.add(p,1n+length(xs)),P.add_succ(p,length(xs))) : {length(gather(a,p,Con{observe(a,p),xs})) == _ : Nat}
      gather_length(a,p,Con{observe(a,p),xs})

def gather_tail(+a: Source,n: Nat,+k: Nat,+xs: List<&2,F32>) -> {nth(gather(a,n,xs),Nat.add(n,k)) == nth(xs,k) : F32}:
  match n:
    case 0n: {==}
    case 1n++p:
      %Equal.sym(Nat,Nat.add(1n+p,k),Nat.add(p,1n+k),P.add_succ(p,k)) : {nth(gather(a,p,Con{observe(a,p),xs}),_) == nth(xs,k) : F32}
      gather_tail(a,p,1n+k,Con{observe(a,p),xs})

def gather_at(+a: Source,+k: Nat,extra: Nat,+xs: List<&2,F32>) -> {nth(gather(a,Nat.add(extra,1n+k),xs),k) == observe(a,k) : F32}:
  match extra:
    case 0n:
      %N.add_zero(k) : {nth(gather(a,k,Con{observe(a,k),xs}),_) == observe(a,k) : F32}
      gather_tail(a,k,0n,Con{observe(a,k),xs})
    case 1n++p: gather_at(a,k,p,Con{observe(a,Nat.add(p,1n+k)),xs})

def gather_point(+n: Nat,+a: Source,+k: Nat,+xs: List<&2,F32>,h: P.lt(k,n)) -> {nth(gather(a,n,xs),k) == observe(a,k) : F32}:
  +extra = Nat.sub(n,1n+k)
  +m = Nat.add(extra,1n+k)
  +e = N.sub_add_cancel(n,1n+k,N.succ_le_of_lt(k,n,h))
  Equal.trans(F32,nth(gather(a,n,xs),k),nth(gather(a,m,xs),k),observe(a,k),
    Equal.cong(Nat,F32,i => nth(gather(a,i,xs),k),n,m,Equal.sym(Nat,m,n,e)),gather_at(a,k,extra,xs))
