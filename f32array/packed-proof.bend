import Base
import ./f32array.bend as A
import ./codec-model.bend as C
import ./layout-proof.bend as G
import ./proofs.bend as Lane
import ./trim-proof.bend as Trim
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L

def slot(+i: U32) -> U32: U32.shrn(i,3n)
def offset(+i: U32) -> U32: U32.and(i,7)
def size(+xs: List<&2,A.Cell>) -> Nat: P.len(A.Cell,A.zero(),xs)
def heap(+d: Nat,+xs: List<&2,A.Cell>) -> Array<A.Cell>: P.build(A.Cell,A.zero(),d,xs)
def read(+xs: List<&2,A.Cell>,+i: U32) -> A.Cell: P.nth(A.Cell,A.zero(),xs,U32.to_nat(slot(i)))
def update(+xs: List<&2,A.Cell>,+i: U32,+v: F32) -> List<&2,A.Cell>:
  P.upd(A.Cell,A.zero(),xs,U32.to_nat(slot(i)),A.put(read(xs,i),offset(i),v))

def capacity(+d: Nat,+xs: List<&2,A.Cell>,+i: U32,+v: F32,h: P.le(Nat.pow(2n,d),size(xs))) -> P.le(Nat.pow(2n,d),size(update(xs,i,v))):
  %Equal.sym(Nat,size(update(xs,i,v)),size(xs),P.len_upd(A.Cell,A.zero(),xs,U32.to_nat(slot(i)),A.put(read(xs,i),offset(i),v))) : P.le(Nat.pow(2n,d),_)
  h

def poke(+d: Nat,+xs: List<&2,A.Cell>,+i: U32,+v: F32,+hd: P.lt(d,32n),+hi: P.lt(U32.to_nat(slot(i)),Nat.pow(2n,d)),hc: P.le(Nat.pow(2n,d),size(xs))) ->
  {heap(d,update(xs,i,v)) == A.poke(heap(d,xs),i,v) : Array<A.Cell>}:
  %P.get_r(A.Cell,A.zero(),d,xs,slot(i),hd,hi) : {heap(d,update(xs,i,v)) == A.poke.of(i,v,_) : Array<A.Cell>}
  P.set_r(A.Cell,A.zero(),d,xs,slot(i),A.put(read(xs,i),offset(i),v),hd,hi,hc)

def word_eq(+i: U32,+j: U32) -> {U32.is_eq(i,j) == Nat.is_eq(U32.to_nat(i),U32.to_nat(j)) : Bool}:
  Equal.cong(Cmp,Bool,Cmp.is_eq,U32.cmp(i,j),Nat.cmp(U32.to_nat(i),U32.to_nat(j)),L.u32_cmp_nat(i,j))

def lane_frame_nat(c: A.Cell,+i: U32,k: Nat,+v: F32,h: {U32.is_eq(i,U32.from_nat(k)) == False{} : Bool},bound: P.lt(k,8n)) ->
  {A.lane(A.put(c,i,v),U32.from_nat(k)) == A.lane(c,U32.from_nat(k)) : F32}:
  match c:
    case A.Cell{v0,v1,v2,v3,v4,v5,v6,v7}:
      match k:
        case 0n:
          %Equal.sym(Bool,U32.is_eq(i,0),False{},h) : {Bool.pick(F32,_,v,v0) == v0 : F32}
          {==}
        case 1n+p0:
          match p0:
            case 0n:
              %Equal.sym(Bool,U32.is_eq(i,1),False{},h) : {Bool.pick(F32,_,v,v1) == v1 : F32}
              {==}
            case 1n+p1:
              match p1:
                case 0n:
                  %Equal.sym(Bool,U32.is_eq(i,2),False{},h) : {Bool.pick(F32,_,v,v2) == v2 : F32}
                  {==}
                case 1n+p2:
                  match p2:
                    case 0n:
                      %Equal.sym(Bool,U32.is_eq(i,3),False{},h) : {Bool.pick(F32,_,v,v3) == v3 : F32}
                      {==}
                    case 1n+p3:
                      match p3:
                        case 0n:
                          %Equal.sym(Bool,U32.is_eq(i,4),False{},h) : {Bool.pick(F32,_,v,v4) == v4 : F32}
                          {==}
                        case 1n+p4:
                          match p4:
                            case 0n:
                              %Equal.sym(Bool,U32.is_eq(i,5),False{},h) : {Bool.pick(F32,_,v,v5) == v5 : F32}
                              {==}
                            case 1n+p5:
                              match p5:
                                case 0n:
                                  %Equal.sym(Bool,U32.is_eq(i,6),False{},h) : {Bool.pick(F32,_,v,v6) == v6 : F32}
                                  {==}
                                case 1n+p6:
                                  match p6:
                                    case 0n:
                                      %Equal.sym(Bool,U32.is_eq(i,7),False{},h) : {Bool.pick(F32,_,v,v7) == v7 : F32}
                                      {==}
                                    case 1n+p7:
                                      Empty.absurd({A.lane(A.put(A.Cell{v0,v1,v2,v3,v4,v5,v6,v7},i,v),U32.from_nat(8n+p7)) == A.lane(A.Cell{v0,v1,v2,v3,v4,v5,v6,v7},U32.from_nat(8n+p7)) : F32},Lane.not_lt_zero(p7,bound))

def lane_frame(c: A.Cell,+i: U32,+j: U32,+v: F32,h: {U32.is_eq(i,j) == False{} : Bool},hj: P.lt(U32.to_nat(j),8n)) -> {A.lane(A.put(c,i,v),j) == A.lane(c,j) : F32}:
  %L.u32_from_to_nat(j) : {A.lane(A.put(c,i,v),_) == A.lane(c,_) : F32}
  lane_frame_nat(c,i,U32.to_nat(j),v,(%Equal.sym(U32,U32.from_nat(U32.to_nat(j)),j,L.u32_from_to_nat(j)) : {U32.is_eq(i,_) == False{} : Bool}; h),hj)

def joined(+i: U32,+j: U32,es: {U32.to_nat(slot(i)) == U32.to_nat(slot(j)) : Nat},
  el: {U32.to_nat(offset(i)) == U32.to_nat(offset(j)) : Nat}) -> {U32.to_nat(i) == U32.to_nat(j) : Nat}:
  +q = U32.to_nat(slot(i))
  +r = U32.to_nat(offset(i))
  +s = U32.to_nat(slot(j))
  +t = U32.to_nat(offset(j))
  +e : {Nat.add(Nat.mul(8n,q),r) == Nat.add(Nat.mul(8n,s),t) : Nat} =
    (%es : {Nat.add(Nat.mul(8n,q),r) == Nat.add(Nat.mul(8n,_),t) : Nat}
     %el : {Nat.add(Nat.mul(8n,q),r) == Nat.add(Nat.mul(8n,q),_) : Nat}
     {==})
  Equal.trans(Nat,U32.to_nat(i),Nat.add(Nat.mul(8n,q),r),U32.to_nat(j),G.split3(i),
    Equal.trans(Nat,Nat.add(Nat.mul(8n,q),r),Nat.add(Nat.mul(8n,s),t),U32.to_nat(j),e,
      Equal.sym(Nat,U32.to_nat(j),Nat.add(Nat.mul(8n,s),t),G.split3(j))))

def nat_eq_refl(n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: nat_eq_refl(p)

def eq_comm(a: Nat,b: Nat) -> {Nat.is_eq(a,b) == Nat.is_eq(b,a) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n: {==}
    case 1n+i 1n+j: eq_comm(i,j)

def offset_diff(ok: Bool,+i: U32,+j: U32,e: {U32.is_eq(offset(i),offset(j)) == ok : Bool},
  es: {U32.to_nat(slot(i)) == U32.to_nat(slot(j)) : Nat},h: {Nat.is_eq(U32.to_nat(i),U32.to_nat(j)) == False{} : Bool}) ->
  {U32.is_eq(offset(i),offset(j)) == False{} : Bool}:
  match ok:
    case False{}: e
    case True{}:
      +a = U32.to_nat(offset(i))
      +b = U32.to_nat(offset(j))
      +he : {Nat.is_eq(a,b) == True{} : Bool} = (%word_eq(offset(i),offset(j)) : {_ == True{} : Bool}; e)
      +p = joined(i,j,es,Trim.nat_eq(a,b,he))
      +re : {True{} == Nat.is_eq(U32.to_nat(i),U32.to_nat(j)) : Bool} =
        (%p : {True{} == Nat.is_eq(U32.to_nat(i),_) : Bool}
         Equal.sym(Bool,Nat.is_eq(U32.to_nat(i),U32.to_nat(i)),True{},nat_eq_refl(U32.to_nat(i))))
      +bad = Equal.trans(Bool,True{},Nat.is_eq(U32.to_nat(i),U32.to_nat(j)),False{},re,h)
      Empty.absurd({U32.is_eq(offset(i),offset(j)) == False{} : Bool},Lane.false_true(Equal.sym(Bool,True{},False{},bad)))

def peek_frame_at(same: Bool,+xs: List<&2,A.Cell>,+i: U32,+j: U32,+v: F32,
  e: {Nat.is_eq(U32.to_nat(slot(j)),U32.to_nat(slot(i))) == same : Bool},
  h: {Nat.is_eq(U32.to_nat(i),U32.to_nat(j)) == False{} : Bool},hj: P.lt(U32.to_nat(slot(j)),size(xs))) ->
  {C.peek(update(xs,i,v),j) == C.peek(xs,j) : F32}:
  match same:
    case False{}:
      %C.nth_upd_ne(A.Cell,A.zero(),xs,U32.to_nat(slot(j)),U32.to_nat(slot(i)),A.put(read(xs,i),offset(i),v),e) : {A.lane(_,offset(j)) == A.lane(read(xs,j),offset(j)) : F32}
      {==}
    case True{}:
      +s = U32.to_nat(slot(j))
      +t = U32.to_nat(slot(i))
      +cell = A.put(read(xs,i),offset(i),v)
      +es = Trim.nat_eq(s,t,e)
      +h0 = L.lt_rw(t,s,size(xs),Equal.sym(Nat,s,t,es),hj)
      +out = update(xs,i,v)
      +p = Equal.cong(Nat,A.Cell,k => P.nth(A.Cell,A.zero(),out,k),s,t,es)
      +hit = Equal.trans(A.Cell,read(out,j),read(out,i),cell,p,
        Equal.sym(A.Cell,cell,read(out,i),P.nth_upd_same(A.Cell,A.zero(),xs,t,cell,h0)))
      +old = Equal.cong(Nat,F32,k => A.lane(P.nth(A.Cell,A.zero(),xs,k),offset(j)),t,s,Equal.sym(Nat,s,t,es))
      +keep = lane_frame(read(xs,i),offset(i),offset(j),v,offset_diff(U32.is_eq(offset(i),offset(j)),i,j,{==},Equal.sym(Nat,s,t,es),h),G.bound3(j))
      Equal.trans(F32,C.peek(out,j),A.lane(cell,offset(j)),C.peek(xs,j),
        Equal.cong(A.Cell,F32,k => A.lane(k,offset(j)),read(out,j),cell,hit),
        Equal.trans(F32,A.lane(cell,offset(j)),A.lane(read(xs,i),offset(j)),C.peek(xs,j),keep,old))

def peek_frame(+xs: List<&2,A.Cell>,+i: U32,+j: U32,+v: F32,
  h: {Nat.is_eq(U32.to_nat(i),U32.to_nat(j)) == False{} : Bool},hj: P.lt(U32.to_nat(slot(j)),size(xs))) ->
  {C.peek(update(xs,i,v),j) == C.peek(xs,j) : F32}:
  peek_frame_at(Nat.is_eq(U32.to_nat(slot(j)),U32.to_nat(slot(i))),xs,i,j,v,{==},h,hj)

def peek_hit(+xs: List<&2,A.Cell>,+i: U32,+v: F32,hi: P.lt(U32.to_nat(slot(i)),size(xs))) -> {C.peek(update(xs,i,v),i) == v : F32}:
  %P.nth_upd_same(A.Cell,A.zero(),xs,U32.to_nat(slot(i)),A.put(read(xs,i),offset(i),v),hi) : {A.lane(_,offset(i)) == v : F32}
  Lane.lane_put(read(xs,i),offset(i),v,Lane.low3(i))
