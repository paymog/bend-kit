import Base
import ./LAWS.bend as Laws
import ./parse.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./json-token-proof.bend as Token
import ./json-projected-proof.bend as Reference
import ./json-quote-document-reject-proof.bend as Quote
import ./json-number-malformed-proof.bend as Number
import ./json-keyword-document-proof.bend as Keyword
import ./json-replay-document-proof.bend as JsonReplay

def Laws.quoted_string_agreement(white, s, limit, cap, spaced, bounded):
  Quote.document(white,s,limit,cap,spaced,bounded)

def Laws.number_document_agreement(white, s, limit, cap, spaced, bounded, numeric):
  Number.numeric(white,s,limit,cap,spaced,bounded,numeric)

def Laws.keyword_document_agreement(white, word, tail, limit, cap, spaced, bounded):
  Keyword.document(white,word,tail,limit,cap,spaced,bounded)

def Laws.document_agreement(s, limit, cap, bounded):
  (+scalars, +fits) = bounded
  JsonReplay.document(s,limit,cap,scalars,fits)

def Laws.lit_consumes_prefix(text, tail, off, left):
  Token.literal(text,tail,off,left)

def Laws.take_while_consumes_run(accept, text, tail, off, left, run, fence):
  Token.scan(~accept,text,tail,off,left,run,fence)

def map_id(~A: Data, r: P.Res<A>) -> {P.map.r(~A, ~A, ~(x => x), r) == r : P.Res<A>}:
  match r:
    case P.Ok{v, c}: {==}
    case P.Err{o, w}: {==}

def Laws.map_identity(A, p, c):
  map_id(~A, p(c))

def map_comp(~A: Data, ~B: Data, ~C: Data, ~f: A -> B, ~g: B -> C, r: P.Res<A>) ->
    {P.map.r(~A, ~C, ~(x => g(f(x))), r) == P.map.r(~B, ~C, ~g, P.map.r(~A, ~B, ~f, r)) : P.Res<C>}:
  match r:
    case P.Ok{v, c}: {==}
    case P.Err{o, w}: {==}

def Laws.map_composition(A, B, C, p, f, g, c):
  map_comp(~A, ~B, ~C, ~f, ~g, p(c))

def Laws.bind_left_identity(A, B, k, a, c):
  {==}

def bind_id(~A: Data, r: P.Res<A>) -> {P.bind.r(~A, ~A, ~(v => c => P.pure(A, v, c)), r) == r : P.Res<A>}:
  match r:
    case P.Ok{v, c}: {==}
    case P.Err{o, w}: {==}

def Laws.bind_right_identity(A, p, c):
  bind_id(~A, p(c))

def bind_assoc(~A: Data, ~B: Data, ~C: Data, ~k: A -> P.Cur -> P.Res<B>, ~j: B -> P.Cur -> P.Res<C>, r: P.Res<A>) ->
    {P.bind.r(~B, ~C, ~j, P.bind.r(~A, ~B, ~k, r)) ==
      P.bind.r(~A, ~C, ~(v => c => P.bind(~B, ~C, ~(d => k(v, d)), ~j, c)), r) : P.Res<C>}:
  match r:
    case P.Ok{v, c}: {==}
    case P.Err{o, w}: {==}

def Laws.bind_associativity(A, B, C, p, k, j, c):
  bind_assoc(~A, ~B, ~C, ~k, ~j, p(c))

def seq_last(~A: Data, ~B: Data, ~C: Data, +a: A, +b: B, r: P.Res<C>) ->
    {P.map.r(~P.Both(P.Both(A, B), C), ~P.Both(A, P.Both(B, C)), ~(v => Laws.reassociate(A, B, C, v)),
       P.seq.b(P.Both(A, B), C, (a, b), r)) ==
     P.seq.b(A, P.Both(B, C), a, P.seq.b(B, C, b, r)) : P.Res<P.Both(A, P.Both(B, C))>}:
  match r:
    case P.Ok{v, c}: {==}
    case P.Err{o, w}: {==}

def seq_middle(~A: Data, ~B: Data, ~C: Data, ~r: P.Cur -> P.Res<C>, +a: A, b: P.Res<B>) ->
    {P.map.r(~P.Both(P.Both(A, B), C), ~P.Both(A, P.Both(B, C)), ~(v => Laws.reassociate(A, B, C, v)),
       P.seq.a(~P.Both(A, B), ~C, ~r, P.seq.b(A, B, a, b))) ==
     P.seq.b(A, P.Both(B, C), a, P.seq.a(~B, ~C, ~r, b)) : P.Res<P.Both(A, P.Both(B, C))>}:
  match b:
    case P.Ok{v, c}: seq_last(~A, ~B, ~C, a, v, r(c))
    case P.Err{o, w}: {==}

def seq_first(~A: Data, ~B: Data, ~C: Data, ~q: P.Cur -> P.Res<B>, ~r: P.Cur -> P.Res<C>, a: P.Res<A>) ->
    {P.map.r(~P.Both(P.Both(A, B), C), ~P.Both(A, P.Both(B, C)), ~(v => Laws.reassociate(A, B, C, v)),
       P.seq.a(~P.Both(A, B), ~C, ~r, P.seq.a(~A, ~B, ~q, a))) ==
     P.seq.a(~A, ~P.Both(B, C), ~(d => P.seq(~B, ~C, ~q, ~r, d)), a) : P.Res<P.Both(A, P.Both(B, C))>}:
  match a:
    case P.Ok{v, c}: seq_middle(~A, ~B, ~C, ~r, v, q(c))
    case P.Err{o, w}: {==}

def Laws.seq_associativity(A, B, C, p, q, r, c):
  seq_first(~A, ~B, ~C, ~q, ~r, p(c))

def progress_error(-A: Data, +v: A, d: P.Cur, +o: U32, h: {U32.is_lt(o, P.off(d)) == False{} : Bool}) ->
    {P.progress(A, o, P.Ok{v, d}) == P.Err{P.off(d), "progress"} : P.Res<A>}:
  match d:
    case P.Cur{s, +o2, n}:
      %Equal.sym(Bool,U32.is_lt(o, o2),False{},h) : {P.progress.if(A, _, v, P.Cur{s, o2, n}, o2) == P.Err{o2, "progress"} : P.Res<A>}
      {==}

def many_error(~A: Data, ~p: P.Cur -> P.Res<A>, fuel: Nat, +c: P.Cur, o: U32, want: String) ->
    {P.many.go(~A, ~p, fuel, c, Nil{}, P.Err{o, want}) == P.Ok{Nil{}, c} : P.Res<List<&2, A>>}:
  match fuel:
    case 0n: {==}
    case 1n+k: {==}

def Laws.many_stops_without_progress(A, p, c, v, d, run, stuck):
  %Equal.sym(P.Res<A>,p(c),P.Ok{v, d},run) :
    {P.many.go(~A, ~p, P.fuel(c), c, Nil{}, P.progress(A, P.off(c), _)) == P.Ok{Nil{}, c} : P.Res<List<&2, A>>}
  %Equal.sym(P.Res<A>,P.progress(A, P.off(c), P.Ok{v, d}),P.Err{P.off(d), "progress"},progress_error(A,v,d,P.off(c),stuck)) :
    {P.many.go(~A, ~p, P.fuel(c), c, Nil{}, _) == P.Ok{Nil{}, c} : P.Res<List<&2, A>>}
  many_error(~A, ~p, P.fuel(c), c, P.off(d), "progress")

def reverse_count(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) ->
    {List.length(&2, A, List.reverse.go(&2, A, xs, acc)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, acc)) : Nat}:
  match xs:
    case Nil{}: {==}
    case h <> +t:
      +x = List.length(&2, A, t)
      +y = List.length(&2, A, acc)
      %N.add_succ(x,y) : {List.length(&2, A, List.reverse.go(&2, A, t, h <> acc)) == _ : Nat}
      reverse_count(A, t, h <> acc)

def count_reversed(-A: Data, +acc: List<&2, A>) -> {List.length(&2, A, List.reverse(&2, A, acc)) == List.length(&2, A, acc) : Nat}:
  +n = List.length(&2, A, acc)
  Equal.trans(Nat, List.length(&2, A, List.reverse(&2, A, acc)), Nat.add(n,0n), n, reverse_count(A,acc,Nil{}), N.add_zero(n))

def result_bound(-A: Data, +acc: List<&2, A>, +f: Nat) ->
    N.le(List.length(&2, A, List.reverse(&2, A, acc)), Nat.add(f,List.length(&2, A, acc))):
  +n = List.length(&2, A, acc)
  %Equal.sym(Nat,List.length(&2, A, List.reverse(&2, A, acc)),n,count_reversed(A,acc)) : N.le(_,Nat.add(f,n))
  N.le_add_left(n,f)

def many_bound(~A: Data, ~p: P.Cur -> P.Res<A>, fuel: Nat, c: P.Cur, +acc: List<&2, A>, result: P.Res<A>) ->
    N.le(Laws.result_count(A, P.many.go(~A, ~p, fuel, c, acc, result)), Nat.add(fuel,List.length(&2, A, acc))):
  match fuel:
    case 0n:
      result_bound(A,acc,0n)
    case 1n+ +k:
      match result:
        case P.Err{o,w}:
          result_bound(A,acc,1n+k)
        case P.Ok{+v,+d}:
          %N.add_succ(k,List.length(&2, A, acc)) : N.le(Laws.result_count(A,P.many.go(~A,~p,k,d,v <> acc,P.progress(A,P.off(d),p(d)))),_)
          many_bound(~A,~p,k,d,v <> acc,P.progress(A,P.off(d),p(d)))

def Laws.many_bounded(A, p, c):
  %N.add_zero(P.fuel(c)) :
    N.le(Laws.result_count(A,P.many(~A,~p,c)),_)
  many_bound(~A,~p,P.fuel(c),c,Nil{},P.progress(A,P.off(c),p(c)))

def first(-A: Data, a: P.Res<A>, b: P.Res<A>) -> P.Res<A>:
  match a:
    case P.Ok{v,c}: P.Ok{v,c}
    case P.Err{o,w}:
      match b:
        case P.Ok{v,c}: P.Ok{v,c}
        case P.Err{p,z}: P.Err{U32.max(o,p),""}

def max_body(+a: U32, +b: U32) ->
    {U32.max(a,b) == Bool.pick(U32,Cmp.is_lt(U32.cmp(a,b)),b,a) : U32}:
  match a b:
    case U32{x} U32{y}: {==}

def alt_pick_at(-A: Data, c: Cmp, +a: U32, +b: U32, x: String, y: String) ->
    {Laws.without_want(A,P.alt.pick(A,c,a,x,b,y)) == P.Err{Bool.pick(U32,Cmp.is_lt(c),b,a),""} : P.Res<A>}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def observe_err(-A: Data, +o: U32, w: String, r: P.Res<A>) ->
    {Laws.without_want(A,P.alt.e(A,o,w,r)) == first(A,P.Err{o,""},Laws.without_want(A,r)) : P.Res<A>}:
  match r:
    case P.Ok{v,c}: {==}
    case P.Err{+p,+x}:
      %Equal.sym(U32,U32.max(o,p),Bool.pick(U32,Cmp.is_lt(U32.cmp(o,p)),p,o),max_body(o,p)) :
        {Laws.without_want(A,P.alt.pick(A,U32.cmp(o,p),o,w,p,x)) == P.Err{_,""} : P.Res<A>}
      alt_pick_at(A,U32.cmp(o,p),o,p,w,x)

def observe_alt(~A: Data, ~q: P.Cur -> P.Res<A>, +c: P.Cur, a: P.Res<A>) ->
    {Laws.without_want(A,P.alt.r(~A,~q,c,a)) == first(A,Laws.without_want(A,a),Laws.without_want(A,q(c))) : P.Res<A>}:
  match a:
    case P.Ok{v,d}: {==}
    case P.Err{o,w}: observe_err(A,o,w,q(c))

def first_assoc(-A: Data, a: P.Res<A>, b: P.Res<A>, c: P.Res<A>) ->
    {first(A,first(A,a,b),c) == first(A,a,first(A,b,c)) : P.Res<A>}:
  match a:
    case P.Ok{v,d}: {==}
    case P.Err{+o,w}:
      match b:
        case P.Ok{v,d}: {==}
        case P.Err{+p,x}:
          match c:
            case P.Ok{v,d}: {==}
            case P.Err{+q,y}:
              Equal.cong(U32,P.Res<A>,n => P.Err{n,""},U32.max(U32.max(o,p),q),U32.max(o,U32.max(p,q)),L.u32_max_assoc(o,p,q))

def Laws.alt_associativity(A, p, q, r, c):
  +x = Laws.without_want(A,p(c))
  +y = Laws.without_want(A,q(c))
  +z = Laws.without_want(A,r(c))
  +l = P.alt(~A,~p,~q,c)
  +m = P.alt(~A,~q,~r,c)
  %Equal.sym(P.Res<A>,Laws.without_want(A,P.alt.r(~A,~r,c,l)),first(A,Laws.without_want(A,l),z),observe_alt(~A,~r,c,l)) :
    {_ == Laws.without_want(A,P.alt(~A,~p,~(d => P.alt(~A,~q,~r,d)),c)) : P.Res<A>}
  %Equal.sym(P.Res<A>,Laws.without_want(A,P.alt(~A,~p,~(d => P.alt(~A,~q,~r,d)),c)),first(A,x,Laws.without_want(A,m)),
    observe_alt(~A,~(d => P.alt(~A,~q,~r,d)),c,p(c))) :
    {first(A,Laws.without_want(A,l),z) == _ : P.Res<A>}
  %Equal.sym(P.Res<A>,Laws.without_want(A,l),first(A,x,y),observe_alt(~A,~q,c,p(c))) :
    {first(A,_,z) == first(A,x,Laws.without_want(A,m)) : P.Res<A>}
  %Equal.sym(P.Res<A>,Laws.without_want(A,m),first(A,y,z),observe_alt(~A,~r,c,q(c))) :
    {first(A,first(A,x,y),z) == first(A,x,_) : P.Res<A>}
  first_assoc(A,x,y,z)

def Laws.start_valid(s):
  ({==},{==})

def cursor_add(+o: U32, +delta: U32, +n: Nat, +len: Nat, cap: N.lt(len,L.pow2(32n)),
    +total: {Nat.add(Nat.add(U32.to_nat(o),U32.to_nat(delta)),n) == len : Nat}) ->
    {Nat.add(U32.to_nat(U32.add(o,delta)),n) == len : Nat}:
  +more = Nat.add(U32.to_nat(o),U32.to_nat(delta))
  room = N.lt_of_le_of_lt(more,Nat.add(more,n),L.pow2(32n),N.le_add_right(more,n),
    L.lt_rw(Nat.add(more,n),len,L.pow2(32n),total,cap))
  %Equal.sym(Nat,U32.to_nat(U32.add(o,delta)),more,L.u32_add_nat(o,delta,room)) : {Nat.add(_,n) == len : Nat}
  total

def cursor_inc(+o: U32, +n: Nat, +len: Nat, cap: N.lt(len,L.pow2(32n)),
    total: {Nat.add(U32.to_nat(o),1n+n) == len : Nat}) ->
    {Nat.add(U32.to_nat(U32.add(o,1)),n) == len : Nat}:
  +j = U32.to_nat(o)
  +w = U32.to_nat(1)
  cursor_add(o,1,n,len,cap,Equal.trans(Nat,Nat.add(Nat.add(j,w),n),Nat.add(j,1n+n),len,N.add_assoc(j,w,n),total))

def satisfy_step(ok: Bool, h: U32, +tail: String, +o: U32, +n: Nat, want: String, +len: Nat,
    cap: N.lt(len,L.pow2(32n)), +fuel: {1n+String.length(tail) == n : Nat}, total: {Nat.add(U32.to_nat(o),n) == len : Nat}) ->
    Laws.cursor_result(U32,len,P.satisfy.if(ok,h,tail,o,n,want)):
  match ok:
    case False{}: Unit{}
    case True{}:
      %fuel : Laws.cursor_valid(len,P.Cur{tail,U32.add(o,1),P.dec(_)})
      ({==},cursor_inc(o,String.length(tail),len,cap,(%Equal.sym(Nat,1n+String.length(tail),n,fuel) : {Nat.add(U32.to_nat(o),_) == len : Nat}; total)))

def satisfy_valid(~f: @+c: U32 -> Bool, want: String, c: P.Cur, +len: Nat, cap: N.lt(len,L.pow2(32n)), valid: Laws.cursor_valid(len,c)) ->
    Laws.cursor_result(U32,len,P.satisfy(~f,want,c)):
  match c:
    case P.Cur{s,+o,+n}:
      match s:
        case SNil{}: Unit{}
        case SCon{Chr{+h},+t}:
          (fuel,total) = valid
          satisfy_step(f(h),h,t,o,n,want,len,cap,fuel,total)

def Laws.satisfy_preserves_cursor(accept, want, c, len, cap, valid):
  satisfy_valid(~accept,want,c,len,cap,valid)

def prefix_tail(same: Bool, +p: String, +s: String,
    h: {String.starts_with.go.if(p,s,same) == True{} : Bool}) -> {String.starts_with.go(p,s) == True{} : Bool}:
  match same:
    case True{}: h
    case False{}: Empty.absurd({String.starts_with.go(p,s) == True{} : Bool},B.false_ne_true()(h))

def prefix_length(p: String, s: String, h: {String.starts_with(s,p) == True{} : Bool}) ->
    {Nat.add(String.length(p),String.length(String.drop(s,String.length(p)))) == String.length(s) : Nat}:
  match p s:
    case SNil{} SNil{}: {==}
    case SNil{} SCon{x,xs}: {==}
    case SCon{x,xs} SNil{}:
      Empty.absurd({1n+Nat.add(String.length(xs),0n) == 0n : Nat},B.false_ne_true()(h))
    case SCon{+x,+xs} SCon{+y,+ys}:
      +a = Nat.add(String.length(xs),String.length(String.drop(ys,String.length(xs))))
      Equal.cong(Nat,Nat,n => 1n+n,a,String.length(ys),prefix_length(xs,ys,prefix_tail(Char.is_eq(y,x),xs,ys,h)))

def cursor_skip(+o: U32, +k: Nat, +n: Nat, +len: Nat, +cap: N.lt(len,L.pow2(32n)),
    +total: {Nat.add(U32.to_nat(o),Nat.add(k,n)) == len : Nat}) ->
    {Nat.add(U32.to_nat(U32.add(o,U32.from_nat(k))),n) == len : Nat}:
  +kn = Nat.add(k,n)
  +j = U32.to_nat(o)
  +fit = N.lt_of_le_of_lt(k,Nat.add(j,kn),L.pow2(32n),
    N.le_trans(k,kn,Nat.add(j,kn),N.le_add_right(k,n),N.le_add_left(kn,j)),
    L.lt_rw(Nat.add(j,kn),len,L.pow2(32n),total,cap))
  +d = U32.from_nat(k)
  +v = U32.to_nat(d)
  +dlen : {Nat.add(Nat.add(j,v),n) == len : Nat} =
    (%Equal.sym(Nat,v,k,L.u32_to_from_nat(k,fit)) : {Nat.add(Nat.add(j,_),n) == len : Nat};
     Equal.trans(Nat,Nat.add(Nat.add(j,k),n),Nat.add(j,kn),len,N.add_assoc(j,k,n),total))
  cursor_add(o,d,n,len,cap,dlen)

def remaining_after(+n: Nat, +k: Nat, +r: Nat, eq: {Nat.add(k,r) == n : Nat}) -> {Nat.sub(n,k) == r : Nat}:
  %eq : {Nat.sub(_,k) == r : Nat}
  %Equal.sym(Nat,Nat.add(k,r),Nat.add(r,k),N.add_comm(k,r)) : {Nat.sub(_,k) == r : Nat}
  N.add_sub_cancel(r,k)

def lit_cursor(ok: Bool, +w: String, +s: String, +o: U32, +n: Nat, +len: Nat,
    cap: N.lt(len,L.pow2(32n)), valid: Laws.cursor_valid(len,P.Cur{s,o,n}), test: {String.starts_with(s,w) == ok : Bool}) ->
    Laws.cursor_result(String,len,P.lit.if(ok,w,s,o,n)):
  match ok:
    case False{}: Unit{}
    case True{}:
      (fuel,total) = valid
      +k = String.length(w)
      +tail = String.drop(s,k)
      +r = String.length(tail)
      +span = Equal.trans(Nat,Nat.add(k,r),String.length(s),n,prefix_length(w,s,test),fuel)
      %Equal.sym(Nat,Nat.sub(n,k),r,remaining_after(n,k,r,span)) :
        Laws.cursor_valid(len,P.Cur{tail,U32.add(o,U32.from_nat(k)),_})
      ({==},cursor_skip(o,k,r,len,cap,(%Equal.sym(Nat,Nat.add(k,r),n,span) : {Nat.add(U32.to_nat(o),_) == len : Nat}; total)))

def lit_valid(+w: String, c: P.Cur, +len: Nat, cap: N.lt(len,L.pow2(32n)), valid: Laws.cursor_valid(len,c)) ->
    Laws.cursor_result(String,len,P.lit(w,c)):
  match c:
    case P.Cur{+s,o,n}: lit_cursor(String.starts_with(s,w),w,s,o,n,len,cap,valid,{==})

def Laws.lit_preserves_cursor(text, c, len, cap, valid):
  lit_valid(text,c,len,cap,valid)

def cursor_next(+tail: String, +h: U32, +o: U32, +n: Nat, +len: Nat, cap: N.lt(len,L.pow2(32n)),
    valid: Laws.cursor_valid(len,P.Cur{SCon{Chr{h},tail},o,n})) ->
    Laws.cursor_valid(len,P.Cur{tail,U32.add(o,1),P.dec(n)}):
  (fuel,total) = valid
  satisfy_step(True{},h,tail,o,n,"",len,cap,fuel,total)

def take_cursor(~f: @+c: U32 -> Bool, t: String, ok: Bool, +h: U32, +o: U32, +n: Nat, acc: String, +len: Nat,
    +cap: N.lt(len,L.pow2(32n)), valid: Laws.cursor_valid(len,P.Cur{SCon{Chr{h},t},o,n})) ->
    Laws.cursor_result(String,len,P.take_while.go(~f,t,h,o,n,acc,ok)):
  match t ok:
    case SNil{} False{}: valid
    case SNil{} True{}: cursor_next(SNil{},h,o,n,len,cap,valid)
    case SCon{Chr{+c},+s} False{}: valid
    case SCon{Chr{+c},+s} True{}:
      take_cursor(~f,s,f(c),c,U32.add(o,1),P.dec(n),SCon{Chr{h},acc},len,cap,cursor_next(SCon{Chr{c},s},h,o,n,len,cap,valid))

def take_valid(~f: @+c: U32 -> Bool, c: P.Cur, +len: Nat, cap: N.lt(len,L.pow2(32n)), valid: Laws.cursor_valid(len,c)) ->
    Laws.cursor_result(String,len,P.take_while(~f,c)):
  match c:
    case P.Cur{s,o,n}:
      match s:
        case SNil{}: valid
        case SCon{Chr{+h},+t}: take_cursor(~f,t,f(h),h,o,n,"",len,cap,valid)

def Laws.take_while_preserves_cursor(accept, c, len, cap, valid):
  take_valid(~accept,c,len,cap,valid)

def fork_cursor(c: P.Cur, +len: Nat, valid: Laws.cursor_valid(len,c)) ->
    Laws.cursor_valid(len,c) & Laws.cursor_valid(len,c):
  match c:
    case P.Cur{s,o,n}:
      (+fuel,+total) = valid
      ((fuel,total),(fuel,total))

def bind_cursor(~A: Data, ~B: Data, ~k: A -> P.Cur -> P.Res<B>, ~len: Nat,
    ~safe: @a: A -> Laws.Preserves(B,len,k(a)), r: P.Res<A>, h: Laws.cursor_result(A,len,r)) ->
    Laws.cursor_result(B,len,P.bind.r(~A,~B,~k,r)):
  match r:
    case P.Ok{v,c}: safe(v,c,h)
    case P.Err{o,w}: Unit{}

def Laws.bind_preserves_cursor(A, B, p, k, len, valid_p, valid_k, c, h):
  bind_cursor(~A,~B,~k,~len,~valid_k,p(c),valid_p(c,h))

def alt_pick_cursor(-A: Data, c: Cmp, a: U32, x: String, b: U32, y: String, +len: Nat) ->
    Laws.cursor_result(A,len,P.alt.pick(A,c,a,x,b,y)):
  match c:
    case LT{}: Unit{}
    case EQ{}: Unit{}
    case GT{}: Unit{}

def alt_error_cursor(-A: Data, +a: U32, x: String, +len: Nat, r: P.Res<A>, h: Laws.cursor_result(A,len,r)) ->
    Laws.cursor_result(A,len,P.alt.e(A,a,x,r)):
  match r:
    case P.Ok{v,c}: h
    case P.Err{+p,y}: alt_pick_cursor(A,U32.cmp(a,p),a,x,p,y,len)

def alt_cursor(~A: Data, ~q: P.Cur -> P.Res<A>, ~len: Nat, ~safe: Laws.Preserves(A,len,q),
    +c: P.Cur, h: Laws.cursor_valid(len,c), r: P.Res<A>, k: Laws.cursor_result(A,len,r)) ->
    Laws.cursor_result(A,len,P.alt.r(~A,~q,c,r)):
  match r:
    case P.Ok{v,d}: k
    case P.Err{o,w}: alt_error_cursor(A,o,w,len,q(c),safe(c,h))

def alt_start(~A: Data, ~p: P.Cur -> P.Res<A>, ~q: P.Cur -> P.Res<A>, ~len: Nat,
    ~valid_p: Laws.Preserves(A,len,p), ~valid_q: Laws.Preserves(A,len,q), +c: P.Cur, duplicated: Laws.cursor_valid(len,c) & Laws.cursor_valid(len,c)) ->
    Laws.cursor_result(A,len,P.alt(~A,~p,~q,c)):
  (h,k) = duplicated
  alt_cursor(~A,~q,~len,~valid_q,c,k,p(c),valid_p(c,h))

def Laws.alt_preserves_cursor(A, p, q, len, valid_p, valid_q, c, h):
  alt_start(~A,~p,~q,~len,~valid_p,~valid_q,c,fork_cursor(c,len,h))

def seq_suffix_cursor(-A: Data, -B: Data, a: A, +len: Nat, r: P.Res<B>, h: Laws.cursor_result(B,len,r)) ->
    Laws.cursor_result(P.Both(A,B),len,P.seq.b(A,B,a,r)):
  match r:
    case P.Ok{v,c}: h
    case P.Err{o,w}: Unit{}

def seq_prefix_cursor(~A: Data, ~B: Data, ~q: P.Cur -> P.Res<B>, ~len: Nat, ~safe: Laws.Preserves(B,len,q),
    r: P.Res<A>, h: Laws.cursor_result(A,len,r)) ->
    Laws.cursor_result(P.Both(A,B),len,P.seq.a(~A,~B,~q,r)):
  match r:
    case P.Ok{v,+c}: seq_suffix_cursor(A,B,v,len,q(c),safe(c,h))
    case P.Err{o,w}: Unit{}

def Laws.seq_preserves_cursor(A, B, p, q, len, valid_p, valid_q, c, h):
  seq_prefix_cursor(~A,~B,~q,~len,~valid_q,p(c),valid_p(c,h))

def kept_cursor(-A: Data, ok: Bool, a: A, c: P.Cur, o: U32, +len: Nat, h: Laws.cursor_valid(len,c)) ->
    Laws.cursor_result(A,len,P.progress.if(A,ok,a,c,o)):
  match ok:
    case True{}: h
    case False{}: Unit{}

def progress_cursor(-A: Data, +o: U32, +len: Nat, r: P.Res<A>, h: Laws.cursor_result(A,len,r)) ->
    Laws.cursor_result(A,len,P.progress(A,o,r)):
  match r:
    case P.Ok{v,P.Cur{s,+d,n}}:
      kept_cursor(A,U32.is_lt(o,d),v,P.Cur{s,d,n},d,len,h)
    case P.Err{o1,w}: Unit{}

def many_cursor(~A: Data, ~p: P.Cur -> P.Res<A>, ~len: Nat, ~safe: Laws.Preserves(A,len,p),
    fuel: Nat, +c: P.Cur, acc: List<&2,A>, valid: Laws.cursor_valid(len,c), r: P.Res<A>, h: Laws.cursor_result(A,len,r)) ->
    Laws.cursor_result(List<&2,A>,len,P.many.go(~A,~p,fuel,c,acc,r)):
  match fuel:
    case 0n: valid
    case 1n+k:
      match r:
        case P.Err{o,w}: valid
        case P.Ok{v,P.Cur{+s,+off,+n}}:
          (+hn,+ht) = h
          +d : P.Cur = P.Cur{s,off,n}
          many_cursor(~A,~p,~len,~safe,k,d,v <> acc,(hn,ht),P.progress(A,off,p(d)),progress_cursor(A,off,len,p(d),safe(d,(hn,ht))))

def many_start(~A: Data, ~p: P.Cur -> P.Res<A>, ~len: Nat, ~safe: Laws.Preserves(A,len,p), +c: P.Cur,
    h: Laws.cursor_valid(len,c) & Laws.cursor_valid(len,c)) ->
    Laws.cursor_result(List<&2,A>,len,P.many(~A,~p,c)):
  (valid,input) = h
  many_cursor(~A,~p,~len,~safe,P.fuel(c),c,Nil{},valid,P.progress(A,P.off(c),p(c)),progress_cursor(A,P.off(c),len,p(c),safe(c,input)))

def Laws.many_preserves_cursor(A, p, len, valid_p, c, h):
  many_start(~A,~p,~len,~valid_p,c,fork_cursor(c,len,h))

def rec_cursor(~A: Data, ~F: Data, ~open: P.Cur -> P.Res<P.Step<A,F>>, ~next: F -> A -> P.Cur -> P.Res<P.Step<A,F>>,
    ~len: Nat, ~valid_open: Laws.Preserves(P.Step<A,F>,len,open),
    ~valid_next: @f: F -> @a: A -> Laws.Preserves(P.Step<A,F>,len,next(f,a)),
    fuel: Nat, r: P.Res<P.Step<A,F>>, stack: List<&2,F>, h: Laws.cursor_result(P.Step<A,F>,len,r)) ->
    Laws.cursor_result(A,len,P.rec.go(~A,~F,~open,~next,fuel,r,stack)):
  match fuel:
    case 0n: Unit{}
    case 1n+k:
      match r:
        case P.Err{o,w}: Unit{}
        case P.Ok{P.Open{f},+c}:
          rec_cursor(~A,~F,~open,~next,~len,~valid_open,~valid_next,k,P.progress(P.Step<A,F>,P.off(c),open(c)),f <> stack,
            progress_cursor(P.Step<A,F>,P.off(c),len,open(c),valid_open(c,h)))
        case P.Ok{P.Leaf{+v},+c}:
          match stack:
            case Nil{}: h
            case +f <> rest:
              rec_cursor(~A,~F,~open,~next,~len,~valid_open,~valid_next,k,P.progress(P.Step<A,F>,P.off(c),next(f,v,c)),rest,
                progress_cursor(P.Step<A,F>,P.off(c),len,next(f,v,c),valid_next(f,v,c,h)))

def Laws.rec_preserves_cursor(A, F, open, next, len, valid_open, valid_next, c, h):
  rec_cursor(~A,~F,~open,~next,~len,~valid_open,~valid_next,1n+P.fuel(c),P.progress(P.Step<A,F>,P.off(c),open(c)),Nil{},
    progress_cursor(P.Step<A,F>,P.off(c),len,open(c),valid_open(c,h)))

def Laws.satisfy_ok():
  {==}

def Laws.satisfy_err():
  {==}

def Laws.lit_ok():
  {==}

def Laws.lit_err():
  {==}

def Laws.take_while_run():
  {==}

def Laws.take_while_all():
  {==}

def Laws.take_while_none():
  {==}

def Laws.map_ok():
  {==}

def Laws.map_err():
  {==}

def Laws.bind_ok():
  {==}

def Laws.bind_err():
  {==}

def Laws.seq_ok():
  {==}

def Laws.seq_err_second():
  {==}

def Laws.left_ok():
  {==}

def Laws.right_ok():
  {==}

def Laws.alt_first():
  {==}

def Laws.alt_second():
  {==}

def Laws.alt_err_join():
  {==}

def Laws.alt_err_further():
  {==}

def Laws.opt_some():
  {==}

def Laws.opt_none():
  {==}

def Laws.many_run():
  {==}

def Laws.many_zero():
  {==}

def Laws.many1_run():
  {==}

def Laws.many1_err():
  {==}

def Laws.text_ok():
  {==}

def Laws.sep_by1_run():
  {==}

def Laws.sep_by1_trailing():
  {==}

def Laws.sep_by_zero():
  {==}

def Laws.run_ok():
  {==}

def Laws.run_extra():
  {==}

def Laws.rec_error_offset():
  {==}

def Laws.rec_unclosed_offset():
  {==}

def Laws.parse_null():
  {==}

def Laws.parse_true():
  {==}

def Laws.parse_false():
  {==}

def Laws.parse_empty_arr():
  {==}

def Laws.parse_empty_obj():
  {==}

def Laws.trailing_junk():
  {==}

def Laws.parse_nested():
  {==}

def Laws.parse_ws():
  {==}

def Laws.parse_deep():
  {==}

def Laws.dup_key_last():
  {==}

def Laws.num_neg_frac_exp():
  {==}

def Laws.num_neg_zero():
  {==}

def Laws.num_big_exp():
  {==}

def Laws.num_leading_zero_rejects():
  {==}

def Laws.num_bare_minus_rejects():
  {==}

def Laws.num_dot_end_rejects():
  {==}

def Laws.num_dot_start_rejects():
  {==}

def Laws.num_exp_end_rejects():
  {==}

def Laws.num_plus_rejects():
  {==}

def Laws.str_escapes():
  {==}

def Laws.str_unicode_pair():
  {==}

def Laws.str_lone_surrogate():
  {==}

def Laws.str_raw_control_rejects():
  {==}

def Laws.str_bad_escape_rejects():
  {==}

def Laws.str_unterminated_rejects():
  {==}

def Laws.arr_trailing_comma_rejects():
  {==}

def Laws.arr_missing_comma_rejects():
  {==}

def Laws.obj_missing_colon_rejects():
  {==}

def Laws.obj_trailing_comma_rejects():
  {==}

def Laws.obj_number_key_rejects():
  {==}

def Laws.unclosed_rejects():
  {==}

def Laws.empty_rejects():
  {==}

def Laws.roundtrip():
  {==}
