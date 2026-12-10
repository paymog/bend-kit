import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import ./deque.bend as D
import ./LAWS.bend as L

def app(-A: Data, xs: List<&2, A>, ys: List<&2, A>) -> List<&2, A>:
  List.append(&2, A, xs, ys)

def rev(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  List.reverse(&2, A, xs)

def rg(-A: Data, xs: List<&2, A>, acc: List<&2, A>) -> List<&2, A>:
  List.reverse.go(&2, A, xs, acc)

def len(-A: Data, xs: List<&2, A>) -> Nat:
  List.length(&2, A, xs)

def rev_go_app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +a: List<&2, A>) ->
    {rg(A, app(A, xs, ys), a) == rg(A, ys, rg(A, xs, a)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      rev_go_app(A, t, ys, Con{x, a})

def rev_app(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>) -> {rev(A, app(A, xs, ys)) == app(A, rev(A, ys), rev(A, xs)) : List<&2, A>}:
  %Equal.sym(List<&2, A>, app(A, rev(A, ys), rev(A, xs)), rg(A, ys, rev(A, xs)), D.Deque.lemma.reverse_go(A, ys, rev(A, xs))) :
    {rev(A, app(A, xs, ys)) == _ : List<&2, A>}
  rev_go_app(A, xs, ys, Nil{})

def rev_cons(-A: Data, x: A, xs: List<&2, A>) -> {rev(A, Con{x, xs}) == app(A, rev(A, xs), [x]) : List<&2, A>}:
  Equal.sym(List<&2, A>, app(A, rev(A, xs), [x]), rev(A, Con{x, xs}), D.Deque.lemma.reverse_go(A, xs, [x]))

def rev_rev(-A: Data, xs: List<&2, A>) -> {rev(A, rev(A, xs)) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(List<&2, A>, rev(A, Con{x, t}), app(A, rev(A, t), [x]), rev_cons(A, x, t)) : {rev(A, _) == Con{x, t} : List<&2, A>}
      %Equal.sym(List<&2, A>, rev(A, app(A, rev(A, t), [x])), Con{x, rev(A, rev(A, t))}, rev_app(A, rev(A, t), [x])) : {_ == Con{x, t} : List<&2, A>}
      Equal.cong(List<&2, A>, List<&2, A>, a => Con{x, a}, rev(A, rev(A, t)), t, rev_rev(A, t))

def len_rg(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) -> {len(A, rg(A, xs, acc)) == Nat.add(len(A, xs), len(A, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +t}:
      Equal.trans(Nat, len(A, rg(A, t, Con{x, acc})), Nat.add(len(A, t), 1n+len(A, acc)), 1n+Nat.add(len(A, t), len(A, acc)),
        len_rg(A, t, Con{x, acc}), N.add_succ(len(A, t), len(A, acc)))

def len_rev(-A: Data, +xs: List<&2, A>) -> {len(A, rev(A, xs)) == len(A, xs) : Nat}:
  %N.add_zero(len(A, xs)) : {len(A, rev(A, xs)) == _ : Nat}
  len_rg(A, xs, Nil{})

def counted(-A: Data, xs: List<&2, A>) -> {D.Deque.count(&2, A, xs) == (xs, len(A, xs)) : List<&2, A> & Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, A> & Nat, List<&2, A> & Nat, p => D.Deque.count.put(&2, A, x, p), D.Deque.count(&2, A, t), (t, len(A, t)), counted(A, t))

def half_le(n: Nat) -> N.le(D.Deque.half(n), n):
  match n:
    case 0n:
      {==}
    case 1n+0n:
      {==}
    case 1n+1n+ +p:
      N.le_trans(D.Deque.half(p), p, 1n+p, half_le(p), N.le_succ(p))

def half_succ_lt(n: Nat) -> N.lt(D.Deque.half(1n+n), 1n+n):
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      N.lt_of_le_of_lt(D.Deque.half(p), p, 1n+p, half_le(p), N.lt_succ_self(p))

type SplitEvidence<-Join: Data, -NonEmpty: Data> is Data:
  SplitEvidence{join: Join, remainder: NonEmpty}

def SplitOK(-A: Data, +all: List<&2, A>, part: List<&2, A> & List<&2, A>) -> Data:
  (stay, move) = part
  SplitEvidence<{app(A, stay, move) == all : List<&2, A>}, N.lt(0n, len(A, move))>

def split_cons(-A: Data, +x: A, +all: List<&2, A>, part: List<&2, A> & List<&2, A>, e: SplitOK(A, all, part)) ->
    SplitOK(A, Con{x, all}, D.Deque.split.put(&2, A, x, part)):
  (stay, move) = part
  SplitEvidence{join, remain} = e
  +stay = stay
  +move = move
  SplitEvidence{Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, app(A, stay, move), all, join), remain}

def split_ok(-A: Data, n: Nat, xs: List<&2, A>, e: N.lt(n, len(A, xs))) ->
    SplitOK(A, xs, D.Deque.split(&2, A, n, xs)):
  match n xs:
    case 0n _:
      SplitEvidence{{==}, e}
    case 1n+p Nil{}:
      Empty.absurd(SplitOK(A, Nil{}, (Nil{}, Nil{})), B.false_ne_true()(e))
    case 1n+ +p Con{+x, +t}:
      split_cons(A, x, t, D.Deque.split(&2, A, p, t), split_ok(A, p, t, e))

def front_go(-A: Data, xs: List<&2, A>, +b: List<&2, A>, nonempty: N.lt(0n, len(A, xs))) ->
    L.deque_front(A, app(A, xs, rev(A, b)), D.Deque.pop_front.go(&2, A, xs, b)):
  match xs:
    case Nil{}:
      Empty.absurd({rev(A, b) == Nil{} : List<&2, A>}, B.false_ne_true()(nonempty))
    case Con{x, t}:
      {==}

def back_app(-A: Data, +x: A, +f: List<&2, A>, +b: List<&2, A>) ->
    {app(A, f, rev(A, Con{x, b})) == app(A, app(A, f, rev(A, b)), [x]) : List<&2, A>}:
  D.Deque.to_list.push_back(A, x, D.Deq{f, b})

def back_go(-A: Data, xs: List<&2, A>, +f: List<&2, A>, nonempty: N.lt(0n, len(A, xs))) ->
    L.deque_back(A, app(A, f, rev(A, xs)), D.Deque.pop_back.go(&2, A, xs, f)):
  match xs:
    case Nil{}:
      Empty.absurd({app(A, f, Nil{}) == Nil{} : List<&2, A>}, B.false_ne_true()(nonempty))
    case Con{x, t}:
      back_app(A, x, f, t)

def rev_positive(-A: Data, +xs: List<&2, A>, p: N.lt(0n, len(A, xs))) -> N.lt(0n, len(A, rev(A, xs))):
  %Equal.sym(Nat, len(A, rev(A, xs)), len(A, xs), len_rev(A, xs)) : N.lt(0n, _)
  p

def front_refill(-A: Data, +xs: List<&2, A>, split: List<&2, A> & List<&2, A>, e: SplitOK(A, xs, split)) ->
    L.deque_front(A, rev(A, xs), D.Deque.pop_front.halves(&2, A, split)):
  (stay, move) = split
  SplitEvidence{joined, remain} = e
  +stay = stay
  +move = move
  %joined : L.deque_front(A, rev(A, _), D.Deque.pop_front.go(&2, A, rev(A, move), stay))
  %Equal.sym(List<&2, A>, rev(A, app(A, stay, move)), app(A, rev(A, move), rev(A, stay)), rev_app(A, stay, move)) :
    L.deque_front(A, _, D.Deque.pop_front.go(&2, A, rev(A, move), stay))
  front_go(A, rev(A, move), stay, rev_positive(A, move, remain))

def back_refill(-A: Data, +xs: List<&2, A>, split: List<&2, A> & List<&2, A>, e: SplitOK(A, xs, split)) ->
    L.deque_back(A, app(A, xs, Nil{}), D.Deque.pop_back.halves(&2, A, split)):
  (stay, move) = split
  SplitEvidence{joined, remain} = e
  +stay = stay
  +move = move
  %Equal.sym(List<&2, A>, app(A, xs, Nil{}), xs, D.Deque.lemma.append_nil(A, xs)) : L.deque_back(A, _, D.Deque.pop_back.go(&2, A, rev(A, move), stay))
  %joined : L.deque_back(A, _, D.Deque.pop_back.go(&2, A, rev(A, move), stay))
  %rev_rev(A, move) : L.deque_back(A, app(A, stay, _), D.Deque.pop_back.go(&2, A, rev(A, move), stay))
  back_go(A, rev(A, move), stay, rev_positive(A, move, remain))

def L.deque_pop_front_model(A, d):
  match d:
    case D.Deq{Con{x, f}, b}:
      {==}
    case D.Deq{Nil{}, Nil{}}:
      {==}
    case D.Deq{Nil{}, Con{+x, +t}}:
      +xs: List<&2, A> = Con{x, t}
      +n = len(A, xs)
      %Equal.sym(List<&2, A> & Nat, D.Deque.count(&2, A, xs), (xs, n), counted(A, xs)) : L.deque_front(A, rev(A, xs), D.Deque.pop_front.refill(&2, A, _))
      front_refill(A, xs, D.Deque.split(&2, A, D.Deque.half(n), xs), split_ok(A, D.Deque.half(n), xs, half_succ_lt(len(A, t))))

def L.deque_pop_back_model(A, d):
  match d:
    case D.Deq{f, Con{x, b}}:
      back_app(A, x, f, b)
    case D.Deq{Nil{}, Nil{}}:
      {==}
    case D.Deq{Con{+x, +t}, Nil{}}:
      +xs: List<&2, A> = Con{x, t}
      +n = len(A, xs)
      %Equal.sym(List<&2, A> & Nat, D.Deque.count(&2, A, xs), (xs, n), counted(A, xs)) : L.deque_back(A, app(A, xs, Nil{}), D.Deque.pop_back.refill(&2, A, _))
      back_refill(A, xs, D.Deque.split(&2, A, D.Deque.half(n), xs), split_ok(A, D.Deque.half(n), xs, half_succ_lt(len(A, t))))
