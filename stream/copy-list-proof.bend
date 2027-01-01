import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./copy-model.bend as Model

def size_cat(xs: Model.Octets(), +ys: Model.Octets()) -> {Model.size(Model.cat(xs, ys)) == Nat.add(Model.size(xs), Model.size(ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{b, +more}:
      %size_cat(more, ys) : {1n+Model.size(Model.cat(more, ys)) == 1n+_ : Nat}
      {==}

def take_nil(n: Nat) -> {Model.take(Nil{}, n) == Nil{} : Model.Octets()}:
  match n:
    case 0n: {==}
    case 1n+p: {==}

def split_at(n: Nat, xs: Model.Octets()) -> {Model.cat(Model.take(xs, n), Model.drop(xs, n)) == xs : Model.Octets()}:
  match n:
    case 0n:
      match xs:
        case Nil{}: {==}
        case Con{b, rest}: {==}
    case 1n+ +p:
      match xs:
        case Nil{}: {==}
        case Con{+b, +more}:
          %split_at(p, more) : {Con{b, Model.cat(Model.take(more, p), Model.drop(more, p))} == Con{b, _} : Model.Octets()}
          {==}

def take_bound(n: Nat, xs: Model.Octets()) -> N.le(Model.size(Model.take(xs, n)), n):
  match n:
    case 0n:
      match xs:
        case Nil{}: {==}
        case Con{b, more}: {==}
    case 1n+p:
      match xs:
        case Nil{}: {==}
        case Con{b, more}: take_bound(p, more)

def size_front(+n: Nat, +xs: Model.Octets()) -> {Model.size(xs) == Nat.add(Model.size(Model.take(xs, n)), Model.size(Model.drop(xs, n))) : Nat}:
  +e = split_at(n, xs)
  %e : {Model.size(_) == Nat.add(Model.size(Model.take(xs, n)), Model.size(Model.drop(xs, n))) : Nat}
  size_cat(Model.take(xs, n), Model.drop(xs, n))

def take_prefix(xs: Model.Octets(), +ys: Model.Octets(), +n: Nat) ->
    {Model.take(Model.cat(xs, ys), Nat.add(Model.size(xs), n)) == Model.cat(xs, Model.take(ys, n)) : Model.Octets()}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}:
      %take_prefix(t, ys, n) : {Con{h, Model.take(Model.cat(t, ys), Nat.add(Model.size(t), n))} == Con{h, _} : Model.Octets()}
      {==}

def positivity(n: Nat, xs: Model.Octets(), hn: N.lt(0n, n), hs: N.lt(0n, Model.size(xs))) -> N.lt(0n, Model.size(Model.take(xs, n))):
  match n xs:
    case 0n _:
      Empty.absurd(N.lt(0n, Model.size(Model.take(xs, 0n))), N.lt_irrefl(0n)(hn))
    case 1n+p Nil{}:
      Empty.absurd(N.lt(0n, 0n), N.lt_irrefl(0n)(hs))
    case 1n+p Con{b, t}: {==}

def take_zero(xs: Model.Octets()) -> {Model.take(xs, 0n) == Nil{} : Model.Octets()}:
  match xs:
    case Nil{}: {==}
    case Con{b, more}: {==}
