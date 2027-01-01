import Base
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import bend-mathlib@0.8.0.0/nat.bend as MNat

type Fixed is Data:
  Left{n: Nat, rev: String}
  Full{rev: String, rest: String}

def feed(+s: String, n: Nat, +rev: String) -> Fixed:
  match s n:
    case SNil{} 0n:
      Full{rev, ""}
    case SNil{} 1n+k:
      Left{1n+k, rev}
    case SCon{c, t} 0n:
      Full{rev, SCon{c, t}}
    case SCon{c, t} 1n+k:
      feed(t, k, SCon{c, rev})

def extend(+s: String, f: Fixed) -> Fixed:
  match f:
    case Left{n, rev}:
      feed(s, n, rev)
    case Full{rev, rest}:
      Full{rev, rest ++ s}

def full_zero(+s: String, -rev: String) -> {feed(s, 0n, rev) == Full{rev, s} : Fixed}:
  match s:
    case SNil{}:
      {==}
    case SCon{c, t}:
      {==}

def split(+prefix: String, +suffix: String, +n: Nat, -rev: String) ->
    {feed(prefix ++ suffix, n, rev) == extend(suffix, feed(prefix, n, rev)) : Fixed}:
  match prefix n:
    case SNil{} 0n:
      full_zero(suffix, rev)
    case SNil{} 1n+k:
      {==}
    case SCon{c, t} 0n:
      {==}
    case SCon{c, t} 1n+k:
      split(t, suffix, k, SCon{c, rev})

def short(+s: String, +n: Nat, -rev: String, h: MNat.lt(String.length(s), n)) ->
    {feed(s, n, rev) == Left{Nat.sub(n, String.length(s)), String.reverse.go(s, rev)} : Fixed}:
  match s n:
    case SNil{} 0n:
      Empty.absurd({Full{rev, ""} == Left{0n, rev} : Fixed}, MNat.lt_zero(0n)(h))
    case SNil{} 1n+k:
      %Equal.sym(Nat, Nat.sub(1n+k, 0n), 1n+k, MNat.sub_zero(1n+k)) : {Left{1n+k, rev} == Left{_, rev} : Fixed}
      {==}
    case SCon{c, t} 0n:
      Empty.absurd({feed(SCon{c, t}, 0n, rev) == Left{Nat.sub(0n, String.length(SCon{c, t})), String.reverse.go(SCon{c, t}, rev)} : Fixed},
        MNat.lt_zero(String.length(SCon{c, t}))(h))
    case SCon{c, t} 1n+k:
      short(t, k, SCon{c, rev}, h)

def enough(+s: String, +n: Nat, -rev: String, h: MNat.le(n, String.length(s))) ->
    {feed(s, n, rev) == Full{String.reverse.go(Model.take_s(n, s), rev), Lane.drop_s(n, s)} : Fixed}:
  match s n:
    case SNil{} 0n:
      {==}
    case SNil{} 1n+k:
      Empty.absurd({feed(s, n, rev) == Full{String.reverse.go(Model.take_s(n, s), rev), Lane.drop_s(n, s)} : Fixed},
        MNat.lt_irrefl(0n)(MNat.lt_of_lt_of_le(0n, 1n+k, 0n, MNat.lt_succ_of_le(0n, k, MNat.zero_le(k)), h)))
    case SCon{c, t} 0n:
      {==}
    case SCon{c, t} 1n+k:
      enough(t, k, SCon{c, rev}, h)

def size(f: Fixed) -> Nat:
  match f:
    case Left{n, rev}:
      String.length(rev)
    case Full{rev, rest}:
      String.length(rev)

def cost(+s: String, +n: Nat, +rev: String) ->
    MNat.le(size(feed(s, n, rev)), Nat.add(String.length(s), String.length(rev))):
  match s n:
    case SNil{} 0n:
      MNat.le_refl(String.length(rev))
    case SNil{} 1n+k:
      MNat.le_refl(String.length(rev))
    case SCon{c, t} 0n:
      MNat.le_add_left(String.length(rev), 1n+String.length(t))
    case SCon{c, t} 1n+k:
      %MNat.add_succ(String.length(t), String.length(rev)) :
        MNat.le(size(feed(t, k, SCon{c, rev})), _)
      cost(t, k, SCon{c, rev})
