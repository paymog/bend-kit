import Base
import ./protobuf.bend as P

# Numerical group bound over the actual returned (affine) field list.
def within(depth: Nat, fs: List<&1, P.Field>) -> Type:
  match depth fs:
    case _ Nil{}:
      Unit
    case 0n Con{P.Field{n, P.Group{inside}}, tail}:
      Empty & within(0n, tail)
    case 0n Con{P.Field{n, v}, tail}:
      Unit & within(0n, tail)
    case 1n+ +p Con{P.Field{n, P.Group{inside}}, tail}:
      within(p, inside) & within(1n+p, tail)
    case 1n+ +p Con{P.Field{n, v}, tail}:
      Unit & within(1n+p, tail)

def value(f: P.Field) -> P.Value:
  P.Field{n, v} = f
  v

def within_value(v: P.Value, depth: Nat) -> Type:
  match v depth:
    case P.Group{inside} 0n:
      Empty
    case P.Group{inside} 1n+p:
      within(p, inside)
    case _ _:
      Unit

def cons(depth: Nat, f: P.Field, -fs: List<&1, P.Field>, h: within_value(value(f), depth), rest: within(depth, fs)) ->
    within(depth, Con{f, fs}):
  match depth f:
    case 0n P.Field{n, P.Group{inside}}:
      (h, rest)
    case 1n+p P.Field{n, P.Group{inside}}:
      (h, rest)
    case 0n P.Field{n, P.Varint{w}}:
      (Unit{}, rest)
    case 0n P.Field{n, P.Fixed32{w}}:
      (Unit{}, rest)
    case 0n P.Field{n, P.Fixed64{w}}:
      (Unit{}, rest)
    case 0n P.Field{n, P.Blob{b}}:
      (Unit{}, rest)
    case 1n+p P.Field{n, P.Varint{w}}:
      (Unit{}, rest)
    case 1n+p P.Field{n, P.Fixed32{w}}:
      (Unit{}, rest)
    case 1n+p P.Field{n, P.Fixed64{w}}:
      (Unit{}, rest)
    case 1n+p P.Field{n, P.Blob{b}}:
      (Unit{}, rest)

def transfer(depth: Nat, f: P.Field, -fs: List<&1, P.Field>, -acc: List<&1, P.Field>, h: within(depth, Con{f, fs}), fit: within(depth, acc)) ->
    within(depth, fs) & within(depth, Con{f, acc}):
  match depth f:
    case 0n P.Field{n, P.Group{inside}}:
      (head, rest) = h
      (rest, (head, fit))
    case 1n+p P.Field{n, P.Group{inside}}:
      (head, rest) = h
      (rest, (head, fit))
    case 0n P.Field{n, P.Varint{w}}:
      (head, rest) = h
      (rest, (head, fit))
    case 0n P.Field{n, P.Fixed32{w}}:
      (head, rest) = h
      (rest, (head, fit))
    case 0n P.Field{n, P.Fixed64{w}}:
      (head, rest) = h
      (rest, (head, fit))
    case 0n P.Field{n, P.Blob{b}}:
      (head, rest) = h
      (rest, (head, fit))
    case 1n+p P.Field{n, P.Varint{w}}:
      (head, rest) = h
      (rest, (head, fit))
    case 1n+p P.Field{n, P.Fixed32{w}}:
      (head, rest) = h
      (rest, (head, fit))
    case 1n+p P.Field{n, P.Fixed64{w}}:
      (head, rest) = h
      (rest, (head, fit))
    case 1n+p P.Field{n, P.Blob{b}}:
      (head, rest) = h
      (rest, (head, fit))

def prepend_go(+depth: Nat, -f: P.Field, -tail: List<&1, P.Field>, -acc: List<&1, P.Field>,
    h: within(depth, tail) & within(depth, Con{f, acc}),
    rec: @-xs: List<&1, P.Field> -> within(depth, tail) -> within(depth, xs) ->
      within(depth, List.reverse.go(&1, P.Field, tail, xs))) ->
    within(depth, List.reverse.go(&1, P.Field, tail, Con{f, acc})):
  (rest, shifted) = h
  rec(Con{f, acc}, rest, shifted)

def reversed(fs: List<&1, P.Field>, +depth: Nat, -acc: List<&1, P.Field>, h: within(depth, fs), fit: within(depth, acc)) ->
    within(depth, List.reverse.go(&1, P.Field, fs, acc)):
  match fs:
    case Nil{}:
      fit
    case Con{f, t}:
      prepend_go(depth, f, t, acc, transfer(depth, f, t, acc, h, fit), xs => rest => sane => reversed(t, depth, xs, rest, sane))
