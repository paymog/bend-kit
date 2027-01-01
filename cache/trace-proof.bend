import Base
import ./cache.bend as C
import ./LAWS.bend as Laws
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def tickets(+f: Nat, count: Nat) -> List<&2, Nat>:
  match count:
    case 0n: Nil{}
    case 1n++p: Nat.add(f, p) <> tickets(f, p)

def guard(+f: Nat, +n: Nat, +g: Nat) -> Bool:
  Bool.and(Nat.is_le(f, g), Nat.is_lt(g, n))

def empty_interval(+f: Nat, +g: Nat) -> {guard(f, f, g) == False{} : Bool}:
  match f g:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+a 1n+b: empty_interval(a, b)

def no_tickets(+f: Nat, +g: Nat) -> {guard(f, Nat.add(f, 0n), g) == False{} : Bool}:
  %Equal.sym(Nat, Nat.add(f, 0n), f, N.add_zero(f)) : {guard(f, _, g) == False{} : Bool}
  empty_interval(f, g)

def lower_if_unequal(+g: Nat, +top: Nat, h: {Nat.is_eq(g, top) == False{} : Bool}) ->
  {Nat.is_lt(g, 1n+top) == Nat.is_lt(g, top) : Bool}:
  match g top:
    case 0n 0n: Empty.absurd({True{} == False{} : Bool}, P.ft(Equal.sym(Bool, True{}, False{}, h)))
    case 0n 1n+_: {==}
    case 1n+a 0n: N.not_lt_of_le(0n, a, N.zero_le(a))
    case 1n+a 1n+b: lower_if_unequal(a, b, h)

def top_guard(+f: Nat, +p: Nat) -> {guard(f, Nat.add(f, 1n+p), Nat.add(f, p)) == True{} : Bool}:
  +top = Nat.add(f, p)
  %Equal.sym(Nat, Nat.add(f, 1n+p), 1n+top, N.add_succ(f, p)) : {guard(f, _, top) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(f, top), True{}, N.le_add_right(f, p)) : {Bool.and(_, Nat.is_lt(top, 1n+top)) == True{} : Bool}
  N.lt_succ_self(top)

def Taken(+eligible: Bool, +next: Nat, +g: Nat, out: Maybe<&2, List<&2, Nat>>) -> Type:
  match eligible:
    case False{}: {out == None{} : Maybe<&2, List<&2, Nat>>}
    case True{}: &span: Nat -> {out == Some{tickets(1n+g, span)} : Maybe<&2, List<&2, Nat>>} &
      {next == Nat.add(1n+g, span) : Nat}

def prepend(+top: Nat, xs: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Nat>>:
  Maybe.map(&2, List<&2, Nat>, List<&2, Nat>, t => top <> t, xs)

def prepend_taken(ok: Bool, +f: Nat, +p: Nat, +g: Nat, +xs: Maybe<&2, List<&2, Nat>>,
  h: Taken(ok, Nat.add(f, p), g, xs)) -> Taken(ok, Nat.add(f, 1n+p), g, prepend(Nat.add(f, p), xs)):
  match ok:
    case False{}:
      +top = Nat.add(f, p)
      Equal.cong(Maybe<&2, List<&2, Nat>>, Maybe<&2, List<&2, Nat>>, t => prepend(top, t), xs, None{}, h)
    case True{}:
      match h:
        case Tuple{+span, Tuple{eq, size}}:
          +top = Nat.add(f, p)
          +rhs = Nat.add(1n+g, span)
          +pending : Maybe<&2, List<&2, Nat>> = Some{tickets(1n+g, span)}
          +width : {top == rhs : Nat} = size
          +more : {prepend(top, pending) == Some{tickets(1n+g, 1n+span)} : Maybe<&2, List<&2, Nat>>} =
            (%Equal.sym(Nat, top, rhs, width) : {prepend(_, pending) == Some{tickets(1n+g, 1n+span)} : Maybe<&2, List<&2, Nat>>}; {==})
          +out = Equal.trans(Maybe<&2, List<&2, Nat>>, prepend(top, xs), prepend(top, pending), Some{tickets(1n+g, 1n+span)},
            Equal.cong(Maybe<&2, List<&2, Nat>>, Maybe<&2, List<&2, Nat>>, t => prepend(top, t), xs, pending, eq), more)
          +en = Equal.trans(Nat, Nat.add(f, 1n+p), 1n+top, Nat.add(1n+g, 1n+span), N.add_succ(f, p),
            Equal.trans(Nat, 1n+top, 1n+rhs, Nat.add(1n+g, 1n+span), Equal.cong(Nat, Nat, x => 1n+x, top, rhs, width),
              N.add_succ_sym(1n+g, span)))
          (1n+span, (out, en))

def top_taken(+f: Nat, +p: Nat, +g: Nat, e: {g == Nat.add(f, p) : Nat}) ->
  Taken(guard(f, Nat.add(f, 1n+p), g), Nat.add(f, 1n+p), g, Some{Nil{}}):
  +top = Nat.add(f, p)
  %Equal.sym(Nat, g, top, e) : Taken(guard(f, Nat.add(f, 1n+p), _), Nat.add(f, 1n+p), _, Some{Nil{}})
  %Equal.sym(Bool, guard(f, Nat.add(f, 1n+p), top), True{}, top_guard(f, p)) : Taken(_, Nat.add(f, 1n+p), top, Some{Nil{}})
  (0n, ({==}, Equal.trans(Nat, Nat.add(f, 1n+p), 1n+top, Nat.add(1n+top, 0n), N.add_succ(f, p), N.add_zero_sym(1n+top))))

def old_guard(+f: Nat, +p: Nat, +g: Nat, e: {Nat.is_eq(g, Nat.add(f, p)) == False{} : Bool}) ->
  {guard(f, Nat.add(f, 1n+p), g) == guard(f, Nat.add(f, p), g) : Bool}:
  +top = Nat.add(f, p)
  %Equal.sym(Nat, Nat.add(f, 1n+p), 1n+top, N.add_succ(f, p)) : {guard(f, _, g) == guard(f, top, g) : Bool}
  Equal.cong(Bool, Bool, x => Bool.and(Nat.is_le(f, g), x), Nat.is_lt(g, 1n+top), Nat.is_lt(g, top), lower_if_unequal(g, top, e))

def take_case(same: Bool, +f: Nat, +p: Nat, +g: Nat, +xs: Maybe<&2, List<&2, Nat>>,
  e: {Nat.is_eq(g, Nat.add(f, p)) == same : Bool}, h: Taken(guard(f, Nat.add(f, p), g), Nat.add(f, p), g, xs)) ->
  Taken(guard(f, Nat.add(f, 1n+p), g), Nat.add(f, 1n+p), g,
    Bool.pick(Maybe<&2, List<&2, Nat>>, same, Some{Nil{}}, prepend(Nat.add(f, p), xs))):
  match same:
    case True{}: top_taken(f, p, g, N.eq_of_is_eq(g, Nat.add(f, p), e))
    case False{}:
      %Equal.sym(Bool, guard(f, Nat.add(f, 1n+p), g), guard(f, Nat.add(f, p), g), old_guard(f, p, g, e)) :
        Taken(_, Nat.add(f, 1n+p), g, prepend(Nat.add(f, p), xs))
      prepend_taken(guard(f, Nat.add(f, p), g), f, p, g, xs, h)

def take_model(+count: Nat, +f: Nat, +g: Nat) ->
  Taken(guard(f, Nat.add(f, count), g), Nat.add(f, count), g, Laws.keep_newer(g, tickets(f, count))):
  match count:
    case 0n:
      %Equal.sym(Bool, guard(f, Nat.add(f, 0n), g), False{}, no_tickets(f, g)) : Taken(_, Nat.add(f, 0n), g, None{})
      {==}
    case 1n++p:
      take_case(Nat.is_eq(g, Nat.add(f, p)), f, p, g, Laws.keep_newer(g, tickets(f, p)), {==}, take_model(p, f, g))

def stored(-V: Data, p: C.Policy, last: Maybe<&2, Laws.Selected<V>>) -> Maybe<&2, C.Entry<V>>:
  match last:
    case None{}: None{}
    case Some{Laws.Selected{at, found}}: Some{C.Entry.of(V, found, p, at)}

def live(-V: Data, +p: C.Policy, +f: Nat, +span: Nat, last: Maybe<&2, Laws.Selected<V>>) -> C.Slot<V>:
  C.Slot{Nat.add(f, span), f, stored(V, p, last)}

def modeled(-V: Data, +f: Nat, +span: Nat, last: Maybe<&2, Laws.Selected<V>>) -> Laws.Model<V>:
  Laws.Model{Nat.add(f, span), tickets(f, span), last}

def Related(-V: Data, +p: C.Policy, s: C.Slot<V>, m: Laws.Model<V>) -> Type:
  &f: Nat -> &span: Nat -> &last: Maybe<&2, Laws.Selected<V>> ->
    {s == live(V, p, f, span, last) : C.Slot<V>} & {m == modeled(V, f, span, last) : Laws.Model<V>}

def related_next(-V: Data, +p: C.Policy, +next: Nat, +f: Nat, +span: Nat, +last: Maybe<&2, Laws.Selected<V>>,
  +en: {next == Nat.add(f, span) : Nat}) ->
  Related(V, p, C.Slot{next, f, stored(V, p, last)}, Laws.Model{next, tickets(f, span), last}):
  +n = Nat.add(f, span)
  (f, (span, (last,
    (Equal.cong(Nat, C.Slot<V>, x => C.Slot{x, f, stored(V, p, last)}, next, n, en),
      Equal.cong(Nat, Laws.Model<V>, x => Laws.Model{x, tickets(f, span), last}, next, n, en)))))

def related_complete(-V: Data, ok: Bool, +p: C.Policy, +f: Nat, +span: Nat, +g: Nat, +at: Nat,
  +last: Maybe<&2, Laws.Selected<V>>, +found: C.Found<V>, +out: Maybe<&2, List<&2, Nat>>,
  h: Taken(ok, Nat.add(f, span), g, out)) ->
  Related(V, p, C.Slot.complete.if(V, ok, Nat.add(f, span), f, stored(V, p, last), g, C.Entry.of(V, found, p, at)),
    Laws.select(V, Nat.add(f, span), tickets(f, span), last, at, found, out)):
  match ok:
    case False{}:
      %Equal.sym(Maybe<&2, List<&2, Nat>>, out, None{}, h) :
        Related(V, p, live(V, p, f, span, last), Laws.select(V, Nat.add(f, span), tickets(f, span), last, at, found, _))
      (f, (span, (last, ({==}, {==}))))
    case True{}:
      match h:
        case Tuple{+k, Tuple{eq, en}}:
          %Equal.sym(Maybe<&2, List<&2, Nat>>, out, Some{tickets(1n+g, k)}, eq) :
            Related(V, p, C.Slot{Nat.add(f, span), 1n+g, Some{C.Entry.of(V, found, p, at)}},
              Laws.select(V, Nat.add(f, span), tickets(f, span), last, at, found, _))
          related_next(V, p, Nat.add(f, span), 1n+g, k, Some{Laws.Selected{at, found}}, en)

def step_model(-V: Data, o: Laws.Op<V>, +p: C.Policy, +f: Nat, +span: Nat, +last: Maybe<&2, Laws.Selected<V>>) ->
  Related(V, p, Laws.step(V, p, o, live(V, p, f, span, last)), Laws.model_step(V, o, modeled(V, f, span, last))):
  match o:
    case Laws.Start{}: related_next(V, p, 1n+Nat.add(f, span), f, 1n+span, last, N.add_succ_sym(f, span))
    case Laws.Invalidate{}:
      related_next(V, p, Nat.add(f, span), Nat.add(f, span), 0n, None{}, N.add_zero_sym(Nat.add(f, span)))
    case Laws.Evict{}: (f, (span, (None{}, ({==}, {==}))))
    case Laws.Complete{+g, +at, +found}:
      related_complete(V, guard(f, Nat.add(f, span), g), p, f, span, g, at, last, found,
        Laws.keep_newer(g, tickets(f, span)), take_model(span, f, g))

def serve_model(-V: Data, fresh: Bool, +e: C.Entry<V>) ->
  {C.Slot.serve(V, fresh, e) == Bool.pick(Maybe<&2, C.Entry<V>>, fresh, Some{e}, None{}) : Maybe<&2, C.Entry<V>>}:
  match fresh:
    case True{}: {==}
    case False{}: {==}

def read_model(-V: Data, +p: C.Policy, +f: Nat, +span: Nat, +last: Maybe<&2, Laws.Selected<V>>, +now: Nat) ->
  {C.Slot.read(V, live(V, p, f, span, last), now) ==
    Laws.model_read(V, p, modeled(V, f, span, last), now) : Maybe<&2, C.Entry<V>>}:
  match p last:
    case C.Policy{_, _} None{}: {==}
    case C.Policy{+ttl, _} Some{Laws.Selected{+at, C.Found{+version, +x}}}:
      +end = Nat.add(at, ttl)
      serve_model(V, Nat.is_lt(now, end), C.Hit{version, x, end})
    case C.Policy{_, +neg} Some{Laws.Selected{+at, C.Missing{}}}:
      +end = Nat.add(at, neg)
      serve_model(V, Nat.is_lt(now, end), C.Miss{end})

def Answer(-V: Data, +os: List<&2, Laws.Op<V>>, +p: C.Policy, +now: Nat, s: C.Slot<V>, m: Laws.Model<V>) -> Type:
  {C.Slot.read(V, Laws.run(V, os, p, s), now) ==
    Laws.model_read(V, p, Laws.model_run(V, os, m), now) : Maybe<&2, C.Entry<V>>}

def use_step(-V: Data, +os: List<&2, Laws.Op<V>>, +p: C.Policy, +now: Nat, -s: C.Slot<V>, -m: Laws.Model<V>, h: Related(V, p, s, m),
  more: @+f: Nat -> @+span: Nat -> @+last: Maybe<&2, Laws.Selected<V>> ->
    Answer(V, os, p, now, live(V, p, f, span, last), modeled(V, f, span, last))) -> Answer(V, os, p, now, s, m):
  match h:
    case Tuple{+f, Tuple{+span, Tuple{+last, Tuple{es, em}}}}:
      %Equal.sym(C.Slot<V>, s, live(V, p, f, span, last), es) : Answer(V, os, p, now, _, m)
      %Equal.sym(Laws.Model<V>, m, modeled(V, f, span, last), em) : Answer(V, os, p, now, live(V, p, f, span, last), _)
      more(f, span, last)

def trace(-V: Data, +os: List<&2, Laws.Op<V>>, +p: C.Policy, +now: Nat, +f: Nat, +span: Nat, +last: Maybe<&2, Laws.Selected<V>>) ->
  Answer(V, os, p, now, live(V, p, f, span, last), modeled(V, f, span, last)):
  match os:
    case Nil{}: read_model(V, p, f, span, last, now)
    case Con{+o, +t}:
      use_step(V, t, p, now, Laws.step(V, p, o, live(V, p, f, span, last)), Laws.model_step(V, o, modeled(V, f, span, last)),
        step_model(V, o, p, f, span, last), lo => left => chosen => trace(V, t, p, now, lo, left, chosen))
