import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./model.bend as C
import ./history.bend as H

def present(-P: Data, -R: Data, m: Maybe<C.Record<P, R>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{r}:
      True{}

def present_row(-P: Data, -R: Data, b: Bool, +id: String, +p: P, +ok: Bool, +r: R, +at: U32, +rows: List<&2, H.Row<P, R>>,
    tail: Unit -> {present(P, R, H.lookup(P, R, id, rows)) == H.seen(id, H.ids(P, R, rows)) : Bool}) ->
    {present(P, R, H.branch(Maybe<C.Record<P, R>>, b,
      u => Some{C.Record{p, H.branch(C.Outcome<R>, ok, z => C.Accepted{r}, z => C.Refused{r}), at}}, u => H.lookup(P, R, id, rows))) ==
      H.branch(Bool, b, u => True{}, u => H.seen(id, H.ids(P, R, rows))) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      tail(Unit{})

def present_lookup(-P: Data, -R: Data, +id: String, rows: List<&2, H.Row<P, R>>) ->
    {present(P, R, H.lookup(P, R, id, rows)) == H.seen(id, H.ids(P, R, rows)) : Bool}:
  match rows:
    case Nil{}:
      {==}
    case Con{H.Row{k, p, ok, r, at}, +t}:
      present_row(P, R, String.eq(id, k), id, p, ok, r, at, t, u => present_lookup(P, R, id, t))

def accepted_keys(-S: Data, -P: Data, -R: Data, -E: Data, +id: String, r: R & R, -s: S, -p: P, -at: U32, -es: List<E>, +store: H.Store<S, P, R, E>) ->
    {H.stored_ids(S, P, R, E, H.apply(S, P, R, E, id, C.accepted(S, P, R, E, r, s, p, at, es), store)) ==
      Con{id, H.stored_ids(S, P, R, E, store)} : List<&2, String>}:
  match r store:
    case (x, y) H.Store{before, rows, effects}:
      {==}

def refused_keys(-S: Data, -P: Data, -R: Data, -E: Data, +id: String, r: R & R, -p: P, -at: U32, +store: H.Store<S, P, R, E>) ->
    {H.stored_ids(S, P, R, E, H.apply(S, P, R, E, id, C.refused(S, P, R, E, r, p, at), store)) ==
      Con{id, H.stored_ids(S, P, R, E, store)} : List<&2, String>}:
  match r store:
    case (x, y) H.Store{s, rows, effects}:
      {==}

def decided_keys(~S: Data, ~P: Data, ~R: Data, ~E: Data, ~cp_r: R -> R & R,
    +id: String, d: C.Decision<S, R, E>, -p: P, -at: U32, +store: H.Store<S, P, R, E>) ->
    {H.stored_ids(S, P, R, E, H.apply(S, P, R, E, id, C.decided(~S, ~P, ~R, ~E, ~cp_r, d, p, at), store)) ==
      Con{id, H.stored_ids(S, P, R, E, store)} : List<&2, String>}:
  match d:
    case C.Accept{s2, r, es}:
      accepted_keys(S, P, R, E, id, cp_r(r), s2, p, at, es, store)
    case C.Refuse{r}:
      refused_keys(S, P, R, E, id, cp_r(r), p, at, store)

def fresh_keys(~S: Data, ~P: Data, ~R: Data, ~E: Data, ~cp_r: R -> R & R, ~decide: S -> P -> C.Decision<S, R, E>,
    +id: String, pp: P & P, s: S, -at: U32, +store: H.Store<S, P, R, E>) ->
    {H.stored_ids(S, P, R, E, H.apply(S, P, R, E, id, C.fresh(~S, ~P, ~R, ~E, ~cp_r, ~decide, pp, s, at), store)) ==
      Con{id, H.stored_ids(S, P, R, E, store)} : List<&2, String>}:
  (p, q) = pp
  decided_keys(~S, ~P, ~R, ~E, ~cp_r, id, decide(s, p), q, at, store)

def on_hit(~S: Data, ~P: Data, ~R: Data, ~E: Data, ~eq: P -> P -> Bool, ~cp_p: P -> P & P, ~cp_r: R -> R & R, ~decide: S -> P -> C.Decision<S, R, E>,
    +id: String, m: Maybe<C.Record<P, R>>, -s: S, -p: P, -at: U32, +store: H.Store<S, P, R, E>, hit: {present(P, R, m) == True{} : Bool}) ->
    {H.apply(S, P, R, E, id, C.step(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, m, s, p, at), store) == store : H.Store<S, P, R, E>}:
  match m:
    case Some{C.Record{q, o, ts}}:
      {==}
    case None{}:
      Empty.absurd({H.apply(S, P, R, E, id, C.step(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, None{}, s, p, at), store) == store : H.Store<S, P, R, E>}, N.internal_false_ne_true(hit))

def on_miss(~S: Data, ~P: Data, ~R: Data, ~E: Data, ~eq: P -> P -> Bool, ~cp_p: P -> P & P, ~cp_r: R -> R & R, ~decide: S -> P -> C.Decision<S, R, E>,
    +id: String, m: Maybe<C.Record<P, R>>, s: S, p: P, -at: U32, +store: H.Store<S, P, R, E>, miss: {present(P, R, m) == False{} : Bool}) ->
    {H.stored_ids(S, P, R, E, H.apply(S, P, R, E, id, C.step(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, m, s, p, at), store)) ==
      Con{id, H.stored_ids(S, P, R, E, store)} : List<&2, String>}:
  match m:
    case Some{C.Record{q, o, ts}}:
      Empty.absurd({H.stored_ids(S, P, R, E, store) == Con{id, H.stored_ids(S, P, R, E, store)} : List<&2, String>}, N.internal_false_ne_true(Equal.sym(Bool, True{}, False{}, miss)))
    case None{}:
      fresh_keys(~S, ~P, ~R, ~E, ~cp_r, ~decide, id, cp_p(p), s, at, store)

def case_of(-P: Data, -R: Data, +id: String, +rows: List<&2, H.Row<P, R>>, +have: List<&2, String>, +b: Bool,
    same: {H.ids(P, R, rows) == have : List<&2, String>}, e: {H.seen(id, have) == b : Bool}) ->
    {present(P, R, H.lookup(P, R, id, rows)) == b : Bool}:
  Equal.trans(Bool, present(P, R, H.lookup(P, R, id, rows)), H.seen(id, H.ids(P, R, rows)), b, present_lookup(P, R, id, rows),
    (%Equal.sym(List<&2, String>, H.ids(P, R, rows), have, same) : {H.seen(id, _) == b : Bool}; e))

def classify(~S: Data, ~P: Data, ~R: Data, ~E: Data, ~eq: P -> P -> Bool, ~cp_p: P -> P & P, ~cp_r: R -> R & R, ~decide: S -> P -> C.Decision<S, R, E>,
    b: Bool, +id: String, +p: P, +at: U32, +s: S, +rows: List<&2, H.Row<P, R>>, +es: List<&2, E>, +have: List<&2, String>,
    +tail: List<&2, H.Command<P>>, +same: {H.ids(P, R, rows) == have : List<&2, String>}, e: {H.seen(id, have) == b : Bool},
    next: @store: H.Store<S, P, R, E> -> @ks: List<&2, String> -> {H.stored_ids(S, P, R, E, store) == ks : List<&2, String>} ->
      {H.run(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, tail, store) ==
        H.run(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, H.first(P, tail, ks), store) : H.Store<S, P, R, E>}) ->
    {H.run(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, Con{H.Command{id, p, at}, tail}, H.Store{s, rows, es}) ==
      H.run(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide,
        H.branch(List<&2, H.Command<P>>, b, u => H.first(P, tail, have), u => Con{H.Command{id, p, at}, H.first(P, tail, Con{id, have})}), H.Store{s, rows, es}) : H.Store<S, P, R, E>}:
  match b:
    case True{}:
      %Equal.sym(H.Store<S, P, R, E>, H.step(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, H.Command{id, p, at}, H.Store{s, rows, es}), H.Store{s, rows, es},
        on_hit(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, id, H.lookup(P, R, id, rows), s, p, at, H.Store{s, rows, es}, case_of(P, R, id, rows, have, True{}, same, e))) :
        {H.run(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, tail, _) ==
          H.run(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, H.first(P, tail, have), H.Store{s, rows, es}) : H.Store<S, P, R, E>}
      next(H.Store{s, rows, es}, have, same)
    case False{}:
      +after = H.step(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, H.Command{id, p, at}, H.Store{s, rows, es})
      %same : {H.run(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, tail, after) ==
        H.run(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, H.first(P, tail, Con{id, _}), after) : H.Store<S, P, R, E>}
      next(after, Con{id, H.ids(P, R, rows)}, on_miss(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, id, H.lookup(P, R, id, rows), s, p, at, H.Store{s, rows, es},
        case_of(P, R, id, rows, have, False{}, same, e)))

def exact(~S: Data, ~P: Data, ~R: Data, ~E: Data, ~eq: P -> P -> Bool, ~cp_p: P -> P & P, ~cp_r: R -> R & R, ~decide: S -> P -> C.Decision<S, R, E>,
    cmds: List<&2, H.Command<P>>, +store: H.Store<S, P, R, E>, +have: List<&2, String>,
    same: {H.stored_ids(S, P, R, E, store) == have : List<&2, String>}) ->
    {H.run(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, cmds, store) ==
      H.run(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, H.first(P, cmds, have), store) : H.Store<S, P, R, E>}:
  match cmds store:
    case Nil{} _:
      {==}
    case Con{H.Command{+id, p, at}, +tail} H.Store{s, rows, es}:
      classify(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, H.seen(id, have), id, p, at, s, rows, es, have, tail, same, {==},
        after => ks => eq_ids => exact(~S, ~P, ~R, ~E, ~eq, ~cp_p, ~cp_r, ~decide, tail, after, ks, eq_ids))
