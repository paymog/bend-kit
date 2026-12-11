import Base
import ./model.bend as C

type Command<-P: Data> is Data:
  Command{id: String, payload: P, at: U32}

type Row<-P: Data, -R: Data> is Data:
  Row{id: String, payload: P, accepted: Bool, result: R, at: U32}

type Store<-S: Data, -P: Data, -R: Data, -E: Data> is Data:
  Store{state: S, seen: List<&2, Row<P, R>>, emitted: List<&2, E>}

def ids(-P: Data, -R: Data, rows: List<&2, Row<P, R>>) -> List<&2, String>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{Row{id, p, ok, r, at}, t}:
      Con{id, ids(P, R, t)}

def branch(-A: Type, b: Bool, yes: Unit -> A, no: Unit -> A) -> A:
  match b:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

def lookup(-P: Data, -R: Data, +id: String, rows: List<&2, Row<P, R>>) -> Maybe<C.Record<P, R>>:
  match rows:
    case Nil{}:
      None{}
    case Con{Row{k, p, ok, +r, at}, t}:
      branch(Maybe<C.Record<P, R>>, String.eq(id, k),
        u => Some{C.Record{p, branch(C.Outcome<R>, ok, z => C.Accepted{r}, z => C.Refused{r}), at}},
        u => lookup(P, R, id, t))

def stored(-P: Data, -R: Data, id: String, rec: C.Record<P, R>) -> Row<P, R>:
  match rec:
    case C.Record{p, C.Accepted{r}, at}:
      Row{id, p, True{}, r, at}
    case C.Record{p, C.Refused{r}, at}:
      Row{id, p, False{}, r, at}

def push_effects(-E: Data, es: List<E>, acc: List<&2, E>) -> List<&2, E>:
  match es:
    case Nil{}:
      acc
    case Con{x, t}:
      push_effects(E, t, Con{x, acc})

# Keep effects newest-first in storage; reversing this list gives commit order.
def apply(-S: Data, -P: Data, -R: Data, -E: Data, +id: String, w: C.Step<S, P, R, E>, store: Store<S, P, R, E>) -> Store<S, P, R, E>:
  match w store:
    case C.Write{s, r, reply, es} Store{before, seen, emitted}:
      Store{s, Con{stored(P, R, id, r), seen}, push_effects(E, es, emitted)}
    case C.Note{r, reply} Store{s, seen, emitted}:
      Store{s, Con{stored(P, R, id, r), seen}, emitted}
    case C.Keep{reply} s:
      s

def step(~S: Data, ~P: Data, ~R: Data, ~E: Data, ~eq: P -> P -> Bool, ~copy_p: P -> P & P, ~copy_r: R -> R & R,
    ~decide: S -> P -> C.Decision<S, R, E>, cmd: Command<P>, store: Store<S, P, R, E>) -> Store<S, P, R, E>:
  Command{+id, p, at} = cmd
  Store{+s, +seen, emitted} = store
  apply(S, P, R, E, id, C.step(~S, ~P, ~R, ~E, ~eq, ~copy_p, ~copy_r, ~decide, lookup(P, R, id, seen), s, p, at), Store{s, seen, emitted})

def run(~S: Data, ~P: Data, ~R: Data, ~E: Data, ~eq: P -> P -> Bool, ~copy_p: P -> P & P, ~copy_r: R -> R & R,
    ~decide: S -> P -> C.Decision<S, R, E>, cmds: List<&2, Command<P>>, store: Store<S, P, R, E>) -> Store<S, P, R, E>:
  match cmds:
    case Nil{}:
      store
    case Con{cmd, rest}:
      run(~S, ~P, ~R, ~E, ~eq, ~copy_p, ~copy_r, ~decide, rest, step(~S, ~P, ~R, ~E, ~eq, ~copy_p, ~copy_r, ~decide, cmd, store))

def seen(+id: String, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{k, t}:
      branch(Bool, String.eq(id, k), u => True{}, u => seen(id, t))

def first(-P: Data, cmds: List<&2, Command<P>>, have: List<&2, String>) -> List<&2, Command<P>>:
  match cmds:
    case Nil{}:
      Nil{}
    case Con{Command{+id, +p, +at}, +t}:
      +have = have
      branch(List<&2, Command<P>>, seen(id, have), u => first(P, t, have), u => Con{Command{id, p, at}, first(P, t, Con{id, have})})

def stored_ids(-S: Data, -P: Data, -R: Data, -E: Data, store: Store<S, P, R, E>) -> List<&2, String>:
  Store{s, rows, effects} = store
  ids(P, R, rows)
