import Base
import ./model.bend as C
import ./history.bend as H
import ./transaction-trace.bend as Tx
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# ---- a retry after the first commit

# The step that a retry runs against what w committed: its record, and its state or the kept state s.
def retried(
  ~S: Type, ~P: Type, ~R: Type, ~E: Type, ~eq: P -> P -> Bool, ~dup_p: P -> P & P, ~dup_r: R -> R & R,
  ~decide: S -> P -> C.Decision<S, R, E>, w: C.Step<S, P, R, E>, s: S, p: P, at: U32
) -> C.Step<S, P, R, E>:
  match w:
    case C.Write{s2, rec, reply, es}:
      C.step(~S, ~P, ~R, ~E, ~eq, ~dup_p, ~dup_r, ~decide, Some{rec}, s2, p, at)
    case C.Note{rec, reply}:
      C.step(~S, ~P, ~R, ~E, ~eq, ~dup_p, ~dup_r, ~decide, Some{rec}, s, p, at)
    case C.Keep{reply}:
      C.Keep{reply}

# A replay of w's reply that writes nothing.
def again(-S: Type, -P: Type, -R: Type, -E: Type, w: C.Step<S, P, R, E>) -> C.Step<S, P, R, E>:
  match w:
    case C.Write{s, C.Record{q, o, t}, reply, es}:
      C.Keep{C.Replayed{o}}
    case C.Note{C.Record{q, o, t}, reply}:
      C.Keep{C.Replayed{o}}
    case C.Keep{reply}:
      C.Keep{reply}

# When eq is reflexive and dup_p and dup_r copy, a retry with the same payload after the first commit
# writes nothing, emits nothing, and replays the first outcome, at any later time.
law retry_replays:
  for ~S: Type
  for ~P: Type
  for ~R: Type
  for ~E: Type
  for ~eq: P -> P -> Bool
  for ~refl: @-x: P -> {eq(x, x) == True{} : Bool}
  for ~dup_p: P -> P & P
  for ~copy_p: @-x: P -> {dup_p(x) == (x, x) : P & P}
  for ~dup_r: R -> R & R
  for ~copy_r: @-x: R -> {dup_r(x) == (x, x) : R & R}
  for ~decide: S -> P -> C.Decision<S, R, E>
  for s: S
  for p: P
  for -at: U32
  for -later: U32
  {retried(~S, ~P, ~R, ~E, ~eq, ~dup_p, ~dup_r, ~decide, C.step(~S, ~P, ~R, ~E, ~eq, ~dup_p, ~dup_r, ~decide, None{}, s, p, at), s, p, later)
   == again(S, P, R, E, C.step(~S, ~P, ~R, ~E, ~eq, ~dup_p, ~dup_r, ~decide, None{}, s, p, at)) : C.Step<S, P, R, E>}

# Replays and conflicts leave the resulting state, stored outcomes, and
# ordered effects exactly as if only each id's first delivery had run.
law exactly_once:
  for ~S: Data
  for ~P: Data
  for ~R: Data
  for ~E: Data
  for ~eq: P -> P -> Bool
  for ~copy_p: P -> P & P
  for ~copy_r: R -> R & R
  for ~decide: S -> P -> C.Decision<S, R, E>
  for initial: S
  for cmds: List<&2, H.Command<P>>
  {H.run(~S, ~P, ~R, ~E, ~eq, ~copy_p, ~copy_r, ~decide, cmds, H.Store{initial, Nil{}, Nil{}}) ==
    H.run(~S, ~P, ~R, ~E, ~eq, ~copy_p, ~copy_r, ~decide, H.first(P, cmds, Nil{}), H.Store{initial, Nil{}, Nil{}}) : H.Store<S, P, R, E>}

law payload_reflexive:
  for p: Bytes.Bytes
  {C.same(p, p) == True{} : Bool}

law bytes_copy:
  for b: Bytes.Bytes
  {Bytes.clone(b) == (b, b) : Bytes.Bytes & Bytes.Bytes}

# The shared writer sends exactly the row, record, and outbox batches in a
# step, in that order, and returns its reply only after the commit.
law persist_exact:
  for ~S: Type
  for ~P: Type
  for ~R: Type
  for ~E: Type
  for w: C.Step<S, P, R, E>
  for commit: U32
  for save: U32
  for delete: U32
  for keep: U32
  for emit: U32
  for id: String
  {Tx.observed(~S, ~P, ~R, ~E, w, commit, save, delete, keep, emit, id) ==
    Tx.expected(S, P, R, E, w, commit, save, delete, keep, emit, id) : Tx.Trace<S, P, R, E, C.Reply<R>>}

def existing(-S: Type, -P: Type, -R: Type, -E: Type, same: Bool, o: C.Outcome<R>, commit: U32) -> Tx.Trace<S, P, R, E, C.Reply<R>>:
  match same:
    case True{}:
      Tx.Trace{Con{Tx.Commit{commit}, Nil{}}, C.Replayed{o}}
    case False{}:
      Tx.Trace{Con{Tx.Commit{commit}, Nil{}}, C.Conflict{}}

# A recorded id never issues writes. The payload comparison selects between
# the original recorded reply and a conflict in the same transaction path.
law existing_transaction:
  for ~S: Type
  for ~P: Type
  for ~R: Type
  for ~E: Type
  for ~eq: P -> P -> Bool
  for ~dup_p: P -> P & P
  for ~dup_r: R -> R & R
  for ~decide: S -> P -> C.Decision<S, R, E>
  for q: P
  for -o: C.Outcome<R>
  for -first_at: U32
  for -s: S
  for p: P
  for -at: U32
  for commit: U32
  for -save: U32
  for -delete: U32
  for -keep: U32
  for -emit: U32
  for -id: String
  {Tx.observed(~S, ~P, ~R, ~E,
    C.step(~S, ~P, ~R, ~E, ~eq, ~dup_p, ~dup_r, ~decide, Some{C.Record{q, o, first_at}}, s, p, at),
    commit, save, delete, keep, emit, id) ==
    existing(S, P, R, E, eq(q, p), o, commit) : Tx.Trace<S, P, R, E, C.Reply<R>>}
