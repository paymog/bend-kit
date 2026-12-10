import Base
import ./model.bend as C
import ./LAWS.bend as Laws
import ./history.bend as H
import ./history-proof.bend as History
import ./bytes-proof.bend as BytesProof
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./transaction-trace.bend as Tx

# retry_replays for any decision d, not only decide(s, p).
def retry.go(
  ~S: Type, ~P: Type, ~R: Type, ~E: Type, ~eq: P -> P -> Bool, ~refl: @-x: P -> {eq(x, x) == True{} : Bool},
  ~dup_p: P -> P & P, ~dup_r: R -> R & R, ~copy_r: @-x: R -> {dup_r(x) == (x, x) : R & R},
  ~decide: S -> P -> C.Decision<S, R, E>, d: C.Decision<S, R, E>, -s: S, -p: P, -at: U32, -later: U32
) -> {Laws.retried(~S, ~P, ~R, ~E, ~eq, ~dup_p, ~dup_r, ~decide, C.decided(~S, ~P, ~R, ~E, ~dup_r, d, p, at), s, p, later)
      == Laws.again(S, P, R, E, C.decided(~S, ~P, ~R, ~E, ~dup_r, d, p, at)) : C.Step<S, P, R, E>}:
  match d:
    case C.Accept{s2, r, es}:
      %Equal.sym(R & R, dup_r(r), (r, r), copy_r(r)) : {Laws.retried(~S, ~P, ~R, ~E, ~eq, ~dup_p, ~dup_r, ~decide, C.accepted(S, P, R, E, _, s2, p, at, es), s, p, later) == Laws.again(S, P, R, E, C.accepted(S, P, R, E, _, s2, p, at, es)) : C.Step<S, P, R, E>}
      %Equal.sym(Bool, eq(p, p), True{}, refl(p)) : {C.Keep{C.replayed(R, _, C.Accepted{r})} == C.Keep{C.Replayed{C.Accepted{r}}} : C.Step<S, P, R, E>}
      {==}
    case C.Refuse{r}:
      %Equal.sym(R & R, dup_r(r), (r, r), copy_r(r)) : {Laws.retried(~S, ~P, ~R, ~E, ~eq, ~dup_p, ~dup_r, ~decide, C.refused(S, P, R, E, _, p, at), s, p, later) == Laws.again(S, P, R, E, C.refused(S, P, R, E, _, p, at)) : C.Step<S, P, R, E>}
      %Equal.sym(Bool, eq(p, p), True{}, refl(p)) : {C.Keep{C.replayed(R, _, C.Refused{r})} == C.Keep{C.Replayed{C.Refused{r}}} : C.Step<S, P, R, E>}
      {==}

def Laws.retry_replays(S, P, R, E, eq, refl, dup_p, copy_p, dup_r, copy_r, decide, s, p, at, later):
  %Equal.sym(P & P, dup_p(p), (p, p), copy_p(p)) : {Laws.retried(~S, ~P, ~R, ~E, ~eq, ~dup_p, ~dup_r, ~decide, C.fresh(~S, ~P, ~R, ~E, ~dup_r, ~decide, _, s, at), s, p, later) == Laws.again(S, P, R, E, C.fresh(~S, ~P, ~R, ~E, ~dup_r, ~decide, _, s, at)) : C.Step<S, P, R, E>}
  retry.go(~S, ~P, ~R, ~E, ~eq, ~refl, ~dup_p, ~dup_r, ~copy_r, ~decide, decide(s, p), s, p, at, later)

def Laws.exactly_once(S, P, R, E, eq, copy_p, copy_r, decide, initial, cmds):
  History.exact(~S, ~P, ~R, ~E, ~eq, ~copy_p, ~copy_r, ~decide, cmds, H.Store{initial, Nil{}, Nil{}}, Nil{}, {==})

def Laws.payload_reflexive(p):
  Bytes.Bytes{len, a} = p
  BytesProof.same(len, a)

def Laws.bytes_copy(b):
  Bytes.Bytes{len, a} = b
  BytesProof.clone(len, a)

def Laws.persist_exact(S, P, R, E, w, commit, save, delete, keep, emit, id):
  match w:
    case C.Write{s, rec, reply, effects}:
      {==}
    case C.Note{rec, reply}:
      {==}
    case C.Keep{reply}:
      {==}

def existing_go(~S: Type, ~P: Type, ~R: Type, ~E: Type, equal: Bool, -o: C.Outcome<R>, commit: U32,
    -save: U32, -delete: U32, -keep: U32, -emit: U32, -id: String) ->
    {Tx.observed(~S, ~P, ~R, ~E, C.Keep{C.replayed(R, equal, o)}, commit, save, delete, keep, emit, id) ==
      Laws.existing(S, P, R, E, equal, o, commit) : Tx.Trace<S, P, R, E, C.Reply<R>>}:
  match equal:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.existing_transaction(S, P, R, E, eq, dup_p, dup_r, decide, q, o, first_at, s, p, at, commit, save, delete, keep, emit, id):
  existing_go(~S, ~P, ~R, ~E, eq(q, p), o, commit, save, delete, keep, emit, id)
