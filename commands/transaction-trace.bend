import Base
import ./model.bend as C

type Op<-S: Type, -P: Type, -R: Type, -E: Type> is Type:
  WriteRows{save: U32, delete: U32, rows: S}
  SaveRecord{statement: U32, id: String, record: C.Record<P, R>}
  AppendEffects{statement: U32, id: String, effects: List<E>}
  Commit{statement: U32}

type Trace<-S: Type, -P: Type, -R: Type, -E: Type, -A: Type> is Type:
  Trace{ops: List<Op<S, P, R, E>>, result: A}

def append_result(-S: Type, -P: Type, -R: Type, -E: Type, -A: Type, before: List<Op<S, P, R, E>>, after: Trace<S, P, R, E, A>) -> Trace<S, P, R, E, A>:
  Trace{ops, value} = after
  Trace{List.append(&1, Op<S, P, R, E>, before, ops), value}

def next(-S: Type, -P: Type, -R: Type, -E: Type, run: Trace<S, P, R, E, Unit>, more: Unit -> Trace<S, P, R, E, C.Reply<R>>) -> Trace<S, P, R, E, C.Reply<R>>:
  Trace{ops, u} = run
  append_result(S, P, R, E, C.Reply<R>, ops, more(u))

def done(-S: Type, -P: Type, -R: Type, -E: Type, reply: C.Reply<R>) -> Trace<S, P, R, E, C.Reply<R>>:
  Trace{Nil{}, reply}

def rows(-S: Type, -P: Type, -R: Type, -E: Type, rs: S, save: U32, del: U32) -> Trace<S, P, R, E, Unit>:
  Trace{Con{WriteRows{save, del, rs}, Nil{}}, Unit{}}

def record(-S: Type, -P: Type, -R: Type, -E: Type, r: C.Record<P, R>, keep: U32, id: String) -> Trace<S, P, R, E, Unit>:
  Trace{Con{SaveRecord{keep, id, r}, Nil{}}, Unit{}}

def effects(-S: Type, -P: Type, -R: Type, -E: Type, es: List<E>, emit: U32, id: String) -> Trace<S, P, R, E, Unit>:
  Trace{Con{AppendEffects{emit, id, es}, Nil{}}, Unit{}}

def commit(-S: Type, -P: Type, -R: Type, -E: Type, c: U32) -> Trace<S, P, R, E, Unit>:
  Trace{Con{Commit{c}, Nil{}}, Unit{}}

def expected(-S: Type, -P: Type, -R: Type, -E: Type, w: C.Step<S, P, R, E>, c: U32, save: U32, del: U32, keep: U32, emit: U32, +id: String) ->
    Trace<S, P, R, E, C.Reply<R>>:
  match w:
    case C.Write{rs, rec, reply, es}:
      Trace{Con{WriteRows{save, del, rs}, Con{SaveRecord{keep, id, rec}, Con{AppendEffects{emit, id, es}, Con{Commit{c}, Nil{}}}}}, reply}
    case C.Note{rec, reply}:
      Trace{Con{SaveRecord{keep, id, rec}, Con{Commit{c}, Nil{}}}, reply}
    case C.Keep{reply}:
      Trace{Con{Commit{c}, Nil{}}, reply}

def observed(~S: Type, ~P: Type, ~R: Type, ~E: Type, w: C.Step<S, P, R, E>, c: U32, save: U32, del: U32, keep: U32, emit: U32, id: String) ->
    Trace<S, P, R, E, C.Reply<R>>:
  C.persist(~S, ~P, ~R, ~E, ~U32, ~(a => Trace<S, P, R, E, a>), ~next(S, P, R, E), ~done(S, P, R, E),
    ~rows(S, P, R, E), ~record(S, P, R, E), ~effects(S, P, R, E), ~commit(S, P, R, E), w, c, save, del, keep, emit, id)
