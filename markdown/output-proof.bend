import Base
import ../bytes/word-proof.bend as W
import ./output.bend as O

def byte(+c: U32, out: O.Out, -k: String, +h: {U32.is_lt(c, 256) == True{} : Bool}) -> {O.drain(O.byte(c, out), k) == O.drain(out, SCon{Chr{c}, k}) : String}:
  match out:
    case O.Empty{}:
      %Equal.trans(U32, O.lane(O.write(0, c, 0n), 0n), U32.and(c, 255), c, W.same_0(0, c), W.and255_small(c, h)) : {O.drain(O.Empty{}, SCon{Chr{O.lane(O.write(0, c, 0n), 0n)}, k}) == O.drain(O.Empty{}, SCon{Chr{_}, k}) : String}
      {==}
    case O.One{+w, +t}:
      %W.other_1_0(w, c) : {O.drain(t, SCon{Chr{O.lane(O.write(w, c, 1n), 0n)}, SCon{Chr{O.lane(O.write(w, c, 1n), 1n)}, k}}) == O.drain(t, SCon{Chr{_}, SCon{Chr{c}, k}}) : String}
      %Equal.trans(U32, O.lane(O.write(w, c, 1n), 1n), U32.and(c, 255), c, W.same_1(w, c), W.and255_small(c, h)) : {O.drain(t, SCon{Chr{O.lane(O.write(w, c, 1n), 0n)}, SCon{Chr{O.lane(O.write(w, c, 1n), 1n)}, k}}) == O.drain(t, SCon{Chr{O.lane(O.write(w, c, 1n), 0n)}, SCon{Chr{_}, k}}) : String}
      {==}
    case O.Two{+w, +t}:
      %W.other_2_0(w, c) : {O.drain(t, SCon{Chr{O.lane(O.write(w, c, 2n), 0n)}, SCon{Chr{O.lane(O.write(w, c, 2n), 1n)}, SCon{Chr{O.lane(O.write(w, c, 2n), 2n)}, k}}}) == O.drain(t, SCon{Chr{_}, SCon{Chr{O.lane(w, 1n)}, SCon{Chr{c}, k}}}) : String}
      %W.other_2_1(w, c) : {O.drain(t, SCon{Chr{O.lane(O.write(w, c, 2n), 0n)}, SCon{Chr{O.lane(O.write(w, c, 2n), 1n)}, SCon{Chr{O.lane(O.write(w, c, 2n), 2n)}, k}}}) == O.drain(t, SCon{Chr{O.lane(O.write(w, c, 2n), 0n)}, SCon{Chr{_}, SCon{Chr{c}, k}}}) : String}
      %Equal.trans(U32, O.lane(O.write(w, c, 2n), 2n), U32.and(c, 255), c, W.same_2(w, c), W.and255_small(c, h)) : {O.drain(t, SCon{Chr{O.lane(O.write(w, c, 2n), 0n)}, SCon{Chr{O.lane(O.write(w, c, 2n), 1n)}, SCon{Chr{O.lane(O.write(w, c, 2n), 2n)}, k}}}) == O.drain(t, SCon{Chr{O.lane(O.write(w, c, 2n), 0n)}, SCon{Chr{O.lane(O.write(w, c, 2n), 1n)}, SCon{Chr{_}, k}}}) : String}
      {==}
    case O.Three{+w, +t}:
      %W.other_3_0(w, c) : {O.drain(t, SCon{Chr{O.lane(O.write(w, c, 3n), 0n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 1n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 2n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 3n)}, k}}}}) == O.drain(t, SCon{Chr{_}, SCon{Chr{O.lane(w, 1n)}, SCon{Chr{O.lane(w, 2n)}, SCon{Chr{c}, k}}}}) : String}
      %W.other_3_1(w, c) : {O.drain(t, SCon{Chr{O.lane(O.write(w, c, 3n), 0n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 1n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 2n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 3n)}, k}}}}) == O.drain(t, SCon{Chr{O.lane(O.write(w, c, 3n), 0n)}, SCon{Chr{_}, SCon{Chr{O.lane(w, 2n)}, SCon{Chr{c}, k}}}}) : String}
      %W.other_3_2(w, c) : {O.drain(t, SCon{Chr{O.lane(O.write(w, c, 3n), 0n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 1n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 2n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 3n)}, k}}}}) == O.drain(t, SCon{Chr{O.lane(O.write(w, c, 3n), 0n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 1n)}, SCon{Chr{_}, SCon{Chr{c}, k}}}}) : String}
      %Equal.trans(U32, O.lane(O.write(w, c, 3n), 3n), U32.and(c, 255), c, W.same_3(w, c), W.and255_small(c, h)) : {O.drain(t, SCon{Chr{O.lane(O.write(w, c, 3n), 0n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 1n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 2n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 3n)}, k}}}}) == O.drain(t, SCon{Chr{O.lane(O.write(w, c, 3n), 0n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 1n)}, SCon{Chr{O.lane(O.write(w, c, 3n), 2n)}, SCon{Chr{_}, k}}}}) : String}
      {==}
    case O.Four{+w, +t}:
      %Equal.trans(U32, O.lane(O.write(0, c, 0n), 0n), U32.and(c, 255), c, W.same_0(0, c), W.and255_small(c, h)) : {O.drain(O.Four{w, t}, SCon{Chr{O.lane(O.write(0, c, 0n), 0n)}, k}) == O.drain(O.Four{w, t}, SCon{Chr{_}, k}) : String}
      {==}
    case O.Wide{+w, +t}:
      %Equal.trans(U32, O.lane(O.write(0, c, 0n), 0n), U32.and(c, 255), c, W.same_0(0, c), W.and255_small(c, h)) : {O.drain(O.Wide{w, t}, SCon{Chr{O.lane(O.write(0, c, 0n), 0n)}, k}) == O.drain(O.Wide{w, t}, SCon{Chr{_}, k}) : String}
      {==}

def emit(small: Bool, +c: U32, out: O.Out, -k: String, h: {U32.is_lt(c, 256) == small : Bool}) -> {O.drain(O.emit(small, c, out), k) == O.drain(out, SCon{Chr{c}, k}) : String}:
  match small:
    case True{}:
      byte(c, out, k, h)
    case False{}:
      {==}

def put(s: String, +out: O.Out, -k: String) -> {O.drain(O.put(s, out), k) == O.drain(out, s ++ k) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      %emit(U32.is_lt(c, 256), c, out, t ++ k, {==}) : {O.drain(O.put(t, O.push(c, out)), k) == _ : String}
      put(t, O.push(c, out), k)

def append(out: O.Out, -s: String, -k: String) -> {O.drain(out, s ++ k) == O.drain(out, s) ++ k : String}:
  match out:
    case O.Empty{}:
      {==}
    case O.One{+w, t}:
      append(t, SCon{Chr{O.lane(w, 0n)}, s}, k)
    case O.Two{+w, t}:
      append(t, SCon{Chr{O.lane(w, 0n)}, SCon{Chr{O.lane(w, 1n)}, s}}, k)
    case O.Three{+w, t}:
      append(t, SCon{Chr{O.lane(w, 0n)}, SCon{Chr{O.lane(w, 1n)}, SCon{Chr{O.lane(w, 2n)}, s}}}, k)
    case O.Four{+w, t}:
      append(t, SCon{Chr{O.lane(w, 0n)}, SCon{Chr{O.lane(w, 1n)}, SCon{Chr{O.lane(w, 2n)}, SCon{Chr{O.lane(w, 3n)}, s}}}}, k)
    case O.Wide{+w, t}:
      append(t, SCon{Chr{w}, s}, k)
