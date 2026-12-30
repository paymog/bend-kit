import Base
import bend-kit-bytes@0.4.4.0/bytes.bend as B
import ./multipart.bend as Mp

def append(step: Mp.Step, out: List<&1, Mp.Item>) -> Mp.Step:
  match step:
    case Mp.More{st, buf, items}: Mp.More{st, buf, List.append(&1, Mp.Item, items, out)}
    case Mp.Pause{st, buf, items}: Mp.Pause{st, buf, List.append(&1, Mp.Item, items, out)}
    case Mp.Bad{e}: Mp.Bad{e}

def emit(flag: Bool, -piece: B.Bytes, -out: List<&1, Mp.Item>) ->
    {Mp.emit(flag, piece, out) == List.append(&1, Mp.Item, Mp.emit(flag, piece, Nil{}), out) : List<&1, Mp.Item>}:
  match flag:
    case True{}: {==}
    case False{}: {==}

def waiting(big: Bool, -st: Mp.Stage, -buf: B.Bytes, -out: List<&1, Mp.Item>) ->
    {Mp.wait.if(big, st, buf, out) == append(Mp.wait.if(big, st, buf, Nil{}), out) : Mp.Step}:
  match big:
    case True{}: {==}
    case False{}: {==}

def pre_if(hit: Bool, data: Bool, -buf: B.Bytes, +i: U32, +w: U32, -out: List<&1, Mp.Item>) ->
    {Mp.pre.if(hit, data, buf, i, w, out) == append(Mp.pre.if(hit, data, buf, i, w, Nil{}), out) : Mp.Step}:
  match hit data:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def pre_kind(r: B.Bytes & U32, +i: U32, +w: U32, -out: List<&1, Mp.Item>) ->
    {Mp.pre.kind(r, i, w, out) == append(Mp.pre.kind(r, i, w, Nil{}), out) : Mp.Step}:
  (buf, +kind) = r
  pre_if(U32.is_eq(kind, 0), U32.is_eq(kind, 1), buf, i, w, out)

def pre_hit(r: B.Bytes & Maybe<&2, U32>, +w: U32, -out: List<&1, Mp.Item>) ->
    {Mp.pre.hit(w, r, out) == append(Mp.pre.hit(w, r, Nil{}), out) : Mp.Step}:
  match r:
    case Tuple{buf, None{}}: {==}
    case Tuple{buf, Some{+i}}: pre_kind(Mp.suffix.at(buf, i, w), i, w, out)

def text_cut(+i: U32, +w: U32, r: B.Bytes & B.Bytes, -out: List<&1, Mp.Item>) ->
    {Mp.text.cut(i, w, r, out) == append(Mp.text.cut(i, w, r, Nil{}), out) : Mp.Step}:
  (buf, piece) = r
  %Equal.sym(List<&1, Mp.Item>, Mp.emit(U32.is_eq(i, 0), piece, out), List.append(&1, Mp.Item, Mp.emit(U32.is_eq(i, 0), piece, Nil{}), out), emit(U32.is_eq(i, 0), piece, out)) :
    {Mp.More{Mp.After{}, Mp.drop(buf, U32.add(i, w)), Con{Mp.Tail{}, _}} == append(Mp.text.cut(i, w, (buf, piece), Nil{}), out) : Mp.Step}
  {==}

def text_hold(+i: U32, r: B.Bytes & B.Bytes, -out: List<&1, Mp.Item>) ->
    {Mp.text.hold(i, r, out) == append(Mp.text.hold(i, r, Nil{}), out) : Mp.Step}:
  (buf, piece) = r
  %Equal.sym(List<&1, Mp.Item>, Mp.emit(U32.is_eq(i, 0), piece, out), List.append(&1, Mp.Item, Mp.emit(U32.is_eq(i, 0), piece, Nil{}), out), emit(U32.is_eq(i, 0), piece, out)) :
    {Mp.Pause{Mp.Content{}, Mp.drop(buf, i), _} == append(Mp.text.hold(i, (buf, piece), Nil{}), out) : Mp.Step}
  {==}

def text_data(+i: U32, r: B.Bytes & B.Bytes, -out: List<&1, Mp.Item>) ->
    {Mp.text.data(i, r, out) == append(Mp.text.data(i, r, Nil{}), out) : Mp.Step}:
  (buf, piece) = r
  {==}

def text_if(hit: Bool, data: Bool, buf: B.Bytes, +i: U32, +w: U32, -out: List<&1, Mp.Item>) ->
    {Mp.text.if(hit, data, buf, i, w, out) == append(Mp.text.if(hit, data, buf, i, w, Nil{}), out) : Mp.Step}:
  match hit data:
    case True{} _: text_cut(i, w, B.slice(buf, 0, i), out)
    case False{} True{}: text_data(U32.add(i, 1), B.slice(buf, 0, U32.add(i, 1)), out)
    case False{} False{}: text_hold(i, B.slice(buf, 0, i), out)

def text_kind(r: B.Bytes & U32, +i: U32, +w: U32, -out: List<&1, Mp.Item>) ->
    {Mp.text.kind(r, i, w, out) == append(Mp.text.kind(r, i, w, Nil{}), out) : Mp.Step}:
  (buf, +kind) = r
  text_if(U32.is_eq(kind, 0), U32.is_eq(kind, 1), buf, i, w, out)

def flush_len(r: B.Bytes & U32, -tail: B.Bytes, -out: List<&1, Mp.Item>) ->
    {Mp.text.flush.len(r, tail, out) == append(Mp.text.flush.len(r, tail, Nil{}), out) : Mp.Step}:
  (body, +n) = r
  %Equal.sym(List<&1, Mp.Item>, Mp.emit(U32.is_eq(n, 0), body, out), List.append(&1, Mp.Item, Mp.emit(U32.is_eq(n, 0), body, Nil{}), out), emit(U32.is_eq(n, 0), body, out)) :
    {Mp.Pause{Mp.Content{}, tail, _} == append(Mp.text.flush.len((body, n), tail, Nil{}), out) : Mp.Step}
  {==}

def flush(r: B.Bytes & B.Bytes, -out: List<&1, Mp.Item>) ->
    {Mp.text.flush(r, out) == append(Mp.text.flush(r, Nil{}), out) : Mp.Step}:
  (body, tail) = r
  flush_len(B.length(body), tail, out)

def text_hit(r: B.Bytes & Maybe<&2, U32>, +w: U32, -out: List<&1, Mp.Item>) ->
    {Mp.text.hit(w, r, out) == append(Mp.text.hit(w, r, Nil{}), out) : Mp.Step}:
  match r:
    case Tuple{buf, None{}}: flush(Mp.keep(buf, U32.sub(w, 1)), out)
    case Tuple{buf, Some{+i}}: text_kind(Mp.suffix.at(buf, i, w), i, w, out)

def wait_after(r: B.Bytes & U32, -out: List<&1, Mp.Item>) ->
    {Mp.wait.big(Mp.After{}, r, out) == append(Mp.wait.big(Mp.After{}, r, Nil{}), out) : Mp.Step}:
  (buf, +n) = r
  waiting(U32.is_lt(Mp.MAX_HEAD(), n), Mp.After{}, buf, out)

def after_line(r: B.Bytes & Maybe<&2, U32>, -out: List<&1, Mp.Item>) ->
    {Mp.after.line(r, out) == append(Mp.after.line(r, Nil{}), out) : Mp.Step}:
  match r:
    case Tuple{buf, None{}}: wait_after(B.length(buf), out)
    case Tuple{buf, Some{i}}: {==}

def after_dash(r: B.Bytes & Bool, -out: List<&1, Mp.Item>) ->
    {Mp.after.dash(r, out) == append(Mp.after.dash(r, Nil{}), out) : Mp.Step}:
  match r:
    case Tuple{buf, True{}}: {==}
    case Tuple{buf, False{}}: after_line(B.find(buf, "\r\n"), out)

def header_item(r: Result<&1, &1, String, Mp.Item>, -buf: B.Bytes, -out: List<&1, Mp.Item>) ->
    {Mp.heads.item(r, buf, out) == append(Mp.heads.item(r, buf, Nil{}), out) : Mp.Step}:
  match r:
    case Fail{e}: {==}
    case Done{item}: {==}

def header_cut(+j: U32, r: B.Bytes & B.Bytes, -out: List<&1, Mp.Item>) ->
    {Mp.heads.cut(j, r, out) == append(Mp.heads.cut(j, r, Nil{}), out) : Mp.Step}:
  (buf, raw) = r
  header_item(Mp.head.parse(B.to_string(raw)), Mp.drop(buf, U32.add(j, 4)), out)

def header_checked(big: Bool, buf: B.Bytes, +j: U32, -out: List<&1, Mp.Item>) ->
    {Mp.heads.checked(big, buf, j, out) == append(Mp.heads.checked(big, buf, j, Nil{}), out) : Mp.Step}:
  match big:
    case True{}: {==}
    case False{}: header_cut(j, B.slice(buf, 2, U32.sub(U32.max(j, 2), 2)), out)

def header_wait(r: B.Bytes & U32, -out: List<&1, Mp.Item>) ->
    {Mp.heads.wait(r, out) == append(Mp.heads.wait(r, Nil{}), out) : Mp.Step}:
  (buf, +n) = r
  waiting(U32.is_lt(U32.add(Mp.MAX_HEAD(), 3), n), Mp.Heads{}, buf, out)

def header_hit(r: B.Bytes & Maybe<&2, U32>, -out: List<&1, Mp.Item>) ->
    {Mp.heads.found(r, out) == append(Mp.heads.found(r, Nil{}), out) : Mp.Step}:
  match r:
    case Tuple{buf, None{}}: header_wait(B.length(buf), out)
    case Tuple{buf, Some{+j}}: header_checked(U32.is_lt(Mp.MAX_HEAD(), j), buf, j, out)

def step(st: Mp.Stage, +d: String, +w: U32, buf: B.Bytes, -out: List<&1, Mp.Item>) ->
    {Mp.step(st, d, w, buf, out) == append(Mp.step(st, d, w, buf, Nil{}), out) : Mp.Step}:
  match st:
    case Mp.Pre{}: pre_hit(Mp.search(d, buf), w, out)
    case Mp.Content{}: text_hit(Mp.search(d, buf), w, out)
    case Mp.Heads{}: header_hit(B.find(buf, "\r\n\r\n"), out)
    case Mp.After{}: after_dash(B.starts_with(buf, "--"), out)
    case Mp.End{}: {==}
