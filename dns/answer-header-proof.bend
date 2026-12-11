import Base
import ./pure.bend as D
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/bool.bend as B

def value(r: Bytes.Cursor & Maybe<&2, U32>) -> Maybe<&2, U32>:
  (c, m) = r
  m

def id.matches(+id: U32, m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}: False{}
    case Some{got}: U32.is_eq(id, got)

def start(msg: Bytes.Bytes) -> Bytes.Cursor & Maybe<&2, U32>:
  Bytes.Cursor.u16be(Bytes.Cursor.new(msg))

def msg_id(msg: Bytes.Bytes) -> Maybe<&2, U32>:
  value(start(msg))

def wrong.head(+id: U32, r: Bytes.Cursor & Maybe<&2, U32>, diff: {id.matches(id, value(r)) == False{} : Bool}) ->
  {D.head.id(id, r) == None{} : Maybe<&2, String>}:
  (c, m) = r
  match m:
    case None{}: {==}
    case Some{+got}:
      %Equal.sym(Bool, U32.is_eq(id, got), False{}, diff) : {D.head.id.if(_, c) == None{} : Maybe<&2, String>}
      {==}

def wrong_id(+id: U32, msg: Bytes.Bytes, diff: {id.matches(id, msg_id(msg)) == False{} : Bool}) ->
  {D.answer(id, msg) == None{} : Maybe<&2, String>}:
  wrong.head(id, start(msg), diff)

def Delivered(m: Maybe<&2, String>) -> Data:
  match m:
    case None{}: Empty
    case Some{ip}: Unit

def and.left(a: Bool, +b: Bool, e: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: e

def and.right(a: Bool, +b: Bool, e: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: e
    case False{}: Empty.absurd({b == True{} : Bool}, B.false_ne_true(e))

def QR(+f: U32) -> Bool: U32.is_eq(U32.and(f, 32768), 32768)
def Opcode(+f: U32) -> Bool: U32.is_eq(U32.and(f, 30720), 0)
def NotTruncated(+f: U32) -> Bool: U32.is_eq(U32.and(f, 512), 0)
def NoError(+f: U32) -> Bool: U32.is_eq(U32.and(f, 15), 0)

def FlagBits(+f: U32) -> Data:
  +Sigma<{QR(f) == True{} : Bool}, _ => +Sigma<{Opcode(f) == True{} : Bool}, _ =>
    +Sigma<{NotTruncated(f) == True{} : Bool}, _ => {NoError(f) == True{} : Bool}>>>

def observed(+f: U32, +e: {D.flags.ok(f) == True{} : Bool}) -> FlagBits(f):
  +first = Bool.and(QR(f), Opcode(f))
  +second = Bool.and(NotTruncated(f), NoError(f))
  +a = and.left(first, second, e)
  +b = and.right(first, second, e)
  (and.left(QR(f), Opcode(f), a), and.right(QR(f), Opcode(f), a),
    and.left(NotTruncated(f), NoError(f), b), and.right(NotTruncated(f), NoError(f), b))

def ObservedFlags(m: Maybe<&2, U32>) -> Data:
  match m:
    case None{}: Empty
    case Some{f}: FlagBits(f)

def flags.if(+f: U32, c: Bytes.Cursor, flag: Bool, e: {D.flags.ok(f) == flag : Bool}, h: Delivered(D.head.flags.if(flag, c))) -> FlagBits(f):
  match flag:
    case False{}: Empty.absurd(FlagBits(f), h)
    case True{}: observed(f, e)

def flags(r: Bytes.Cursor & Maybe<&2, U32>, h: Delivered(D.head.flags(r))) -> ObservedFlags(value(r)):
  (c, m) = r
  match m:
    case None{}: h
    case Some{+f}: flags.if(f, c, D.flags.ok(f), {==}, h)

def HeaderAt(+id: U32, r: Bytes.Cursor & Maybe<&2, U32>) -> Data:
  (c, m) = r
  +Sigma<{id.matches(id, m) == True{} : Bool}, _ => ObservedFlags(value(Bytes.Cursor.u16be(c)))>

def id.checked(+id: U32, +got: U32, c: Bytes.Cursor, match_id: Bool, e: {U32.is_eq(id, got) == match_id : Bool}, h: Delivered(D.head.id.if(match_id, c))) ->
  HeaderAt(id, (c, Some{got})):
  match match_id:
    case False{}: Empty.absurd(HeaderAt(id, (c, Some{got})), h)
    case True{}: (e, flags(Bytes.Cursor.u16be(c), h))

def header(+id: U32, r: Bytes.Cursor & Maybe<&2, U32>, h: Delivered(D.head.id(id, r))) -> HeaderAt(id, r):
  (c, m) = r
  match m:
    case None{}: Empty.absurd(HeaderAt(id, (c, None{})), h)
    case Some{+got}: id.checked(id, got, c, U32.is_eq(id, got), {==}, h)

def answer_header(+id: U32, msg: Bytes.Bytes, h: Delivered(D.answer(id, msg))) -> HeaderAt(id, start(msg)):
  header(id, start(msg), h)
