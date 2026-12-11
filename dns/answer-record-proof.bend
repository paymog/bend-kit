import Base
import ./pure.bend as D
import ./answer-header-proof.bend as H
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/append-proof.bend as U32Equal

def InBounds(c: Bytes.Cursor, +n: U32) -> Data:
  Bytes.Cursor{b, +pos, +start, +end} = c
  Bytes.Bytes{len, buf} = b
  {Bytes.Cursor.fits(len, pos, start, end, n) == True{} : Bool}

def HasAddress(r: Bytes.Cursor & D.RR) -> Data:
  (c, rr) = r
  match rr:
    case D.RRA{ip}: Unit
    case D.RRBad{}: Empty
    case D.RRSkip{}: Empty

def no.skip(c: Bytes.Cursor, limit: Bytes.CursorLimit, yes: HasAddress(D.rr.data.some(False{}, c, limit))) -> Empty:
  yes

def record.fit(+len: U32, buf: Array<U32>, +pos: U32, +start: U32, +end: U32, +n: U32, a: Bool, ok: Bool,
  inside: {Bytes.Cursor.fits(len, pos, start, end, n) == ok : Bool},
  yes: HasAddress(D.rr.data(a, Bytes.Cursor.region.if(ok, Bytes.Cursor{Bytes.Bytes{len, buf}, pos, start, end}, n)))) ->
  +Sigma<{a == True{} : Bool}, _ => {Bytes.Cursor.fits(len, pos, start, end, n) == True{} : Bool}>:
  match a ok:
    case True{} True{}: ({==}, inside)
    case True{} False{}:
      Empty.absurd(+Sigma<{True{} == True{} : Bool}, _ => {Bytes.Cursor.fits(len, pos, start, end, n) == True{} : Bool}>, yes)
    case False{} False{}:
      Empty.absurd(+Sigma<{False{} == True{} : Bool}, _ => {Bytes.Cursor.fits(len, pos, start, end, n) == True{} : Bool}>, yes)
    case False{} True{}:
      +r = U32.add(pos, n)
      Empty.absurd(+Sigma<{False{} == True{} : Bool}, _ => {Bytes.Cursor.fits(len, pos, start, end, n) == True{} : Bool}>,
        no.skip(Bytes.Cursor{Bytes.Bytes{len, buf}, pos, pos, r}, Bytes.CursorLimit{r, start, end}, yes))

def record.data(+n: U32, +a: Bool, c: Bytes.Cursor, yes: HasAddress(D.rr.data(a, Bytes.Cursor.region(c, n)))) ->
  +Sigma<{a == True{} : Bool}, _ => InBounds(c, n)>:
  Bytes.Cursor{b, +pos, +start, +end} = c
  Bytes.Bytes{+len, buf} = b
  record.fit(len, buf, pos, start, end, n, a, Bytes.Cursor.fits(len, pos, start, end, n), {==}, yes)

def flag(+ty: U32, +cl: U32, +n: U32) -> Bool:
  Bool.and(Bool.and(U32.is_eq(ty, 1), U32.is_eq(cl, 1)), U32.is_eq(n, 4))

def AFields(+ty: U32, +cl: U32, +n: U32) -> Data:
  +Sigma<{ty == 1 : U32}, _ => +Sigma<{cl == 1 : U32}, _ => {n == 4 : U32}>>

def fields(+ty: U32, +cl: U32, +n: U32, +e: {flag(ty, cl, n) == True{} : Bool}) -> AFields(ty, cl, n):
  +a = U32.is_eq(ty, 1)
  +b = U32.is_eq(cl, 1)
  +d = U32.is_eq(n, 4)
  +ab = H.and.left(Bool.and(a, b), d, e)
  (U32Equal.u32_eq_true(ty, 1, H.and.left(a, b, ab)),
   U32Equal.u32_eq_true(cl, 1, H.and.right(a, b, ab)),
   U32Equal.u32_eq_true(n, 4, H.and.right(Bool.and(a, b), d, e)))

def Rdata(+ty: U32, +cl: U32, r: Bytes.Cursor & Maybe<&2, U32>) -> Data:
  (c, m) = r
  match m:
    case None{}: Empty
    case Some{+n}: +Sigma<AFields(ty, cl, n), _ => InBounds(c, n)>

def record.fields(+ty: U32, +cl: U32, +n: U32, +len: U32, +pos: U32, +start: U32, +end: U32,
  h: +Sigma<{flag(ty, cl, n) == True{} : Bool}, _ => {Bytes.Cursor.fits(len, pos, start, end, n) == True{} : Bool}>) ->
  +Sigma<AFields(ty, cl, n), _ => {Bytes.Cursor.fits(len, pos, start, end, n) == True{} : Bool}>:
  (good, range) = h
  (fields(ty, cl, n, good), range)

def record.application(+ty: U32, +cl: U32, +n: U32, c: Bytes.Cursor, yes: HasAddress(D.rr.data(flag(ty, cl, n), Bytes.Cursor.region(c, n)))) ->
  +Sigma<AFields(ty, cl, n), _ => InBounds(c, n)>:
  Bytes.Cursor{b, +pos, +start, +end} = c
  Bytes.Bytes{+len, buf} = b
  record.fields(ty, cl, n, len, pos, start, end,
    record.fit(len, buf, pos, start, end, n, flag(ty, cl, n), Bytes.Cursor.fits(len, pos, start, end, n), {==}, yes))

def record.len(+ty: U32, +cl: U32, r: Bytes.Cursor & Maybe<&2, U32>, yes: HasAddress(D.rr.len(ty, cl, r))) -> Rdata(ty, cl, r):
  (c, m) = r
  match m:
    case None{}: yes
    case Some{+n}: record.application(ty, cl, n, c, yes)

def ReadWorked(r: Bytes.Cursor & Maybe<&2,U32>) -> Data:
  (c,m) = r
  match m:
    case None{}: Empty
    case Some{v}: Unit

def read.flag(~read: Bytes.Bytes -> @+i:U32 -> Bytes.Bytes & Maybe<&2,U32>, ok: Bool, c: Bytes.Cursor, w: U32,
  h: ReadWorked(Bytes.Cursor.read.if(~U32,~read,ok,c,w))) -> {ok == True{} : Bool}:
  match ok:
    case False{}: Empty.absurd({False{} == True{} : Bool},h)
    case True{}: {==}

def read.fits(~read: Bytes.Bytes -> @+i:U32 -> Bytes.Bytes & Maybe<&2,U32>, c: Bytes.Cursor, +w: U32,
  h: ReadWorked(Bytes.Cursor.read(~U32,~read,c,w))) -> InBounds(c,w):
  Bytes.Cursor{b,+pos,+start,+end} = c
  Bytes.Bytes{+len,buf} = b
  read.flag(~read,Bytes.Cursor.fits(len,pos,start,end,w),Bytes.Cursor{Bytes.Bytes{len,buf},pos,start,end},w,h)

type ReadSize is Data:
  Octet{}
  Pair{}
  Word32{}

def width(size: ReadSize) -> U32:
  match size:
    case Octet{}: 1
    case Pair{}: 2
    case Word32{}: 4

def read(size: ReadSize, c: Bytes.Cursor) -> Bytes.Cursor & Maybe<&2,U32>:
  match size:
    case Octet{}: Bytes.Cursor.u8(c)
    case Pair{}: Bytes.Cursor.u16be(c)
    case Word32{}: Bytes.Cursor.u32be(c)

def read.bounded(+size: ReadSize, c: Bytes.Cursor, h: ReadWorked(read(size,c))) -> InBounds(c,width(size)):
  match size:
    case Octet{}: read.fits(~Bytes.get,c,1,h)
    case Pair{}: read.fits(~Bytes.get.u16be,c,2,h)
    case Word32{}: read.fits(~Bytes.get.u32be,c,4,h)

