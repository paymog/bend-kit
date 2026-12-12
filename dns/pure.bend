# Pure DNS codec and host lookup model.
import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# Query
# -----

def label.ok(+l: String) -> Bool:
  +n = String.length(l)
  Bool.and(Nat.is_lt(0n, n), Nat.is_le(n, 63n))

def label.ascii(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      Bool.and(U32.is_lt(c, 128), label.ascii(t))

def labels.ok(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+l, t}:
      Bool.and(Bool.and(label.ok(l), label.ascii(l)), labels.ok(t))

# QNAME's length without its final zero octet. Keep the sum exact even
# for input far larger than the wire limit.
def labels.len(xs: List<&2, String>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{l, t}: Nat.add(1n+String.length(l), labels.len(t))

# Stream label fragments through the same word accumulator as Bytes.from.go.
type Pack is Type:
  Pack{buf: Array<U32>, i: U32, word: U32}

def pack.byte(p: Pack, +c: U32) -> Pack:
  Pack{a, +i, +w} = p
  +next = ((w >> 8n) .|. (Bytes.b8(c) << 24n) : U32)
  +full = U32.is_eq((i .&. 3 : U32), 3)
  Pack{Bytes.flush(full, a, (i >> 2n : U32), next), (i + 1 : U32), Bool.pick(U32, full, 0, next)}

def pack.chars(s: String, p: Pack) -> Pack:
  match s:
    case SNil{}: p
    case SCon{Chr{c}, t}: pack.chars(t, pack.byte(p, c))

def pack.close(p: Pack) -> Array<U32>:
  Pack{a, i, w} = p
  Bytes.from.go("", a, i, w)

def pack.finish(s: String, p: Pack) -> Array<U32>:
  pack.close(pack.chars(s, p))

def query.tail() -> String:
  "\u{0}\u{0}\u{1}\u{0}\u{1}"

def query.fixed() -> String:
  "\u{1}\u{0}\u{0}\u{1}\u{0}\u{0}\u{0}\u{0}\u{0}\u{0}"

def labels.pack(xs: List<&2, String>, p: Pack, last: String) -> Array<U32>:
  match xs:
    case Nil{}: pack.finish(last, p)
    case Con{+l, t}: labels.pack(t, pack.chars(l, pack.byte(p, U32.from_nat(String.length(l)))), last)

def packet.buffer(+id: U32, xs: List<&2, String>, +n: U32, fixed: String, last: String) -> Bytes.Bytes:
  p = pack.byte(Pack{Bytes.alloc(n), 0, 0}, U32.shrn(id, 8n))
  p = pack.byte(p, id)
  p = pack.chars(fixed, p)
  Bytes.Bytes{n, labels.pack(xs, p, last)}

def query.buffer(id: U32, xs: List<&2, String>, n: U32) -> Bytes.Bytes:
  packet.buffer(id, xs, n, query.fixed(), query.tail())

def query.if(+id: U32, xs: List<&2, String>, size: Nat, ok: Bool) -> Maybe<&1, Bytes.Bytes>:
  match ok:
    case False{}: None{}
    case True{}: Some{query.buffer(id, xs, U32.from_nat(Nat.add(17n, size)))}

# §2.3.4: a name is at most 255 octets in wire form, its final zero octet included.
def query.labels(id: U32, +xs: List<&2, String>) -> Maybe<&1, Bytes.Bytes>:
  +size = labels.len(xs)
  query.if(id, xs, size, Bool.and(labels.ok(xs), Nat.is_le(size, 254n)))

def strip_dot.if(+s: String, dot: Bool) -> String:
  match dot:
    case True{}:
      String.reverse(String.drop(String.reverse(s), 1n))
    case False{}:
      s

def strip_dot(+s: String) -> String:
  strip_dot.if(s, String.ends_with(s, "."))

# RFC 1035 §4.1: a standard query for the A record of name.
def query(id: U32, name: String) -> Maybe<&1, Bytes.Bytes>:
  query.labels(id, String.split(strip_dot(name), '.'))

# One uncompressed A/IN question, as emitted by query.
type Question is Data:
  Question{id: U32, name: String}

type QuestionPart is Data:
  QuestionPart{label: String, rest: String}

def query.read.cons(h: Char, part: Maybe<&2, QuestionPart>) -> Maybe<&2, QuestionPart>:
  match part:
    case None{}: None{}
    case Some{QuestionPart{label, rest}}: Some{QuestionPart{SCon{h, label}, rest}}

def query.read.label(n: Nat, s: String) -> Maybe<&2, QuestionPart>:
  match n s:
    case 0n text: Some{QuestionPart{SNil{}, text}}
    case 1n+p SNil{}: None{}
    case 1n+p SCon{h, t}: query.read.cons(h, query.read.label(p, t))

def query.read.push(label: String, m: Maybe<&2, List<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match m:
    case None{}: None{}
    case Some{labels}: Some{Con{label, labels}}

def query.read.finish(ok: Bool) -> Maybe<&2, List<&2, String>>:
  match ok:
    case False{}: None{}
    case True{}: Some{Nil{}}

def query.read.ascii(label: String, rest: String, ok: Bool, next: String -> Maybe<&2, List<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match ok:
    case False{}: None{}
    case True{}: query.read.push(label, next(rest))

def query.read.part(m: Maybe<&2, QuestionPart>, next: String -> Maybe<&2, List<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match m:
    case None{}: None{}
    case Some{QuestionPart{+label, rest}}: query.read.ascii(label, rest, label.ascii(label), next)

def query.read.width(+n: U32, +s: String, zero: Bool, bound: Bool, next: String -> Maybe<&2, List<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match zero bound:
    case True{} lim: query.read.finish(String.eq(s, "\u{0}\u{1}\u{0}\u{1}"))
    case False{} False{}: None{}
    case False{} True{}: query.read.part(query.read.label(U32.to_nat(n), s), next)

def query.read.labels(fuel: Nat, s: String) -> Maybe<&2, List<&2, String>>:
  match fuel s:
    case 0n t: None{}
    case 1n+p SNil{}: None{}
    case 1n+p SCon{Chr{+width}, +rest}:
      query.read.width(width, rest, U32.is_eq(width, 0), U32.is_le(width, 63), t => query.read.labels(p, t))

def name.join.rest(labels: List<&2, String>) -> String:
  match labels:
    case Nil{}: ""
    case Con{label, rest}: SCon{'.', label ++ name.join.rest(rest)}

def name.join(labels: List<&2, String>) -> String:
  match labels:
    case Nil{}: ""
    case Con{label, rest}: label ++ name.join.rest(rest)

def query.read.result(id: U32, m: Maybe<&2, List<&2, String>>) -> Maybe<&2, Question>:
  match m:
    case None{}: None{}
    case Some{Nil{}}: None{}
    case Some{Con{label, tail}}: Some{Question{id, name.join(Con{label, tail})}}

def query.read.body(+id: U32, +s: String, ok: Bool) -> Maybe<&2, Question>:
  match ok:
    case False{}: None{}
    case True{}: query.read.result(id, query.read.labels(128n, String.drop(s, 10n)))

def query.read.low(+hi: U32, s: String) -> Maybe<&2, Question>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{lo}, +rest}:
      query.read.body(((hi << 8n) .|. lo : U32), rest, String.starts_with(rest, query.fixed()))

def query.read.text(s: String) -> Maybe<&2, Question>:
  match s:
    case SNil{}: None{}
    case SCon{Chr{hi}, t}: query.read.low(hi, t)

def query.read.packet(ok: Bool, packet: Bytes.Bytes) -> Maybe<&2, Question>:
  match ok:
    case False{}: None{}
    case True{}: query.read.text(Bytes.to_string(packet))

def read_query(packet: Bytes.Bytes) -> Maybe<&2, Question>:
  Bytes.Bytes{+len, buf} = packet
  query.read.packet(U32.is_le(len, 271), Bytes.Bytes{len, buf})

def response.fixed() -> String:
  "\u{81}\u{80}\u{0}\u{1}\u{0}\u{1}\u{0}\u{0}\u{0}\u{0}"

def response.rdata(+ip: U32) -> String:
  SCon{Chr{U32.shrn(ip, 24n)}, SCon{Chr{U32.shrn(ip, 16n)}, SCon{Chr{U32.shrn(ip, 8n)}, SCon{Chr{ip}, SNil{}}}}}

def response.tail(+ip: U32) -> String:
  query.tail() ++ "\u{c0}\u{c}\u{0}\u{1}\u{0}\u{1}\u{0}\u{0}\u{0}\u{0}\u{0}\u{4}" ++ response.rdata(ip)

def response.if(id: U32, xs: List<&2, String>, size: Nat, ip: U32, ok: Bool) -> Maybe<&1, Bytes.Bytes>:
  match ok:
    case False{}: None{}
    case True{}: Some{packet.buffer(id, xs, U32.from_nat(Nat.add(33n, size)), response.fixed(), response.tail(ip))}

# Echo a valid question and attach one A/IN answer with TTL zero.
def build_response(id: U32, name: String, ip: U32) -> Maybe<&1, Bytes.Bytes>:
  +xs = String.split(strip_dot(name), '.')
  +size = labels.len(xs)
  response.if(id, xs, size, ip, Bool.and(labels.ok(xs), Nat.is_le(size, 254n)))

# Answer
# ------

# One step through a name: continue at the next label or stop after the name.
type Step is Data:
  Go{}
  Stop{ok: Bool}

def name.advance(stop: Bool, r: Bytes.Cursor & Bool) -> Bytes.Cursor & Step:
  (c, ok) = r
  match ok:
    case False{}:
      (c, Stop{False{}})
    case True{}:
      (c, Bool.pick(Step, stop, Stop{True{}}, Go{}))

# §4.1.4: zero terminates, 192..255 starts a pointer, 64..191 is reserved.
def name.label(ok: Bool, c: Bytes.Cursor, l: U32) -> Bytes.Cursor & Step:
  match ok:
    case False{}:
      (c, Stop{False{}})
    case True{}:
      name.advance(False{}, Bytes.Cursor.skip(c, l))

def name.pointer(pointer: Bool, +l: U32, c: Bytes.Cursor) -> Bytes.Cursor & Step:
  match pointer:
    case True{}:
      name.advance(True{}, Bytes.Cursor.skip(c, 1))
    case False{}:
      name.label(U32.is_lt(l, 64), c, l)

def name.step.zero(+l: U32, c: Bytes.Cursor, zero: Bool) -> Bytes.Cursor & Step:
  match zero:
    case True{}: (c, Stop{True{}})
    case False{}: name.pointer(U32.is_le(192, l), l, c)

def name.step.of(+l: U32, c: Bytes.Cursor) -> Bytes.Cursor & Step:
  name.step.zero(l,c,U32.is_eq(l,0))

def name.step(r: Bytes.Cursor & Maybe<&2, U32>) -> Bytes.Cursor & Step:
  (c, m) = r
  match m:
    case None{}:
      (c, Stop{False{}})
    case Some{l}:
      name.step.of(l, c)

def name.walk(fuel: Nat, r: Bytes.Cursor & Step) -> Bytes.Cursor & Bool:
  match fuel:
    case 0n:
      (c, s) = r
      (c, False{})
    case 1n+f:
      (c, s) = r
      match s:
        case Stop{ok}:
          (c, ok)
        case Go{}:
          name.walk(f, name.step(Bytes.Cursor.u8(c)))

# §2.3.4: a name is at most 255 octets, so retain the 128-step limit.
def name.skip(c: Bytes.Cursor) -> Bytes.Cursor & Bool:
  name.walk(128n, name.step(Bytes.Cursor.u8(c)))

type RR is Data:
  RRBad{}
  RRA{ip: String}
  RRSkip{}

def dotted(+ip: U32) -> String:
  U32.show(U32.shrn(ip, 24n)) ++ "." ++ U32.show(Bytes.b8(U32.shrn(ip, 16n))) ++ "." ++ U32.show(Bytes.b8(U32.shrn(ip, 8n))) ++ "." ++ U32.show(Bytes.b8(ip))

def rr.a(limit: Bytes.CursorLimit, r: Bytes.Cursor & Maybe<&2, U32>) -> Bytes.Cursor & RR:
  (c, m) = r
  match m:
    case None{}:
      (Bytes.Cursor.leave(c, limit), RRBad{})
    case Some{ip}:
      (Bytes.Cursor.leave(c, limit), RRA{dotted(ip)})

def rr.data.some(a: Bool, c: Bytes.Cursor, limit: Bytes.CursorLimit) -> Bytes.Cursor & RR:
  match a:
    case True{}:
      rr.a(limit, Bytes.Cursor.u32be(c))
    case False{}:
      (Bytes.Cursor.leave(c, limit), RRSkip{})

# Bound RDATA in the original packed buffer, then resume after the entire region.
def rr.data(a: Bool, r: Bytes.Cursor & Maybe<&1, Bytes.CursorLimit>) -> Bytes.Cursor & RR:
  (c, m) = r
  match m:
    case None{}:
      (c, RRBad{})
    case Some{limit}:
      rr.data.some(a, c, limit)

def rr.len(+ty: U32, +cl: U32, r: Bytes.Cursor & Maybe<&2, U32>) -> Bytes.Cursor & RR:
  (c, m) = r
  match m:
    case None{}:
      (c, RRBad{})
    case Some{+len}:
      rr.data(Bool.and(Bool.and(U32.is_eq(ty, 1), U32.is_eq(cl, 1)), U32.is_eq(len, 4)), Bytes.Cursor.region(c, len))

def rr.ttl(+ty: U32, +cl: U32, r: Bytes.Cursor & Bool) -> Bytes.Cursor & RR:
  (c, ok) = r
  match ok:
    case False{}:
      (c, RRBad{})
    case True{}:
      rr.len(ty, cl, Bytes.Cursor.u16be(c))

def rr.cl(+ty: U32, r: Bytes.Cursor & Maybe<&2, U32>) -> Bytes.Cursor & RR:
  (c, m) = r
  match m:
    case None{}:
      (c, RRBad{})
    case Some{cl}:
      rr.ttl(ty, cl, Bytes.Cursor.skip(c, 4))

def rr.ty(r: Bytes.Cursor & Maybe<&2, U32>) -> Bytes.Cursor & RR:
  (c, m) = r
  match m:
    case None{}:
      (c, RRBad{})
    case Some{ty}:
      rr.cl(ty, Bytes.Cursor.u16be(c))

def rr.name(r: Bytes.Cursor & Bool) -> Bytes.Cursor & RR:
  (c, ok) = r
  match ok:
    case False{}:
      (c, RRBad{})
    case True{}:
      rr.ty(Bytes.Cursor.u16be(c))

# §4.1.3: NAME, TYPE, CLASS, TTL, RDLENGTH, RDATA.
def rr(c: Bytes.Cursor) -> Bytes.Cursor & RR:
  rr.name(name.skip(c))

# fuel = records left. The first A record wins; CNAMEs before it are skipped.
def answers.scan(fuel: Nat, r: Bytes.Cursor & RR) -> Maybe<&2, String>:
  match fuel:
    case 0n:
      None{}
    case 1n+f:
      (c, x) = r
      match x:
        case RRBad{}:
          None{}
        case RRA{ip}:
          Some{ip}
        case RRSkip{}:
          answers.scan(f, rr(c))

# QTYPE and QCLASS follow the name.
def question.end(r: Bytes.Cursor & Bool) -> Bytes.Cursor & Bool:
  (c, ok) = r
  match ok:
    case False{}:
      (c, False{})
    case True{}:
      Bytes.Cursor.skip(c, 4)

def questions(fuel: Nat, r: Bytes.Cursor & Bool) -> Bytes.Cursor & Bool:
  match fuel:
    case 0n:
      r
    case 1n+f:
      (c, ok) = r
      match ok:
        case False{}:
          (c, False{})
        case True{}:
          questions(f, question.end(name.skip(c)))

def body.go(+an: U32, r: Bytes.Cursor & Bool) -> Maybe<&2, String>:
  (c, ok) = r
  match ok:
    case False{}:
      None{}
    case True{}:
      answers.scan(U32.to_nat(an), rr(c))

# The header ends with NSCOUNT and ARCOUNT; questions follow.
def body.an(+qd: U32, r: Bytes.Cursor & Maybe<&2, U32>) -> Maybe<&2, String>:
  (c, m) = r
  match m:
    case None{}:
      None{}
    case Some{an}:
      body.go(an, questions(U32.to_nat(qd), Bytes.Cursor.skip(c, 4)))

def body.qd(r: Bytes.Cursor & Maybe<&2, U32>) -> Maybe<&2, String>:
  (c, m) = r
  match m:
    case None{}:
      None{}
    case Some{qd}:
      body.an(qd, Bytes.Cursor.u16be(c))

# §4.1.1: QR set, opcode QUERY, not truncated, RCODE 0.
def flags.ok(+f: U32) -> Bool:
  Bool.and(Bool.and(U32.is_eq(U32.and(f, 32768), 32768), U32.is_eq(U32.and(f, 30720), 0)), Bool.and(U32.is_eq(U32.and(f, 512), 0), U32.is_eq(U32.and(f, 15), 0)))

def head.flags.if(ok: Bool, c: Bytes.Cursor) -> Maybe<&2, String>:
  match ok:
    case False{}:
      None{}
    case True{}:
      body.qd(Bytes.Cursor.u16be(c))

def head.flags(r: Bytes.Cursor & Maybe<&2, U32>) -> Maybe<&2, String>:
  (c, m) = r
  match m:
    case None{}:
      None{}
    case Some{f}:
      head.flags.if(flags.ok(f), c)

def head.id.if(ok: Bool, c: Bytes.Cursor) -> Maybe<&2, String>:
  match ok:
    case False{}:
      None{}
    case True{}:
      head.flags(Bytes.Cursor.u16be(c))

def head.id(+id: U32, r: Bytes.Cursor & Maybe<&2, U32>) -> Maybe<&2, String>:
  (c, m) = r
  match m:
    case None{}:
      None{}
    case Some{got}:
      head.id.if(U32.is_eq(id, got), c)

# The IPv4 address the response gives for the query with this id.
def answer(id: U32, msg: Bytes.Bytes) -> Maybe<&2, String>:
  head.id(id, Bytes.Cursor.u16be(Bytes.Cursor.new(msg)))

# resolv.conf
# -----------

def nameservers.add(+line: String, rest: List<&2, String>, hit: Bool) -> List<&2, String>:
  match hit:
    case False{}:
      rest
    case True{}:
      Con{String.trim(String.drop(line, 10n)), rest}

def nameservers.go(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+line, t}:
      nameservers.add(line, nameservers.go(t), String.starts_with(line, "nameserver"))

# Every nameserver line, in file order.
def nameservers(conf: String) -> List<&2, String>:
  nameservers.go(String.lines(conf))

def nameserver.first(xs: List<&2, String>) -> Maybe<&2, String>:
  match xs:
    case Nil{}:
      None{}
    case Con{n, t}:
      Some{n}

# The first nameserver line of a resolv.conf.
def nameserver(conf: String) -> Maybe<&2, String>:
  nameserver.first(nameservers(conf))

def list.append(xs: List<&2, String>, ys: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      ys
    case Con{+h, t}:
      h <> list.append(t, ys)

def list.one(+x: String) -> List<&2, String>:
  x <> Nil{}

def list.any(+xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+_, +_}:
      True{}

def list.first(xs: List<&2, String>) -> Maybe<&2, String>:
  match xs:
    case Nil{}:
      None{}
    case Con{+h, t}:
      Some{h}

def ipv4.go(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+c}, t}:
      Bool.and(Bool.or(U32.is_eq(c, 46), Bool.and(U32.is_le(48, c), U32.is_le(c, 57))), ipv4.go(t))

# Digits and dots; TCP.connect rejects anything else that is not an address.
def ipv4(+s: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(s)), ipv4.go(s))

def ipv6.ch(+c: U32) -> Bool:
  Bool.or(
    Bool.and(U32.is_le(48, c), U32.is_le(c, 57)),
    Bool.or(
      Bool.and(U32.is_le(97, c), U32.is_le(c, 102)),
      Bool.and(U32.is_le(65, c), U32.is_le(c, 70))))

def ipv6.go(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+c}, t}:
      Bool.and(Bool.or(U32.is_eq(c, 58), ipv6.ch(c)), ipv6.go(t))

def ipv6.has(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{+c}, t}:
      Bool.or(U32.is_eq(c, 58), ipv6.has(t))

# Bracket-free IPv6 text; connect validates the address.
def ipv6(+s: String) -> Bool:
  Bool.and(Bool.and(Bool.not(String.is_empty(s)), ipv6.has(s)), ipv6.go(s))

def ip(+s: String) -> Bool:
  Bool.or(ipv4(s), ipv6(s))

def hosts.on_line(+name: String, ns: List<&2, String>) -> Bool:
  match ns:
    case Nil{}:
      False{}
    case Con{+n, t}:
      Bool.or(String.eq(String.to_lower(n), name), hosts.on_line(name, t))

def hosts.line.all(+name: String, xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+addr, ns}:
      Bool.pick(List<&2, String>, Bool.and(ip(addr), hosts.on_line(name, ns)), list.one(addr), Nil{})

def hosts.sp(+c: U32, tab: Bool) -> U32:
  match tab:
    case True{}:
      32
    case False{}:
      c

def hosts.flat(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{Chr{+c}, t}:
      SCon{Chr{hosts.sp(c, U32.is_eq(c, 9))}, hosts.flat(t)}

def hosts.scan.all(xs: List<&2, String>, +name: String, acc: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      acc
    case Con{+line, t}:
      hosts.scan.all(t, name,
        list.append(acc, hosts.line.all(name, String.split(hosts.flat(line), ' '))))

# Every address for name in an /etc/hosts file. The name is already lowercase.
def hosts.all(+name: String, text: String) -> List<&2, String>:
  hosts.scan.all(String.lines(text), name, Nil{})

# First address for name in an /etc/hosts file. The name is already lowercase.
def hosts(+name: String, text: String) -> Maybe<&2, String>:
  list.first(hosts.all(name, text))

def lookup.split(+s: String) -> List<&2, String>:
  List.filter(~String, ~(n => Bool.not(String.is_empty(n))), String.split(s, Chr{0}))

# Literals and localhost without the OS (for laws and fast paths).
def resolve.literal.all(+host: String) -> List<&2, String>:
  Bool.pick(List<&2, String>, ip(host), list.one(host),
    Bool.pick(List<&2, String>, String.eq(host, "localhost"),
      ["::1", "127.0.0.1"], Nil{}))

def resolve.literal(+host: String) -> Maybe<&2, String>:
  list.first(resolve.literal.all(host))

