import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./pure.bend as Dns
import ./answer-header-proof.bend as Header
import ./answer-record-proof.bend as Record
import ./query-validity-proof.bend as Query
import ./query-readback-proof.bend as Readback
import ./response-roundtrip-proof.bend as Response
import ./answer-bounds-proof.bend as Bounds

# RFC 1035 §7.3: a response with a different transaction ID is not the answer.
law answer_wrong_id_any:
  for +id: U32
  for packet: Bytes.Bytes
  for mismatch: {Header.id.matches(id, Header.msg_id(packet)) == False{} : Bool}
  {Dns.answer(id, packet) == None{} : Maybe<&2, String>}

law answer_requires_valid_header:
  for +id: U32
  for packet: Bytes.Bytes
  for addressed: Header.Delivered(Dns.answer(id, packet))
  Header.HeaderAt(id, Header.start(packet))

law answer_record_requires_in_bounds_a_rdata:
  for +ty: U32
  for +class: U32
  for length: Bytes.Cursor & Maybe<&2, U32>
  for addressed: Record.HasAddress(Dns.rr.len(ty, class, length))
  Record.Rdata(ty, class, length)

law answer_selects_first_in_bounds_a_record:
  for +id: U32
  for packet: Bytes.Bytes
  for addressed: Header.Delivered(Dns.answer(id,packet))
  Bounds.FromHeader(id,Header.start(packet))

# Success never depends on bytes outside the cursor's logical range. The
# packed reader may prefetch the next slot; that value is discarded.
law packet_read_in_bounds:
  for +size: Record.ReadSize
  for cursor: Bytes.Cursor
  for got: Record.ReadWorked(Record.read(size,cursor))
  Record.InBounds(cursor,Record.width(size))

# RFC 1035 §2.3.4: nonempty ASCII labels of at most 63 octets, with at most
# 255 octets on the wire including the terminal zero.
law query_accepts_valid_host_names:
  for id: U32
  for +name: String
  {Query.Made(Dns.query(id,name)) == Query.Valid(name) : Bool}

law query_roundtrip:
  for +id: U32
  for +name: String
  for id16: Readback.Id16(id)
  for valid: {Query.Valid(name) == True{} : Bool}
  {Readback.Read(Dns.query(id,name)) == Some{Dns.Question{id,Dns.strip_dot(name)}} : Maybe<&2,Dns.Question>}

law response_roundtrip:
  for +id: U32
  for +name: String
  for +ip: U32
  for id16: Readback.Id16(id)
  for valid: {Query.Valid(name) == True{} : Bool}
  {Response.Answer(id,Dns.build_response(id,name,ip)) == Some{Dns.dotted(ip)} : Maybe<&2,String>}

def bytes(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{h, t}:
      SCon{Chr{h}, bytes(t)}

def msg(+xs: List<&2, U32>) -> Bytes.Bytes:
  Bytes.from_string(bytes(xs))

# The query's octets, one Char per octet.
def q(m: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{b}:
      Some{Bytes.to_string(b)}

# RFC 1035 §4.1: header (id 0x1234, RD, QDCOUNT 1), QNAME a.bc, QTYPE A, QCLASS IN.
law query_wire:
  {q(Dns.query(4660, "a.bc")) == Some{bytes([18, 52, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1])} : Maybe<&2, String>}

# A fully qualified name (trailing dot) is the same query.
law query_fqdn:
  {q(Dns.query(4660, "a.bc.")) == q(Dns.query(4660, "a.bc")) : Maybe<&2, String>}

# One A answer; its name is a §4.1.4 pointer to the question.
law answer_a:
  {Dns.answer(4660, msg([18, 52, 129, 128, 0, 1, 0, 1, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1, 192, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 93, 184, 216, 34])) == Some{"93.184.216.34"} : Maybe<&2, String>}

# A CNAME before the A record is skipped.
law answer_cname_then_a:
  {Dns.answer(4660, msg([18, 52, 129, 128, 0, 1, 0, 2, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1, 192, 12, 0, 5, 0, 1, 0, 0, 0, 60, 0, 2, 192, 12, 192, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 1, 2, 3, 4])) == Some{"1.2.3.4"} : Maybe<&2, String>}

# §4.1.1: RCODE 3 (name error) has no address.
law answer_nxdomain:
  {Dns.answer(4660, msg([18, 52, 129, 131, 0, 1, 0, 0, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1])) == None{} : Maybe<&2, String>}

# §4.1.1: TC set means the answer was cut; do not trust it.
law answer_truncated:
  {Dns.answer(4660, msg([18, 52, 131, 128, 0, 1, 0, 1, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1, 192, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 93, 184, 216, 34])) == None{} : Maybe<&2, String>}

# QR clear: a query, not a response.
law answer_not_response:
  {Dns.answer(4660, msg([18, 52, 1, 128, 0, 1, 0, 1, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1, 192, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 93, 184, 216, 34])) == None{} : Maybe<&2, String>}

# RDLENGTH beyond the message.
law answer_short_rdata:
  {Dns.answer(4660, msg([18, 52, 129, 128, 0, 1, 0, 1, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1, 192, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 93, 184])) == None{} : Maybe<&2, String>}

law answer_no_a:
  {Dns.answer(4660, msg([18, 52, 129, 128, 0, 1, 0, 0, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1])) == None{} : Maybe<&2, String>}

