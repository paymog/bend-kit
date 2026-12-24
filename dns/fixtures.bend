# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import ./pure.bend as Dns

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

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

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t1(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.str(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # RFC 1035 §4.1: header (id 0x1234, RD, QDCOUNT 1), QNAME a.bc, QTYPE A, QCLASS IN.
    fx("query_wire", show.t1(q(Dns.query(4660, "a.bc"))), show.t1(Some{bytes([18, 52, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1])}))
    # A fully qualified name (trailing dot) is the same query.
    fx("query_fqdn", show.t1(q(Dns.query(4660, "a.bc."))), show.t1(q(Dns.query(4660, "a.bc"))))
    # One A answer; its name is a §4.1.4 pointer to the question.
    fx("answer_a", show.t1(Dns.answer(4660, msg([18, 52, 129, 128, 0, 1, 0, 1, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1, 192, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 93, 184, 216, 34]))), show.t1(Some{"93.184.216.34"}))
    # A CNAME before the A record is skipped.
    fx("answer_cname_then_a", show.t1(Dns.answer(4660, msg([18, 52, 129, 128, 0, 1, 0, 2, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1, 192, 12, 0, 5, 0, 1, 0, 0, 0, 60, 0, 2, 192, 12, 192, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 1, 2, 3, 4]))), show.t1(Some{"1.2.3.4"}))
    # §4.1.1: RCODE 3 (name error) has no address.
    fx("answer_nxdomain", show.t1(Dns.answer(4660, msg([18, 52, 129, 131, 0, 1, 0, 0, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1]))), show.t1(None{}))
    # §4.1.1: TC set means the answer was cut; do not trust it.
    fx("answer_truncated", show.t1(Dns.answer(4660, msg([18, 52, 131, 128, 0, 1, 0, 1, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1, 192, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 93, 184, 216, 34]))), show.t1(None{}))
    # QR clear: a query, not a response.
    fx("answer_not_response", show.t1(Dns.answer(4660, msg([18, 52, 1, 128, 0, 1, 0, 1, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1, 192, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 93, 184, 216, 34]))), show.t1(None{}))
    # RDLENGTH beyond the message.
    fx("answer_short_rdata", show.t1(Dns.answer(4660, msg([18, 52, 129, 128, 0, 1, 0, 1, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1, 192, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 93, 184]))), show.t1(None{}))
    fx("answer_no_a", show.t1(Dns.answer(4660, msg([18, 52, 129, 128, 0, 1, 0, 0, 0, 0, 0, 0, 1, 97, 2, 98, 99, 0, 0, 1, 0, 1]))), show.t1(None{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 9 fixtures")
