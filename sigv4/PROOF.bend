import Base
import ./LAWS.bend as Laws
import ./xml-char-proof.bend as XmlChar
import ./pure.bend as Sigv4
import ./sign-framing-proof.bend as Framing
import ./header-normalization-proof.bend as Header
import ./query-normalization-proof.bend as Query

def Laws.canonical_normalization(service,method,path,q1,q2,a,b,hash,query_edits,header_edits,qs,hs):
  +uri = Sigv4.uri(service,path)
  +p1 = Sigv4.query(q1)
  +a1 = Sigv4.headers(a)
  +a2 = Sigv4.headers(b)
  %Query.query(query_edits,q1,q2,qs) :
    {Sigv4.canonical(service,method,path,q1,a,hash) ==
      method ++ "\n" ++ uri ++ "\n" ++ _ ++ "\n" ++ Sigv4.lines(a2) ++ "\n" ++ String.join(Sigv4.names(a2),";") ++ "\n" ++ hash : String}
  Equal.cong(Header.Fields(),String,(headers =>
    +h = headers
    method ++ "\n" ++ uri ++ "\n" ++ p1 ++ "\n" ++ Sigv4.lines(h) ++ "\n" ++ String.join(Sigv4.names(h),";") ++ "\n" ++ hash),
    a1,a2,Header.headers(header_edits,a,b,hs))

def Laws.string_to_sign_injective(d1, s1, h1, d2, s2, h2, ld1, ls1, ld2, ls2, same):
  +m1 = Sigv4.to_sign(d1, s1, h1)
  +m2 = Sigv4.to_sign(d2, s2, h2)
  Equal.trans(String & (String & String), (d1, (s1, h1)), Framing.recover(m1), (d2, (s2, h2)),
    Equal.sym(String & (String & String), Framing.recover(m1), (d1, (s1, h1)), Framing.recover_exact(d1, s1, h1, ld1, ls1)),
    Equal.trans(String & (String & String), Framing.recover(m1), Framing.recover(m2), (d2, (s2, h2)),
      Equal.cong(String, String & (String & String), Framing.recover, m1, m2, same),
      Framing.recover_exact(d2, s2, h2, ld2, ls2)))

def Laws.xml_decimal_char_exact(c):
  XmlChar.decimal(c)
