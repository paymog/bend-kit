# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./pure.bend as Sigv4
import ./xml.bend as Xml

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

type XmlObject is Data:
  XmlObject{key: String, size: Nat, etag: String, modified: String}

def xml_object(key: String, size: Nat, etag: String, modified: String) -> XmlObject:
  XmlObject{key, size, etag, modified}

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t3(v: Xml.Leaf) -> String:
  match v:
    case Xml.Leaf{x0, x1, x2}:
      "Leaf{" ++ show.str(x0) ++ ", " ++ show.str(x1) ++ ", " ++ show.str(x2) ++ "}"

def show.t2.go(xs: List<&2, Xml.Leaf>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t3(h) ++ " " ++ show.t2.go(t)

def show.t2(xs: List<&2, Xml.Leaf>) -> String:
  "[" ++ show.t2.go(xs)

def show.t1(m: Maybe<&2, List<&2, Xml.Leaf>>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t2(x) ++ "}"

def show.t5(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ U32.show(x) ++ "}"

def show.t4.go(xs: List<&2, Maybe<&2, U32>>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t5(h) ++ " " ++ show.t4.go(t)

def show.t4(xs: List<&2, Maybe<&2, U32>>) -> String:
  "[" ++ show.t4.go(xs)

def show.t6(p: String & String) -> String:
  (a, b) = p
  "(" ++ show.str(a) ++ ", " ++ show.str(b) ++ ")"

def show.t10(v: XmlObject) -> String:
  match v:
    case XmlObject{x0, x1, x2, x3}:
      "XmlObject{" ++ show.str(x0) ++ ", " ++ Nat.show(x1) ++ ", " ++ show.str(x2) ++ ", " ++ show.str(x3) ++ "}"

def show.t9.go(xs: List<&2, XmlObject>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t10(h) ++ " " ++ show.t9.go(t)

def show.t9(xs: List<&2, XmlObject>) -> String:
  "[" ++ show.t9.go(xs)

def show.t11.go(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.str(h) ++ " " ++ show.t11.go(t)

def show.t11(xs: List<&2, String>) -> String:
  "[" ++ show.t11.go(xs)

def show.t12(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.str(x) ++ "}"

def show.t8(v: Xml.Page<XmlObject>) -> String:
  match v:
    case Xml.Page{x0, x1, x2}:
      "Page{" ++ show.t9(x0) ++ ", " ++ show.t11(x1) ++ ", " ++ show.t12(x2) ++ "}"

def show.t7(m: Maybe<&2, Xml.Page<XmlObject>>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t8(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # AWS SigV4 test suite (aws-sig-v4-test-suite, as mirrored in mongodb/libmongocrypt kms-message):
    # Region us-east-1, service "service", date 20150830T123600Z. These pin the canonical
    # requests (.creq); check.bend pins the signatures, which need HMAC.
    fx("get_vanilla_creq", Sigv4.canonical("service", "GET", "/", "", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/\n\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("get_vanilla_query_order_key_case_creq", Sigv4.canonical("service", "GET", "/", "Param2=value2&Param1=value1", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/\nParam1=value1&Param2=value2\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("get_vanilla_query_order_value_creq", Sigv4.canonical("service", "GET", "/", "Param1=value2&Param1=value1", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/\nParam1=value1&Param1=value2\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("get_vanilla_query_unreserved_creq", Sigv4.canonical("service", "GET", "/", "-._~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz=-._~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/\n-._~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz=-._~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("get_vanilla_utf8_query_creq", Sigv4.canonical("service", "GET", "/", "ሴ=bar", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/\n%E1%88%B4=bar\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("get_vanilla_empty_query_key_creq", Sigv4.canonical("service", "GET", "/", "Param1=value1", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/\nParam1=value1\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("get_unreserved_creq", Sigv4.canonical("service", "GET", "/-._~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz", "", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/-._~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz\n\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("get_utf8_creq", Sigv4.canonical("service", "GET", "/ሴ", "", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/%E1%88%B4\n\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("get_header_value_trim_creq", Sigv4.canonical("service", "GET", "/", "", [("Host", "example.amazonaws.com"), ("My-Header1", " value1"), ("My-Header2", " \"a   b   c\""), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/\n\nhost:example.amazonaws.com\nmy-header1:value1\nmy-header2:\"a b c\"\nx-amz-date:20150830T123600Z\n\nhost;my-header1;my-header2;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("get_space_creq", Sigv4.canonical("service", "GET", "/example space/", "", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/example%20space/\n\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("get_slash_creq", Sigv4.canonical("service", "GET", "//", "", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/\n\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("get_slash_dot_slash_creq", Sigv4.canonical("service", "GET", "/./", "", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/\n\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("post_vanilla_query_creq", Sigv4.canonical("service", "POST", "/", "Param1=value1", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "POST\n/\nParam1=value1\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\nhost;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    fx("post_x_www_form_urlencoded_creq", Sigv4.canonical("service", "POST", "/", "", [("Content-Type", "application/x-www-form-urlencoded"), ("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z")], "9095672bbd1f56dfc5b65f3e153adc8731a4a654192329106275f4c7b24d0b6e"), "POST\n/\n\ncontent-type:application/x-www-form-urlencoded\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\n\ncontent-type;host;x-amz-date\n9095672bbd1f56dfc5b65f3e153adc8731a4a654192329106275f4c7b24d0b6e")
    fx("post_sts_header_before_creq", Sigv4.canonical("service", "POST", "/", "", [("Host", "example.amazonaws.com"), ("X-Amz-Date", "20150830T123600Z"), ("X-Amz-Security-Token", "AQoDYXdzEPT//////////wEXAMPLEtc764bNrC9SAPBSM22wDOk4x4HIZ8j4FZTwdQWLWsKWHGBuFqwAeMicRXmxfpSPfIeoIYRqTflfKD8YUuwthAx7mSEI/qkPpKPi/kMcGdQrmGdeehM4IC1NtBmUpp2wUE8phUZampKsburEDy0KPkyQDYwT7WZ0wq5VSXDvp75YU9HFvlRd8Tx6q6fE8YQcHNVXAkiY9q6d+xo0rKwT38xVqr7ZD0u0iPPkUL64lIZbqBAz+scqKmlzm8FDrypNC9Yjc8fPOLn9FX9KSYvKTr4rvx3iSIlTJabIQwj2ICCR/oLxBA==")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "POST\n/\n\nhost:example.amazonaws.com\nx-amz-date:20150830T123600Z\nx-amz-security-token:AQoDYXdzEPT//////////wEXAMPLEtc764bNrC9SAPBSM22wDOk4x4HIZ8j4FZTwdQWLWsKWHGBuFqwAeMicRXmxfpSPfIeoIYRqTflfKD8YUuwthAx7mSEI/qkPpKPi/kMcGdQrmGdeehM4IC1NtBmUpp2wUE8phUZampKsburEDy0KPkyQDYwT7WZ0wq5VSXDvp75YU9HFvlRd8Tx6q6fE8YQcHNVXAkiY9q6d+xo0rKwT38xVqr7ZD0u0iPPkUL64lIZbqBAz+scqKmlzm8FDrypNC9Yjc8fPOLn9FX9KSYvKTr4rvx3iSIlTJabIQwj2ICCR/oLxBA==\n\nhost;x-amz-date;x-amz-security-token\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    # S3 (docs.aws.amazon.com/AmazonS3/latest/API/sig-v4-header-based-auth.html and
    # sigv4-query-string-auth.html): examplebucket, us-east-1, 20130524T000000Z. S3 signs x-amz-content-sha256.
    fx("s3_lifecycle_creq", Sigv4.canonical("s3", "GET", "/", "lifecycle", [("host", "examplebucket.s3.amazonaws.com"), ("x-amz-content-sha256", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), ("x-amz-date", "20130524T000000Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/\nlifecycle=\nhost:examplebucket.s3.amazonaws.com\nx-amz-content-sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\nx-amz-date:20130524T000000Z\n\nhost;x-amz-content-sha256;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    # Out of order on the wire; canonical order is by key.
    fx("s3_list_creq", Sigv4.canonical("s3", "GET", "/", "prefix=J&max-keys=2", [("host", "examplebucket.s3.amazonaws.com"), ("x-amz-content-sha256", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), ("x-amz-date", "20130524T000000Z")], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "GET\n/\nmax-keys=2&prefix=J\nhost:examplebucket.s3.amazonaws.com\nx-amz-content-sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\nx-amz-date:20130524T000000Z\n\nhost;x-amz-content-sha256;x-amz-date\ne3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    # The session token joins the signed query in key order, encoded.
    fx("presign_token_query", Sigv4.presign.query("AK", "t+/=", "20130524/us-east-1/s3/aws4_request", "20130524T000000Z", 60, "b=1"), "X-Amz-Algorithm=AWS4-HMAC-SHA256&X-Amz-Credential=AK%2F20130524%2Fus-east-1%2Fs3%2Faws4_request&X-Amz-Date=20130524T000000Z&X-Amz-Expires=60&X-Amz-Security-Token=t%2B%2F%3D&X-Amz-SignedHeaders=host&b=1")
    # Canonical URI and query: S3 keeps dot and empty segments; other services encode wire escapes twice.
    # Duplicate query keys stay, ordered by value.
    fx("uri_s3_as_sent", Sigv4.uri("s3", "/a//b/./c/../d"), "/a//b/./c/../d")
    fx("uri_s3_reencodes", Sigv4.uri("s3", "/my key/%e1%88%b4%2F+.txt"), "/my%20key/%E1%88%B4%2F%2B.txt")
    fx("uri_s3_raw_utf8", Sigv4.uri("s3", "/ሴ"), "/%E1%88%B4")
    fx("uri_dots", Sigv4.uri("service", "//a/./b/../c/"), "/a/c/")
    fx("uri_dots_pop_all", Sigv4.uri("service", "/example1/example2/../.."), "/")
    fx("uri_non_s3_wire_escape", Sigv4.uri("lambda", "/2015-03-31/functions/arn%3Aaws%3Alambda/invocations"), "/2015-03-31/functions/arn%253Aaws%253Alambda/invocations")
    fx("uri_empty", Sigv4.uri("s3", ""), "/")
    fx("query_dup_keys", Sigv4.query("Param1=value2&Param1=Value1&&a"), "Param1=Value1&Param1=value2&a=")
    fx("query_value_eq", Sigv4.query("k=a=b&j=%7e%20"), "j=~%20&k=a%3Db")
    fx("query_bad_escape", Sigv4.query("k=100%"), "k=100%25")
    fx("encode_key", Sigv4.encode("a b/é~", True{}), "a%20b/%C3%A9~")
    fx("encode_value", Sigv4.encode("a b/é~", False{}), "a%20b%2F%C3%A9~")
    fx("header_dup_trim", Sigv4.canonical("s3", "GET", "/", "", [("X-B", " 1  2 "), ("host", "h"), ("x-b", "3")], "UNSIGNED-PAYLOAD"), "GET\n/\n\nhost:h\nx-b:1 2,3\n\nhost;x-b\nUNSIGNED-PAYLOAD")
    fx("xml_namespace", show.t1(Xml.xml("<s:R xmlns:s=\"urn:s3\"><s:Key>a</s:Key></s:R>")), show.t1(Some{[Xml.Leaf{"R", "Key", "a"}, Xml.Leaf{"", "R", ""}]}))
    fx("xml_nested", show.t1(Xml.xml("<R><A><B>b</B></A><A>a</A></R>")), show.t1(Some{[Xml.Leaf{"A", "B", "b"}, Xml.Leaf{"R", "A", ""}, Xml.Leaf{"R", "A", "a"}, Xml.Leaf{"", "R", ""}]}))
    fx("xml_attributes_self_close", show.t1(Xml.xml("<R a='>' b=\"/\"><K/><K /></R>")), show.t1(Some{[Xml.Leaf{"R", "K", ""}, Xml.Leaf{"R", "K", ""}, Xml.Leaf{"", "R", ""}]}))
    fx("xml_named_entities", show.t1(Xml.xml("<K>&lt;&gt;&amp;&quot;&apos;</K>")), show.t1(Some{[Xml.Leaf{"", "K", "<>&\"'"}]}))
    fx("xml_numeric_entities", show.t1(Xml.xml("<K>&#65;&#x42;&#xE9;</K>")), show.t1(Some{[Xml.Leaf{"", "K", "ABé"}]}))
    fx("xml_numeric_overflow_hex", show.t1(Xml.xml("<K>&#x100000041;</K>")), show.t1(None{}))
    fx("xml_numeric_overflow_decimal", show.t1(Xml.xml("<K>&#4294967361;</K>")), show.t1(None{}))
    fx("xml_numeric_empty_hex", show.t1(Xml.xml("<K>&#x;</K>")), show.t1(None{}))
    fx("xml_numeric_empty_decimal", show.t1(Xml.xml("<K>&#;</K>")), show.t1(None{}))

def run.part1() -> IO(Unit):
  do IO<Unit>:
    fx("xml_numeric_zero_hex", show.t1(Xml.xml("<K>&#x0;</K>")), show.t1(None{}))
    fx("xml_numeric_surrogate_start_hex", show.t1(Xml.xml("<K>&#xD800;</K>")), show.t1(None{}))
    fx("xml_numeric_surrogate_end_hex", show.t1(Xml.xml("<K>&#xDFFF;</K>")), show.t1(None{}))
    fx("xml_numeric_above_unicode_hex", show.t1(Xml.xml("<K>&#x110000;</K>")), show.t1(None{}))
    fx("xml_numeric_control_hex", show.t1(Xml.xml("<K>&#x1F;</K>")), show.t1(None{}))
    fx("xml_numeric_fffe_hex", show.t1(Xml.xml("<K>&#xFFFE;</K>")), show.t1(None{}))
    fx("xml_numeric_ffff_hex", show.t1(Xml.xml("<K>&#xFFFF;</K>")), show.t1(None{}))
    fx("xml_numeric_boundaries_hex", show.t4([Xml.ent("#x9"), Xml.ent("#xA"), Xml.ent("#xD"), Xml.ent("#x20"), Xml.ent("#xD7FF"), Xml.ent("#xE000"), Xml.ent("#xFFFD"), Xml.ent("#x10000"), Xml.ent("#x10FFFF")]), show.t4([Some{9}, Some{10}, Some{13}, Some{32}, Some{55295}, Some{57344}, Some{65533}, Some{65536}, Some{1114111}]))
    fx("xml_comment", show.t1(Xml.xml("<K>a<!-- <bad>&unknown; -->b</K>")), show.t1(Some{[Xml.Leaf{"", "K", "ab"}]}))
    fx("xml_cdata", show.t1(Xml.xml("<K>a<![CDATA[<&x;]q]]r]]]>b</K>")), show.t1(Some{[Xml.Leaf{"", "K", "a<&x;]q]]r]b"}]}))
    fx("xml_instruction", show.t1(Xml.xml("<?xml version=\"1.0\"?><K>x</K>")), show.t1(Some{[Xml.Leaf{"", "K", "x"}]}))
    fx("xml_mismatched", show.t1(Xml.xml("<R><K>x</R></K>")), show.t1(None{}))
    fx("xml_unclosed", show.t1(Xml.xml("<R><K>x</K>")), show.t1(None{}))
    fx("xml_extra_close", show.t1(Xml.xml("<K>x</K></K>")), show.t1(None{}))
    fx("xml_unknown_entity", show.t1(Xml.xml("<K>&unknown;</K>")), show.t1(None{}))
    fx("xml_bad_numeric_entity", show.t1(Xml.xml("<K>&#xQ;</K>")), show.t1(None{}))
    fx("xml_unfinished_entity", show.t1(Xml.xml("<K>&amp")), show.t1(None{}))
    fx("xml_unfinished_comment", show.t1(Xml.xml("<K><!-- x")), show.t1(None{}))
    fx("xml_unfinished_cdata", show.t1(Xml.xml("<K><![CDATA[x")), show.t1(None{}))
    fx("xml_unfinished_attribute", show.t1(Xml.xml("<K a=\"x")), show.t1(None{}))
    fx("xml_unfinished_instruction", show.t1(Xml.xml("<?xml")), show.t1(None{}))
    fx("xml_s3_error", show.t6(Xml.fault(Xml.xml("<s:Error><s:Code>NoSuchKey</s:Code><s:Message>A &amp; B</s:Message><Detail><Code>ignored</Code></Detail></s:Error>"))), show.t6(("NoSuchKey", "A & B")))
    fx("xml_s3_error_missing_fields", show.t6(Xml.fault(Xml.xml("<Error><Code>Denied</Code></Error>"))), show.t6(("Denied", "")))
    fx("xml_s3_error_malformed", show.t6(Xml.fault(Xml.xml("<Error><Code>Denied</Code>"))), show.t6(("", "")))
    fx("xml_s3_list", show.t7(Xml.page(~XmlObject, ~xml_object, Xml.xml("<s:ListBucketResult><s:Contents><s:Key>a&amp;b</s:Key><s:Size>12</s:Size><s:ETag>&quot;e&quot;</s:ETag><s:LastModified>date</s:LastModified></s:Contents><s:Contents><s:Key>c</s:Key><s:Size>0</s:Size></s:Contents><s:CommonPrefixes><s:Prefix>d/</s:Prefix></s:CommonPrefixes><s:CommonPrefixes><s:Prefix>e/</s:Prefix></s:CommonPrefixes><s:IsTruncated>true</s:IsTruncated><s:NextContinuationToken>t&amp;+</s:NextContinuationToken></s:ListBucketResult>"))), show.t7(Some{Xml.Page{[XmlObject{"a&b", 12n, "\"e\"", "date"}, XmlObject{"c", 0n, "", ""}], ["d/", "e/"], Some{"t&+"}}}))
    fx("xml_s3_list_empty", show.t7(Xml.page(~XmlObject, ~xml_object, Xml.xml("<ListBucketResult/>"))), show.t7(Some{Xml.Page{Nil{}, Nil{}, None{}}}))
    fx("xml_s3_list_complete", show.t7(Xml.page(~XmlObject, ~xml_object, Xml.xml("<ListBucketResult><IsTruncated>false</IsTruncated><NextContinuationToken>unused</NextContinuationToken></ListBucketResult>"))), show.t7(Some{Xml.Page{Nil{}, Nil{}, None{}}}))
    fx("xml_s3_list_missing_token", show.t7(Xml.page(~XmlObject, ~xml_object, Xml.xml("<ListBucketResult><IsTruncated>true</IsTruncated></ListBucketResult>"))), show.t7(Some{Xml.Page{Nil{}, Nil{}, None{}}}))
    fx("xml_s3_list_wrong_root", show.t7(Xml.page(~XmlObject, ~xml_object, Xml.xml("<Error/>"))), show.t7(None{}))
    fx("xml_s3_list_malformed", show.t7(Xml.page(~XmlObject, ~xml_object, Xml.xml("<ListBucketResult>"))), show.t7(None{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    run.part1()
    IO.print("PASS 70 fixtures")
