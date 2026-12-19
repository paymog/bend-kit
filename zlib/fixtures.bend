# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./zlib.bend as Z
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def str(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{c, t}:
      SCon{Chr{c}, str(t)}

def bytes(+xs: List<&2, U32>) -> Bytes.Bytes:
  Bytes.from_string(str(xs))

def b(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

def show.t2(v: Bytes.Bytes) -> String:
  Bytes.to_hex(v)

def show.t1(m: Maybe<&1, Bytes.Bytes>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t2(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # RFC 1951 §3.2.4: a stored block is copied as is.
    fx("inflate_stored", show.t1(Z.inflate(bytes([1, 12, 0, 243, 255, 104, 101, 108, 108, 111, 32, 115, 116, 111, 114, 101, 100]))), show.t1(Some{b("hello stored")}))
    # RFC 1951 §3.2.6: a fixed-Huffman block.
    fx("inflate_fixed", show.t1(Z.inflate(bytes([203, 72, 205, 201, 201, 7, 0]))), show.t1(Some{b("hello")}))
    # RFC 1951 §3.2.7: a dynamic-Huffman block.
    fx("inflate_dynamic", show.t1(Z.inflate(bytes([5, 193, 177, 13, 0, 64, 12, 2, 177, 85, 178, 90, 138, 147, 160, 249, 34, 176, 191, 222, 70, 161, 231, 17, 135, 27, 112, 226, 29, 24, 222, 2, 162, 212, 183, 31]))), show.t1(Some{b("ehsetri hereitseeissia ee enaeeehetetira")}))
    # A stream cut short is not a stream.
    fx("inflate_truncated", show.t1(Z.inflate(bytes([203, 72, 205, 201, 201, 87, 40, 207, 47, 202, 73, 81, 200]))), show.t1(None{}))
    # RFC 1952 §2.3: FNAME is skipped up to its zero byte.
    fx("gunzip_fname", show.t1(Z.gunzip(bytes([31, 139, 8, 8, 0, 0, 0, 0, 2, 255, 97, 46, 116, 120, 116, 0, 203, 75, 204, 77, 77, 81, 72, 202, 79, 169, 204, 27, 210, 44, 0, 219, 138, 47, 170, 200, 0, 0, 0]))), show.t1(Some{b(String.repeat("named body", 20n))}))
    # RFC 1952 §2.3: FEXTRA, FNAME, FCOMMENT and FHCRC together.
    fx("gunzip_all_flags", show.t1(Z.gunzip(bytes([31, 139, 8, 30, 0, 0, 0, 0, 0, 255, 6, 0, 65, 66, 2, 0, 104, 105, 110, 46, 116, 120, 116, 0, 99, 111, 109, 109, 101, 110, 116, 0, 241, 55, 75, 203, 73, 76, 47, 86, 200, 207, 6, 0, 76, 161, 200, 174, 8, 0, 0, 0]))), show.t1(Some{b("flags ok")}))
    # RFC 1952 §2.2: members decode in turn, and their outputs join.
    fx("gunzip_members", show.t1(Z.gunzip(bytes([31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 203, 72, 205, 201, 201, 87, 0, 0, 246, 249, 129, 237, 6, 0, 0, 0, 31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 75, 175, 202, 44, 0, 0, 242, 92, 233, 58, 4, 0, 0, 0]))), show.t1(Some{b("hello gzip")}))
    # Bytes after a member that do not start a member are rejected.
    fx("gunzip_junk", show.t1(Z.gunzip(bytes([31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 203, 72, 205, 201, 201, 87, 0, 0, 246, 249, 129, 237, 6, 0, 0, 0, 106, 117, 110, 107]))), show.t1(None{}))
    # RFC 1950: a zlib stream.
    fx("unzlib_ok", show.t1(Z.unzlib(bytes([120, 156, 203, 72, 205, 201, 201, 87, 168, 202, 201, 76, 82, 40, 207, 47, 202, 73, 1, 0, 52, 90, 6, 46]))), show.t1(Some{b("hello zlib world")}))
    # RFC 1951 §3.2.5: length/distance pairs copy from earlier output, overlapping included.
    fx("inflate_matches", show.t1(Z.inflate(bytes([43, 201, 72, 85, 40, 44, 205, 76, 206, 86, 72, 42, 202, 47, 207, 83, 72, 203, 175, 80, 200, 42, 205, 45, 40, 86, 200, 47, 75, 45, 82, 40, 1, 74, 231, 36, 86, 85, 42, 164, 228, 167, 235, 129, 121, 163, 138, 71, 21, 143, 42, 30, 85, 60, 170, 120, 84, 241, 48, 82, 12, 0]))), show.t1(Some{b(String.repeat("the quick brown fox jumps over the lazy dog. ", 40n))}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 10 fixtures")
