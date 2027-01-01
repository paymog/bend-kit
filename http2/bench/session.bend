import Base
import ../http2.bend as H
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes

def payload.low(high: U32, r: Bytes.Bytes & Maybe<&2, U32>) -> U32:
  (b, low) = r
  (high + H.number(low) : U32)

def payload.sum(r: Bytes.Bytes & Maybe<&2, U32>) -> U32:
  (b, high) = r
  payload.low(H.number(high), Bytes.get.u32be(b, 4))

def step(r: H.Reply, sum: U32) -> Maybe<&1, H.Client & U32>:
  match r:
    case H.Advanced{c, Nil{}, Con{H.Pong{data}, Nil{}}}:
      Some{(c, (sum + payload.sum(Bytes.get.u32be(data, 0)) : U32))}
    case _:
      None{}

def run(n: Nat, r: Maybe<&1, H.Client & U32>) -> Maybe<&2, U32>:
  match n r:
    case _ None{}:
      None{}
    case 0n Some{(c, sum)}:
      Some{sum}
    case 1n+p Some{(c, sum)}:
      run(p, step(H.client.receive(c, Bytes.from_string("\u{0}\u{0}\u{8}\u{6}\u{1}\u{0}\u{0}\u{0}\u{0}12345678")), sum))

def result(m: Maybe<&2, U32>) -> IO(Unit):
  match m:
    case None{}:
      IO.die(Unit, 1, "HTTP/2 session failed")
    case Some{n}:
      IO.print(U32.show(n))

def started(r: H.Reply) -> IO(Unit):
  match r:
    case H.Failed{error}:
      IO.die(Unit, 1, "server SETTINGS failed")
    case H.Advanced{c, Con{ack, Nil{}}, Nil{}}:
      result(run(10000n, Some{(c, 0)}))
    case _:
      IO.die(Unit, 1, "server SETTINGS was not acknowledged")

def session(r: H.Client & Bytes.Bytes) -> IO(Unit):
  (c, preface) = r
  started(H.client.receive(c, Bytes.set(Bytes.new(9), 3, 4)))

def main() -> IO(Unit):
  session(H.client.start())
