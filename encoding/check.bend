import Base
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import ./encoding.bend as Enc
import ./fixtures.bend as Fx

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(Bytes.to_hex(Enc.utf8.encode("aé€😀z")))
    IO.print(Enc.utf8.decode(Enc.utf8.encode("aé€😀z")))
    IO.print(Enc.utf8.decode(Bytes.from_string("\u{FF}A")))
    Fx.run()
