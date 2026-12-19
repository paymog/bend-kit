import Base
import ./scram_check.bend as ScramCheck
import ./stream-check.bend as StreamCheck
import ./fixtures.bend as Fx

def main() -> IO(Unit):
  do IO<Unit>:
    _s : Unit <- ScramCheck.main()
    _a : Unit <- ScramCheck.ok(StreamCheck.splits(StreamCheck.session()), "session at every split")
    _b : Unit <- ScramCheck.ok(StreamCheck.splits(StreamCheck.rows()), "rows at every split")
    Fx.run()
