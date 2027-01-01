import Base
import ./header-parameters-proof.bend as Head

# Keep the concrete cap out of dependent parser proof motives (bendlang/bend#1071).
def caps() -> Head.Caps:
  Head.HeaderCaps{16384, 16387, {==}, {==}, {==}}
