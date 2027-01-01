import Base

def word(v: U32) -> Word(32n):
  match v:
    case U32{w}: w

def poly() -> Word(32n):
  word(3988292384)

# Reflected IEEE CRC-32, one bit at a time (least significant bit first).
def step(w: Word(32n)) -> Word(32n):
  match w:
    case WCon{False{}, rest}: Word.shr.pad(31n, rest)
    case WCon{True{}, rest}: Word.xor(32n, Word.shr.pad(31n, rest), poly())


def advance(n: Nat, w: Word(32n)) -> Word(32n):
  match n:
    case 0n: w
    case 1n+p: advance(p, step(w))

def byte(+crc: U32, +b: U32) -> U32:
  U32{advance(8n, Word.xor(32n, word(crc), word(b)))}
