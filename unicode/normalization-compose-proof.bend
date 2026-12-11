import Base
import ./unicode.bend as U
import ./normalization-compose-pair-proof.bend as Pair
import ./normalization-nfc-fold-proof.bend as Fold

def recomposed(s: String) -> String:
  U.nfc.go(s, U.Nfc{False{}, 0, 0, "", ""})

# NFC applies the same composition fold to both equal NFD results.
def after_nfd(+s: String, stable: {U.nfd(U.nfd(s)) == U.nfd(s) : String}) -> {U.nfc(U.nfd(s)) == U.nfc(s) : String}:
  Equal.cong(String, String, recomposed, U.nfd(U.nfd(s)), U.nfd(s), stable)

def preserves(s: String) -> {U.nfd(U.nfc(s)) == U.nfd(s) : String}:
  Fold.preserve(~Pair.compose, s)

def idempotent(+s: String) -> {U.nfc(U.nfc(s)) == U.nfc(s) : String}:
  Equal.cong(String, String, recomposed, U.nfd(U.nfc(s)), U.nfd(s), preserves(s))
