import Conjectures.TriangleLogSaving.Oe02.Space

namespace OE
/-- Read the low bit in each byte, to add the byte weights modulo 255. -/
def stripe : ℕ := 0x01010101010101010101010101010101010101010101

def byteSum (x : ℕ) : ℕ :=
  (x &&& stripe) + ((x >>> 1) &&& stripe) + ((x >>> 2) &&& stripe) +
  ((x >>> 3) &&& stripe) + ((x >>> 4) &&& stripe) + ((x >>> 5) &&& stripe) +
  ((x >>> 6) &&& stripe) + ((x >>> 7) &&& stripe)

def pop (n : ℕ) : ℕ := byteSum (n % (2^171)) % 255
end OE
