import Conjectures.TriangleLogSaving.Ok01.Tables

namespace OT02.Cert

/- Pack the 12 added rows into consecutive 171-bit blocks. Their equality
   with the finite sets in Base is checked in Matrix. -/
private def packed : ℕ := 0x10400000000000500000000000000200881402200000030008000001800000000000000000000000000000000000000005146af071a27671618a858217018004000840034951000800011000000000010100000000000000000000000000400100000000000000000002000000000000000800000004010000000000000000002000000000002000000000050000000000000000000000000000000000000041000000000000000001000000008004000200000000040020000000020000000000000000000000000000000000000000220800000000000000000000000000400000000000000000000000000000001000

def code (i : ℕ) : ℕ :=
  if i < 175 then K.code false i else (packed >>> (171*(i-175))) % 2^171

/- As in Nx08.Base, store the full separation relation in one bit matrix.
   Each block contains one row or its complement, indexed by the first point.
   The block calculation follows Oj04.Pairs. -/
def block (n v : ℕ) := (v % 2^171) <<< (171*n)

def stripes (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    stripes a n ||| block n (if a.testBit n then a ^^^ (2^171-1) else a)

def separating (i : ℕ) := stripes (code i) 171

end OT02.Cert
