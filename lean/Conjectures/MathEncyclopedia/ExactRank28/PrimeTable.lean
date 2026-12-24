import Conjectures.MathEncyclopedia.ExactRank28.Prime0
import Conjectures.MathEncyclopedia.ExactRank28.Prime1
import Conjectures.MathEncyclopedia.ExactRank28.Prime2
import Conjectures.MathEncyclopedia.ExactRank28.Prime3

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/
/-
The integer relations were re-encoded and elimination recalculated for this proof.
Relation sources include Klagsbrun, Sherman and Weigandt and the Elkies rank 28
project by Touko Ursin. No license is claimed for the mathematical pairs.
Full provenance and licensing information appear in the entry file.
-/

namespace Elkies28.PTable
def tbl : List Nat := [T00, T01, T02, T03, T04, T05, T06, T07, T08, T09, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, T29, T30, T31, T32, T33, T34, T35, T36, T37, T38, T39, T40, T41, T42, T43, T44, T45, T46, T47]

def numEntries : Nat := 49110

def entry (i : Nat) : Nat × Nat :=
  let w := (tbl.getD (i / 1024) 0 >>> (40 * (i % 1024))) % 1099511627776
  (w / 1048576, w % 1048576)

end Elkies28.PTable

namespace Elkies28.PTable

def chunk000 : Chunk := ⟨Q19, 20, 254, 0, 87⟩
theorem chunk000_ok : chunkCheck 3 A4 A6 entry chunk000 = true := by decide +kernel

def chunk001 : Chunk := ⟨Q23, 528, 156, 87, 62⟩
theorem chunk001_ok : chunkCheck 3 A4 A6 entry chunk001 = true := by decide +kernel

def chunk002 : Chunk := ⟨Q773, 840, 6250, 149, 1414⟩
theorem chunk002_ok : chunkCheck 3 A4 A6 entry chunk002 = true := by decide +kernel

def chunk003 : Chunk := ⟨Q773, 13340, 6250, 1563, 1252⟩
theorem chunk003_ok : chunkCheck 3 A4 A6 entry chunk003 = true := by decide +kernel

def chunk004 : Chunk := ⟨Q773, 25840, 6250, 2815, 1146⟩
theorem chunk004_ok : chunkCheck 3 A4 A6 entry chunk004 = true := by decide +kernel

def chunk005 : Chunk := ⟨Q773, 38340, 6250, 3961, 1173⟩
theorem chunk005_ok : chunkCheck 3 A4 A6 entry chunk005 = true := by decide +kernel

def chunk006 : Chunk := ⟨Q773, 50840, 6250, 5134, 1140⟩
theorem chunk006_ok : chunkCheck 3 A4 A6 entry chunk006 = true := by decide +kernel

def chunk007 : Chunk := ⟨Q773, 63340, 6250, 6274, 1193⟩
theorem chunk007_ok : chunkCheck 3 A4 A6 entry chunk007 = true := by decide +kernel

def chunk008 : Chunk := ⟨Q773, 75840, 6250, 7467, 1128⟩
theorem chunk008_ok : chunkCheck 3 A4 A6 entry chunk008 = true := by decide +kernel

def chunk009 : Chunk := ⟨Q773, 88340, 6250, 8595, 1025⟩
theorem chunk009_ok : chunkCheck 3 A4 A6 entry chunk009 = true := by decide +kernel

def chunk010 : Chunk := ⟨Q773, 100840, 6250, 9620, 1056⟩
theorem chunk010_ok : chunkCheck 3 A4 A6 entry chunk010 = true := by decide +kernel

def chunk011 : Chunk := ⟨Q773, 113340, 6250, 10676, 1126⟩
theorem chunk011_ok : chunkCheck 3 A4 A6 entry chunk011 = true := by decide +kernel

def chunk012 : Chunk := ⟨Q773, 125840, 6250, 11802, 1075⟩
theorem chunk012_ok : chunkCheck 3 A4 A6 entry chunk012 = true := by decide +kernel

end Elkies28.PTable

namespace Elkies28.PTable

def chunk013 : Chunk := ⟨Q773, 138340, 6250, 12877, 1073⟩
theorem chunk013_ok : chunkCheck 3 A4 A6 entry chunk013 = true := by decide +kernel

def chunk014 : Chunk := ⟨Q773, 150840, 6250, 13950, 1021⟩
theorem chunk014_ok : chunkCheck 3 A4 A6 entry chunk014 = true := by decide +kernel

def chunk015 : Chunk := ⟨Q773, 163340, 6250, 14971, 1113⟩
theorem chunk015_ok : chunkCheck 3 A4 A6 entry chunk015 = true := by decide +kernel

def chunk016 : Chunk := ⟨Q773, 175840, 6250, 16084, 1003⟩
theorem chunk016_ok : chunkCheck 3 A4 A6 entry chunk016 = true := by decide +kernel

def chunk017 : Chunk := ⟨Q773, 188340, 6250, 17087, 986⟩
theorem chunk017_ok : chunkCheck 3 A4 A6 entry chunk017 = true := by decide +kernel

def chunk018 : Chunk := ⟨Q773, 200840, 6250, 18073, 976⟩
theorem chunk018_ok : chunkCheck 3 A4 A6 entry chunk018 = true := by decide +kernel

def chunk019 : Chunk := ⟨Q773, 213340, 6250, 19049, 1043⟩
theorem chunk019_ok : chunkCheck 3 A4 A6 entry chunk019 = true := by decide +kernel

def chunk020 : Chunk := ⟨Q773, 225840, 6250, 20092, 979⟩
theorem chunk020_ok : chunkCheck 3 A4 A6 entry chunk020 = true := by decide +kernel

def chunk021 : Chunk := ⟨Q773, 238340, 6250, 21071, 1041⟩
theorem chunk021_ok : chunkCheck 3 A4 A6 entry chunk021 = true := by decide +kernel

def chunk022 : Chunk := ⟨Q773, 250840, 6250, 22112, 985⟩
theorem chunk022_ok : chunkCheck 3 A4 A6 entry chunk022 = true := by decide +kernel

def chunk023 : Chunk := ⟨Q773, 263340, 6250, 23097, 1008⟩
theorem chunk023_ok : chunkCheck 3 A4 A6 entry chunk023 = true := by decide +kernel

def chunk024 : Chunk := ⟨Q773, 275840, 6250, 24105, 989⟩
theorem chunk024_ok : chunkCheck 3 A4 A6 entry chunk024 = true := by decide +kernel

def chunk025 : Chunk := ⟨Q773, 288340, 6250, 25094, 961⟩
theorem chunk025_ok : chunkCheck 3 A4 A6 entry chunk025 = true := by decide +kernel

end Elkies28.PTable

namespace Elkies28.PTable

def chunk026 : Chunk := ⟨Q773, 300840, 6250, 26055, 981⟩
theorem chunk026_ok : chunkCheck 3 A4 A6 entry chunk026 = true := by decide +kernel

def chunk027 : Chunk := ⟨Q773, 313340, 6250, 27036, 1044⟩
theorem chunk027_ok : chunkCheck 3 A4 A6 entry chunk027 = true := by decide +kernel

def chunk028 : Chunk := ⟨Q773, 325840, 6250, 28080, 950⟩
theorem chunk028_ok : chunkCheck 3 A4 A6 entry chunk028 = true := by decide +kernel

def chunk029 : Chunk := ⟨Q773, 338340, 6250, 29030, 962⟩
theorem chunk029_ok : chunkCheck 3 A4 A6 entry chunk029 = true := by decide +kernel

def chunk030 : Chunk := ⟨Q773, 350840, 6250, 29992, 968⟩
theorem chunk030_ok : chunkCheck 3 A4 A6 entry chunk030 = true := by decide +kernel

def chunk031 : Chunk := ⟨Q773, 363340, 6250, 30960, 974⟩
theorem chunk031_ok : chunkCheck 3 A4 A6 entry chunk031 = true := by decide +kernel

def chunk032 : Chunk := ⟨Q773, 375840, 6250, 31934, 911⟩
theorem chunk032_ok : chunkCheck 3 A4 A6 entry chunk032 = true := by decide +kernel

def chunk033 : Chunk := ⟨Q773, 388340, 6250, 32845, 968⟩
theorem chunk033_ok : chunkCheck 3 A4 A6 entry chunk033 = true := by decide +kernel

def chunk034 : Chunk := ⟨Q773, 400840, 6250, 33813, 975⟩
theorem chunk034_ok : chunkCheck 3 A4 A6 entry chunk034 = true := by decide +kernel

def chunk035 : Chunk := ⟨Q773, 413340, 6250, 34788, 981⟩
theorem chunk035_ok : chunkCheck 3 A4 A6 entry chunk035 = true := by decide +kernel

def chunk036 : Chunk := ⟨Q773, 425840, 6250, 35769, 980⟩
theorem chunk036_ok : chunkCheck 3 A4 A6 entry chunk036 = true := by decide +kernel

def chunk037 : Chunk := ⟨Q773, 438340, 6250, 36749, 937⟩
theorem chunk037_ok : chunkCheck 3 A4 A6 entry chunk037 = true := by decide +kernel

def chunk038 : Chunk := ⟨Q773, 450840, 6250, 37686, 915⟩
theorem chunk038_ok : chunkCheck 3 A4 A6 entry chunk038 = true := by decide +kernel

end Elkies28.PTable

namespace Elkies28.PTable

def chunk039 : Chunk := ⟨Q773, 463340, 6250, 38601, 1018⟩
theorem chunk039_ok : chunkCheck 3 A4 A6 entry chunk039 = true := by decide +kernel

def chunk040 : Chunk := ⟨Q773, 475840, 6250, 39619, 921⟩
theorem chunk040_ok : chunkCheck 3 A4 A6 entry chunk040 = true := by decide +kernel

def chunk041 : Chunk := ⟨Q773, 488340, 6250, 40540, 935⟩
theorem chunk041_ok : chunkCheck 3 A4 A6 entry chunk041 = true := by decide +kernel

def chunk042 : Chunk := ⟨Q773, 500840, 6250, 41475, 917⟩
theorem chunk042_ok : chunkCheck 3 A4 A6 entry chunk042 = true := by decide +kernel

def chunk043 : Chunk := ⟨Q773, 513340, 6250, 42392, 973⟩
theorem chunk043_ok : chunkCheck 3 A4 A6 entry chunk043 = true := by decide +kernel

def chunk044 : Chunk := ⟨Q773, 525840, 6250, 43365, 984⟩
theorem chunk044_ok : chunkCheck 3 A4 A6 entry chunk044 = true := by decide +kernel

def chunk045 : Chunk := ⟨Q773, 538340, 6250, 44349, 933⟩
theorem chunk045_ok : chunkCheck 3 A4 A6 entry chunk045 = true := by decide +kernel

def chunk046 : Chunk := ⟨Q773, 550840, 6250, 45282, 928⟩
theorem chunk046_ok : chunkCheck 3 A4 A6 entry chunk046 = true := by decide +kernel

def chunk047 : Chunk := ⟨Q773, 563340, 6250, 46210, 1010⟩
theorem chunk047_ok : chunkCheck 3 A4 A6 entry chunk047 = true := by decide +kernel

def chunk048 : Chunk := ⟨Q773, 575840, 6250, 47220, 958⟩
theorem chunk048_ok : chunkCheck 3 A4 A6 entry chunk048 = true := by decide +kernel

def chunk049 : Chunk := ⟨Q773, 588340, 6250, 48178, 897⟩
theorem chunk049_ok : chunkCheck 3 A4 A6 entry chunk049 = true := by decide +kernel

def chunk050 : Chunk := ⟨Q773, 600840, 240, 49075, 35⟩
theorem chunk050_ok : chunkCheck 3 A4 A6 entry chunk050 = true := by decide +kernel

end Elkies28.PTable

namespace Elkies28.PTable

def chunks : List Chunk := [chunk000, chunk001, chunk002, chunk003, chunk004, chunk005, chunk006, chunk007, chunk008, chunk009, chunk010, chunk011, chunk012, chunk013, chunk014, chunk015, chunk016, chunk017, chunk018, chunk019, chunk020, chunk021, chunk022, chunk023, chunk024, chunk025, chunk026, chunk027, chunk028, chunk029, chunk030, chunk031, chunk032, chunk033, chunk034, chunk035, chunk036, chunk037, chunk038, chunk039, chunk040, chunk041, chunk042, chunk043, chunk044, chunk045, chunk046, chunk047, chunk048, chunk049, chunk050]

theorem chunks_ok : ∀ c ∈ chunks, chunkCheck 3 A4 A6 entry c = true := by
  intro c hc
  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk000_ok
  · exact chunk001_ok
  · exact chunk002_ok
  · exact chunk003_ok
  · exact chunk004_ok
  · exact chunk005_ok
  · exact chunk006_ok
  · exact chunk007_ok
  · exact chunk008_ok
  · exact chunk009_ok
  · exact chunk010_ok
  · exact chunk011_ok
  · exact chunk012_ok
  · exact chunk013_ok
  · exact chunk014_ok
  · exact chunk015_ok
  · exact chunk016_ok
  · exact chunk017_ok
  · exact chunk018_ok
  · exact chunk019_ok
  · exact chunk020_ok
  · exact chunk021_ok
  · exact chunk022_ok
  · exact chunk023_ok
  · exact chunk024_ok
  · exact chunk025_ok
  · exact chunk026_ok
  · exact chunk027_ok
  · exact chunk028_ok
  · exact chunk029_ok
  · exact chunk030_ok
  · exact chunk031_ok
  · exact chunk032_ok
  · exact chunk033_ok
  · exact chunk034_ok
  · exact chunk035_ok
  · exact chunk036_ok
  · exact chunk037_ok
  · exact chunk038_ok
  · exact chunk039_ok
  · exact chunk040_ok
  · exact chunk041_ok
  · exact chunk042_ok
  · exact chunk043_ok
  · exact chunk044_ok
  · exact chunk045_ok
  · exact chunk046_ok
  · exact chunk047_ok
  · exact chunk048_ok
  · exact chunk049_ok
  · exact chunk050_ok

end Elkies28.PTable
