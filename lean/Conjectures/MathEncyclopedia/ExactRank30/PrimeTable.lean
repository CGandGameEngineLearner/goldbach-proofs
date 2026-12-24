import Conjectures.MathEncyclopedia.ExactRank30.Prime0
import Conjectures.MathEncyclopedia.ExactRank30.Prime1
import Conjectures.MathEncyclopedia.ExactRank30.Prime2
import Conjectures.MathEncyclopedia.ExactRank30.Prime3

namespace Elkies30.PTable
def tbl : List Nat := [T00, T01, T02, T03, T04, T05, T06, T07, T08, T09, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, T29, T30, T31, T32, T33, T34, T35, T36, T37, T38, T39, T40, T41, T42]
def numEntries : Nat := 43277
def entry (i : Nat) : Nat × Nat :=
  let w := (tbl.getD (i / 1024) 0 >>> (40 * (i % 1024))) % 1099511627776
  (w / 1048576, w % 1048576)
end Elkies30.PTable

namespace Elkies30.PTable
def chunk000 : Chunk := ⟨Qbad, 10, 55, 0, 20⟩
theorem chunk000_ok : chunkCheck A4 A6 entry chunk000 = true := by decide +kernel
def chunk001 : Chunk := ⟨Q19b, 120, 204, 20, 64⟩
theorem chunk001_ok : chunkCheck A4 A6 entry chunk001 = true := by decide +kernel
def chunk002 : Chunk := ⟨Q23b, 528, 156, 84, 48⟩
theorem chunk002_ok : chunkCheck A4 A6 entry chunk002 = true := by decide +kernel
def chunk003 : Chunk := ⟨Q727, 840, 6250, 132, 1431⟩
theorem chunk003_ok : chunkCheck A4 A6 entry chunk003 = true := by decide +kernel
def chunk004 : Chunk := ⟨Q727, 13340, 6250, 1563, 1210⟩
theorem chunk004_ok : chunkCheck A4 A6 entry chunk004 = true := by decide +kernel
def chunk005 : Chunk := ⟨Q727, 25840, 6250, 2773, 1143⟩
theorem chunk005_ok : chunkCheck A4 A6 entry chunk005 = true := by decide +kernel
def chunk006 : Chunk := ⟨Q727, 38340, 6250, 3916, 1129⟩
theorem chunk006_ok : chunkCheck A4 A6 entry chunk006 = true := by decide +kernel
def chunk007 : Chunk := ⟨Q727, 50840, 6250, 5045, 1117⟩
theorem chunk007_ok : chunkCheck A4 A6 entry chunk007 = true := by decide +kernel
def chunk008 : Chunk := ⟨Q727, 63340, 6250, 6162, 1072⟩
theorem chunk008_ok : chunkCheck A4 A6 entry chunk008 = true := by decide +kernel
def chunk009 : Chunk := ⟨Q727, 75840, 6250, 7234, 1051⟩
theorem chunk009_ok : chunkCheck A4 A6 entry chunk009 = true := by decide +kernel
def chunk010 : Chunk := ⟨Q727, 88340, 6250, 8285, 1165⟩
theorem chunk010_ok : chunkCheck A4 A6 entry chunk010 = true := by decide +kernel
def chunk011 : Chunk := ⟨Q727, 100840, 6250, 9450, 1070⟩
theorem chunk011_ok : chunkCheck A4 A6 entry chunk011 = true := by decide +kernel
def chunk012 : Chunk := ⟨Q727, 113340, 6250, 10520, 1068⟩
theorem chunk012_ok : chunkCheck A4 A6 entry chunk012 = true := by decide +kernel
end Elkies30.PTable

namespace Elkies30.PTable
def chunk013 : Chunk := ⟨Q727, 125840, 6250, 11588, 1039⟩
theorem chunk013_ok : chunkCheck A4 A6 entry chunk013 = true := by decide +kernel
def chunk014 : Chunk := ⟨Q727, 138340, 6250, 12627, 1018⟩
theorem chunk014_ok : chunkCheck A4 A6 entry chunk014 = true := by decide +kernel
def chunk015 : Chunk := ⟨Q727, 150840, 6250, 13645, 1075⟩
theorem chunk015_ok : chunkCheck A4 A6 entry chunk015 = true := by decide +kernel
def chunk016 : Chunk := ⟨Q727, 163340, 6250, 14720, 1064⟩
theorem chunk016_ok : chunkCheck A4 A6 entry chunk016 = true := by decide +kernel
def chunk017 : Chunk := ⟨Q727, 175840, 6250, 15784, 1120⟩
theorem chunk017_ok : chunkCheck A4 A6 entry chunk017 = true := by decide +kernel
def chunk018 : Chunk := ⟨Q727, 188340, 6250, 16904, 1032⟩
theorem chunk018_ok : chunkCheck A4 A6 entry chunk018 = true := by decide +kernel
def chunk019 : Chunk := ⟨Q727, 200840, 6250, 17936, 1033⟩
theorem chunk019_ok : chunkCheck A4 A6 entry chunk019 = true := by decide +kernel
def chunk020 : Chunk := ⟨Q727, 213340, 6250, 18969, 1033⟩
theorem chunk020_ok : chunkCheck A4 A6 entry chunk020 = true := by decide +kernel
def chunk021 : Chunk := ⟨Q727, 225840, 6250, 20002, 1020⟩
theorem chunk021_ok : chunkCheck A4 A6 entry chunk021 = true := by decide +kernel
def chunk022 : Chunk := ⟨Q727, 238340, 6250, 21022, 1059⟩
theorem chunk022_ok : chunkCheck A4 A6 entry chunk022 = true := by decide +kernel
def chunk023 : Chunk := ⟨Q727, 250840, 6250, 22081, 1024⟩
theorem chunk023_ok : chunkCheck A4 A6 entry chunk023 = true := by decide +kernel
def chunk024 : Chunk := ⟨Q727, 263340, 6250, 23105, 994⟩
theorem chunk024_ok : chunkCheck A4 A6 entry chunk024 = true := by decide +kernel
def chunk025 : Chunk := ⟨Q727, 275840, 6250, 24099, 1006⟩
theorem chunk025_ok : chunkCheck A4 A6 entry chunk025 = true := by decide +kernel
end Elkies30.PTable

namespace Elkies30.PTable
def chunk026 : Chunk := ⟨Q727, 288340, 6250, 25105, 961⟩
theorem chunk026_ok : chunkCheck A4 A6 entry chunk026 = true := by decide +kernel
def chunk027 : Chunk := ⟨Q727, 300840, 6250, 26066, 955⟩
theorem chunk027_ok : chunkCheck A4 A6 entry chunk027 = true := by decide +kernel
def chunk028 : Chunk := ⟨Q727, 313340, 6250, 27021, 1014⟩
theorem chunk028_ok : chunkCheck A4 A6 entry chunk028 = true := by decide +kernel
def chunk029 : Chunk := ⟨Q727, 325840, 6250, 28035, 1020⟩
theorem chunk029_ok : chunkCheck A4 A6 entry chunk029 = true := by decide +kernel
def chunk030 : Chunk := ⟨Q727, 338340, 6250, 29055, 966⟩
theorem chunk030_ok : chunkCheck A4 A6 entry chunk030 = true := by decide +kernel
def chunk031 : Chunk := ⟨Q727, 350840, 6250, 30021, 965⟩
theorem chunk031_ok : chunkCheck A4 A6 entry chunk031 = true := by decide +kernel
def chunk032 : Chunk := ⟨Q727, 363340, 6250, 30986, 952⟩
theorem chunk032_ok : chunkCheck A4 A6 entry chunk032 = true := by decide +kernel
def chunk033 : Chunk := ⟨Q727, 375840, 6250, 31938, 943⟩
theorem chunk033_ok : chunkCheck A4 A6 entry chunk033 = true := by decide +kernel
def chunk034 : Chunk := ⟨Q727, 388340, 6250, 32881, 956⟩
theorem chunk034_ok : chunkCheck A4 A6 entry chunk034 = true := by decide +kernel
def chunk035 : Chunk := ⟨Q727, 400840, 6250, 33837, 918⟩
theorem chunk035_ok : chunkCheck A4 A6 entry chunk035 = true := by decide +kernel
def chunk036 : Chunk := ⟨Q727, 413340, 6250, 34755, 1004⟩
theorem chunk036_ok : chunkCheck A4 A6 entry chunk036 = true := by decide +kernel
def chunk037 : Chunk := ⟨Q727, 425840, 6250, 35759, 940⟩
theorem chunk037_ok : chunkCheck A4 A6 entry chunk037 = true := by decide +kernel
def chunk038 : Chunk := ⟨Q727, 438340, 6250, 36699, 1018⟩
theorem chunk038_ok : chunkCheck A4 A6 entry chunk038 = true := by decide +kernel
end Elkies30.PTable

namespace Elkies30.PTable
def chunk039 : Chunk := ⟨Q727, 450840, 6250, 37717, 940⟩
theorem chunk039_ok : chunkCheck A4 A6 entry chunk039 = true := by decide +kernel
def chunk040 : Chunk := ⟨Q727, 463340, 6250, 38657, 1008⟩
theorem chunk040_ok : chunkCheck A4 A6 entry chunk040 = true := by decide +kernel
def chunk041 : Chunk := ⟨Q727, 475840, 6250, 39665, 926⟩
theorem chunk041_ok : chunkCheck A4 A6 entry chunk041 = true := by decide +kernel
def chunk042 : Chunk := ⟨Q727, 488340, 6250, 40591, 944⟩
theorem chunk042_ok : chunkCheck A4 A6 entry chunk042 = true := by decide +kernel
def chunk043 : Chunk := ⟨Q727, 500840, 6250, 41535, 960⟩
theorem chunk043_ok : chunkCheck A4 A6 entry chunk043 = true := by decide +kernel
def chunk044 : Chunk := ⟨Q727, 513340, 5100, 42495, 782⟩
theorem chunk044_ok : chunkCheck A4 A6 entry chunk044 = true := by decide +kernel
end Elkies30.PTable

namespace Elkies30.PTable
def chunks : List Chunk := [chunk000, chunk001, chunk002, chunk003, chunk004, chunk005, chunk006, chunk007, chunk008, chunk009, chunk010, chunk011, chunk012, chunk013, chunk014, chunk015, chunk016, chunk017, chunk018, chunk019, chunk020, chunk021, chunk022, chunk023, chunk024, chunk025, chunk026, chunk027, chunk028, chunk029, chunk030, chunk031, chunk032, chunk033, chunk034, chunk035, chunk036, chunk037, chunk038, chunk039, chunk040, chunk041, chunk042, chunk043, chunk044]
theorem chunks_ok : ∀ c ∈ chunks, chunkCheck A4 A6 entry c = true := by
  intro c hc
  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Elkies30.PTable
