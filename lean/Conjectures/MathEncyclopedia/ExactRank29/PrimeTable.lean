import Conjectures.MathEncyclopedia.ExactRank29.Prime0
import Conjectures.MathEncyclopedia.ExactRank29.Prime1
import Conjectures.MathEncyclopedia.ExactRank29.Prime2
import Conjectures.MathEncyclopedia.ExactRank29.Prime3

namespace Elkies29.PTable
def tbl : List Nat := [T00, T01, T02, T03, T04, T05, T06, T07, T08, T09, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, T29, T30, T31, T32, T33, T34, T35, T36, T37, T38, T39, T40, T41, T42]
def numEntries : Nat := 43916
def entry (i : Nat) : Nat × Nat :=
  let w := (tbl.getD (i / 1024) 0 >>> (40 * (i % 1024))) % 1099511627776
  (w / 1048576, w % 1048576)
end Elkies29.PTable

namespace Elkies29.PTable
def chunk000 : Chunk := ⟨Qbad, 18, 116, 0, 43⟩
theorem chunk000_ok : chunkCheck A4 A6 entry chunk000 = true := by decide +kernel
def chunk001 : Chunk := ⟨Q19, 250, 139, 43, 42⟩
theorem chunk001_ok : chunkCheck A4 A6 entry chunk001 = true := by decide +kernel
def chunk002 : Chunk := ⟨Q23, 528, 156, 85, 47⟩
theorem chunk002_ok : chunkCheck A4 A6 entry chunk002 = true := by decide +kernel
def chunk003 : Chunk := ⟨Q733, 840, 6250, 132, 1449⟩
theorem chunk003_ok : chunkCheck A4 A6 entry chunk003 = true := by decide +kernel
def chunk004 : Chunk := ⟨Q733, 13340, 6250, 1581, 1286⟩
theorem chunk004_ok : chunkCheck A4 A6 entry chunk004 = true := by decide +kernel
def chunk005 : Chunk := ⟨Q733, 25840, 6250, 2867, 1181⟩
theorem chunk005_ok : chunkCheck A4 A6 entry chunk005 = true := by decide +kernel
def chunk006 : Chunk := ⟨Q733, 38340, 6250, 4048, 1113⟩
theorem chunk006_ok : chunkCheck A4 A6 entry chunk006 = true := by decide +kernel
def chunk007 : Chunk := ⟨Q733, 50840, 6250, 5161, 1126⟩
theorem chunk007_ok : chunkCheck A4 A6 entry chunk007 = true := by decide +kernel
def chunk008 : Chunk := ⟨Q733, 63340, 6250, 6287, 1069⟩
theorem chunk008_ok : chunkCheck A4 A6 entry chunk008 = true := by decide +kernel
def chunk009 : Chunk := ⟨Q733, 75840, 6250, 7356, 1069⟩
theorem chunk009_ok : chunkCheck A4 A6 entry chunk009 = true := by decide +kernel
def chunk010 : Chunk := ⟨Q733, 88340, 6250, 8425, 1091⟩
theorem chunk010_ok : chunkCheck A4 A6 entry chunk010 = true := by decide +kernel
def chunk011 : Chunk := ⟨Q733, 100840, 6250, 9516, 988⟩
theorem chunk011_ok : chunkCheck A4 A6 entry chunk011 = true := by decide +kernel
def chunk012 : Chunk := ⟨Q733, 113340, 6250, 10504, 1047⟩
theorem chunk012_ok : chunkCheck A4 A6 entry chunk012 = true := by decide +kernel
end Elkies29.PTable

namespace Elkies29.PTable
def chunk013 : Chunk := ⟨Q733, 125840, 6250, 11551, 1072⟩
theorem chunk013_ok : chunkCheck A4 A6 entry chunk013 = true := by decide +kernel
def chunk014 : Chunk := ⟨Q733, 138340, 6250, 12623, 1077⟩
theorem chunk014_ok : chunkCheck A4 A6 entry chunk014 = true := by decide +kernel
def chunk015 : Chunk := ⟨Q733, 150840, 6250, 13700, 998⟩
theorem chunk015_ok : chunkCheck A4 A6 entry chunk015 = true := by decide +kernel
def chunk016 : Chunk := ⟨Q733, 163340, 6250, 14698, 1005⟩
theorem chunk016_ok : chunkCheck A4 A6 entry chunk016 = true := by decide +kernel
def chunk017 : Chunk := ⟨Q733, 175840, 6250, 15703, 1038⟩
theorem chunk017_ok : chunkCheck A4 A6 entry chunk017 = true := by decide +kernel
def chunk018 : Chunk := ⟨Q733, 188340, 6250, 16741, 1067⟩
theorem chunk018_ok : chunkCheck A4 A6 entry chunk018 = true := by decide +kernel
def chunk019 : Chunk := ⟨Q733, 200840, 6250, 17808, 1047⟩
theorem chunk019_ok : chunkCheck A4 A6 entry chunk019 = true := by decide +kernel
def chunk020 : Chunk := ⟨Q733, 213340, 6250, 18855, 985⟩
theorem chunk020_ok : chunkCheck A4 A6 entry chunk020 = true := by decide +kernel
def chunk021 : Chunk := ⟨Q733, 225840, 6250, 19840, 1018⟩
theorem chunk021_ok : chunkCheck A4 A6 entry chunk021 = true := by decide +kernel
def chunk022 : Chunk := ⟨Q733, 238340, 6250, 20858, 1046⟩
theorem chunk022_ok : chunkCheck A4 A6 entry chunk022 = true := by decide +kernel
def chunk023 : Chunk := ⟨Q733, 250840, 6250, 21904, 991⟩
theorem chunk023_ok : chunkCheck A4 A6 entry chunk023 = true := by decide +kernel
def chunk024 : Chunk := ⟨Q733, 263340, 6250, 22895, 1040⟩
theorem chunk024_ok : chunkCheck A4 A6 entry chunk024 = true := by decide +kernel
def chunk025 : Chunk := ⟨Q733, 275840, 6250, 23935, 991⟩
theorem chunk025_ok : chunkCheck A4 A6 entry chunk025 = true := by decide +kernel
end Elkies29.PTable

namespace Elkies29.PTable
def chunk026 : Chunk := ⟨Q733, 288340, 6250, 24926, 1023⟩
theorem chunk026_ok : chunkCheck A4 A6 entry chunk026 = true := by decide +kernel
def chunk027 : Chunk := ⟨Q733, 300840, 6250, 25949, 1068⟩
theorem chunk027_ok : chunkCheck A4 A6 entry chunk027 = true := by decide +kernel
def chunk028 : Chunk := ⟨Q733, 313340, 6250, 27017, 1062⟩
theorem chunk028_ok : chunkCheck A4 A6 entry chunk028 = true := by decide +kernel
def chunk029 : Chunk := ⟨Q733, 325840, 6250, 28079, 963⟩
theorem chunk029_ok : chunkCheck A4 A6 entry chunk029 = true := by decide +kernel
def chunk030 : Chunk := ⟨Q733, 338340, 6250, 29042, 1012⟩
theorem chunk030_ok : chunkCheck A4 A6 entry chunk030 = true := by decide +kernel
def chunk031 : Chunk := ⟨Q733, 350840, 6250, 30054, 966⟩
theorem chunk031_ok : chunkCheck A4 A6 entry chunk031 = true := by decide +kernel
def chunk032 : Chunk := ⟨Q733, 363340, 6250, 31020, 969⟩
theorem chunk032_ok : chunkCheck A4 A6 entry chunk032 = true := by decide +kernel
def chunk033 : Chunk := ⟨Q733, 375840, 6250, 31989, 950⟩
theorem chunk033_ok : chunkCheck A4 A6 entry chunk033 = true := by decide +kernel
def chunk034 : Chunk := ⟨Q733, 388340, 6250, 32939, 1006⟩
theorem chunk034_ok : chunkCheck A4 A6 entry chunk034 = true := by decide +kernel
def chunk035 : Chunk := ⟨Q733, 400840, 6250, 33945, 969⟩
theorem chunk035_ok : chunkCheck A4 A6 entry chunk035 = true := by decide +kernel
def chunk036 : Chunk := ⟨Q733, 413340, 6250, 34914, 943⟩
theorem chunk036_ok : chunkCheck A4 A6 entry chunk036 = true := by decide +kernel
def chunk037 : Chunk := ⟨Q733, 425840, 6250, 35857, 901⟩
theorem chunk037_ok : chunkCheck A4 A6 entry chunk037 = true := by decide +kernel
def chunk038 : Chunk := ⟨Q733, 438340, 6250, 36758, 977⟩
theorem chunk038_ok : chunkCheck A4 A6 entry chunk038 = true := by decide +kernel
end Elkies29.PTable

namespace Elkies29.PTable
def chunk039 : Chunk := ⟨Q733, 450840, 6250, 37735, 860⟩
theorem chunk039_ok : chunkCheck A4 A6 entry chunk039 = true := by decide +kernel
def chunk040 : Chunk := ⟨Q733, 463340, 6250, 38595, 1006⟩
theorem chunk040_ok : chunkCheck A4 A6 entry chunk040 = true := by decide +kernel
def chunk041 : Chunk := ⟨Q733, 475840, 6250, 39601, 939⟩
theorem chunk041_ok : chunkCheck A4 A6 entry chunk041 = true := by decide +kernel
def chunk042 : Chunk := ⟨Q733, 488340, 6250, 40540, 989⟩
theorem chunk042_ok : chunkCheck A4 A6 entry chunk042 = true := by decide +kernel
def chunk043 : Chunk := ⟨Q733, 500840, 6250, 41529, 927⟩
theorem chunk043_ok : chunkCheck A4 A6 entry chunk043 = true := by decide +kernel
def chunk044 : Chunk := ⟨Q733, 513340, 6250, 42456, 913⟩
theorem chunk044_ok : chunkCheck A4 A6 entry chunk044 = true := by decide +kernel
def chunk045 : Chunk := ⟨Q733, 525840, 3580, 43369, 547⟩
theorem chunk045_ok : chunkCheck A4 A6 entry chunk045 = true := by decide +kernel
end Elkies29.PTable

namespace Elkies29.PTable
def chunks : List Chunk := [chunk000, chunk001, chunk002, chunk003, chunk004, chunk005, chunk006, chunk007, chunk008, chunk009, chunk010, chunk011, chunk012, chunk013, chunk014, chunk015, chunk016, chunk017, chunk018, chunk019, chunk020, chunk021, chunk022, chunk023, chunk024, chunk025, chunk026, chunk027, chunk028, chunk029, chunk030, chunk031, chunk032, chunk033, chunk034, chunk035, chunk036, chunk037, chunk038, chunk039, chunk040, chunk041, chunk042, chunk043, chunk044, chunk045]
theorem chunks_ok : ∀ c ∈ chunks, chunkCheck A4 A6 entry c = true := by
  intro c hc
  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Elkies29.PTable
