import Conjectures.MathEncyclopedia.ExactRank31.Prime0
import Conjectures.MathEncyclopedia.ExactRank31.Prime1
import Conjectures.MathEncyclopedia.ExactRank31.Prime2
import Conjectures.MathEncyclopedia.ExactRank31.Prime3
import Conjectures.MathEncyclopedia.ExactRank31.Prime4
import Conjectures.MathEncyclopedia.ExactRank31.Primes

namespace Elkies31.PTable
def tbl : List Nat := [T00, T01, T02, T03, T04, T05, T06, T07, T08, T09, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, T29, T30, T31, T32, T33, T34, T35, T36, T37, T38, T39, T40, T41, T42, T43, T44, T45, T46, T47, T48]
def numEntries : Nat := 49358
def entry (i : Nat) : Nat × Nat :=
  let w := (tbl.getD (i / 1024) 0 >>> (40 * (i % 1024))) % 1099511627776
  (w / 1048576, w % 1048576)
end Elkies31.PTable

namespace Elkies31.PTable
def chunk000 : Chunk := ⟨Qbad, 10, 138, 0, 38⟩
theorem chunk000_ok : chunkCheck A4 A6 entry chunk000 = true := by decide +kernel
def chunk001 : Chunk := ⟨Q29b, 286, 336, 38, 105⟩
theorem chunk001_ok : chunkCheck A4 A6 entry chunk001 = true := by decide +kernel
def chunk002 : Chunk := ⟨Q787, 958, 6250, 143, 1483⟩
theorem chunk002_ok : chunkCheck A4 A6 entry chunk002 = true := by decide +kernel
def chunk003 : Chunk := ⟨Q787, 13458, 6250, 1626, 1267⟩
theorem chunk003_ok : chunkCheck A4 A6 entry chunk003 = true := by decide +kernel
def chunk004 : Chunk := ⟨Q787, 25958, 6250, 2893, 1107⟩
theorem chunk004_ok : chunkCheck A4 A6 entry chunk004 = true := by decide +kernel
def chunk005 : Chunk := ⟨Q787, 38458, 6250, 4000, 1203⟩
theorem chunk005_ok : chunkCheck A4 A6 entry chunk005 = true := by decide +kernel
def chunk006 : Chunk := ⟨Q787, 50958, 6250, 5203, 1172⟩
theorem chunk006_ok : chunkCheck A4 A6 entry chunk006 = true := by decide +kernel
def chunk007 : Chunk := ⟨Q787, 63458, 6250, 6375, 1130⟩
theorem chunk007_ok : chunkCheck A4 A6 entry chunk007 = true := by decide +kernel
def chunk008 : Chunk := ⟨Q787, 75958, 6250, 7505, 1079⟩
theorem chunk008_ok : chunkCheck A4 A6 entry chunk008 = true := by decide +kernel
def chunk009 : Chunk := ⟨Q787, 88458, 6250, 8584, 1076⟩
theorem chunk009_ok : chunkCheck A4 A6 entry chunk009 = true := by decide +kernel
def chunk010 : Chunk := ⟨Q787, 100958, 6250, 9660, 1094⟩
theorem chunk010_ok : chunkCheck A4 A6 entry chunk010 = true := by decide +kernel
def chunk011 : Chunk := ⟨Q787, 113458, 6250, 10754, 1030⟩
theorem chunk011_ok : chunkCheck A4 A6 entry chunk011 = true := by decide +kernel
def chunk012 : Chunk := ⟨Q787, 125958, 6250, 11784, 1093⟩
theorem chunk012_ok : chunkCheck A4 A6 entry chunk012 = true := by decide +kernel
def chunk013 : Chunk := ⟨Q787, 138458, 6250, 12877, 1048⟩
theorem chunk013_ok : chunkCheck A4 A6 entry chunk013 = true := by decide +kernel
def chunk014 : Chunk := ⟨Q787, 150958, 6250, 13925, 1093⟩
theorem chunk014_ok : chunkCheck A4 A6 entry chunk014 = true := by decide +kernel
def chunk015 : Chunk := ⟨Q787, 163458, 6250, 15018, 976⟩
theorem chunk015_ok : chunkCheck A4 A6 entry chunk015 = true := by decide +kernel
def chunk016 : Chunk := ⟨Q787, 175958, 6250, 15994, 1056⟩
theorem chunk016_ok : chunkCheck A4 A6 entry chunk016 = true := by decide +kernel
def chunk017 : Chunk := ⟨Q787, 188458, 6250, 17050, 1017⟩
theorem chunk017_ok : chunkCheck A4 A6 entry chunk017 = true := by decide +kernel
def chunk018 : Chunk := ⟨Q787, 200958, 6250, 18067, 1012⟩
theorem chunk018_ok : chunkCheck A4 A6 entry chunk018 = true := by decide +kernel
def chunk019 : Chunk := ⟨Q787, 213458, 6250, 19079, 1023⟩
theorem chunk019_ok : chunkCheck A4 A6 entry chunk019 = true := by decide +kernel
def chunk020 : Chunk := ⟨Q787, 225958, 6250, 20102, 1006⟩
theorem chunk020_ok : chunkCheck A4 A6 entry chunk020 = true := by decide +kernel
def chunk021 : Chunk := ⟨Q787, 238458, 6250, 21108, 979⟩
theorem chunk021_ok : chunkCheck A4 A6 entry chunk021 = true := by decide +kernel
def chunk022 : Chunk := ⟨Q787, 250958, 6250, 22087, 1024⟩
theorem chunk022_ok : chunkCheck A4 A6 entry chunk022 = true := by decide +kernel
def chunk023 : Chunk := ⟨Q787, 263458, 6250, 23111, 1001⟩
theorem chunk023_ok : chunkCheck A4 A6 entry chunk023 = true := by decide +kernel
def chunk024 : Chunk := ⟨Q787, 275958, 6250, 24112, 962⟩
theorem chunk024_ok : chunkCheck A4 A6 entry chunk024 = true := by decide +kernel
def chunk025 : Chunk := ⟨Q787, 288458, 6250, 25074, 962⟩
theorem chunk025_ok : chunkCheck A4 A6 entry chunk025 = true := by decide +kernel
def chunk026 : Chunk := ⟨Q787, 300958, 6250, 26036, 999⟩
theorem chunk026_ok : chunkCheck A4 A6 entry chunk026 = true := by decide +kernel
def chunk027 : Chunk := ⟨Q787, 313458, 6250, 27035, 1070⟩
theorem chunk027_ok : chunkCheck A4 A6 entry chunk027 = true := by decide +kernel
def chunk028 : Chunk := ⟨Q787, 325958, 6250, 28105, 940⟩
theorem chunk028_ok : chunkCheck A4 A6 entry chunk028 = true := by decide +kernel
def chunk029 : Chunk := ⟨Q787, 338458, 6250, 29045, 939⟩
theorem chunk029_ok : chunkCheck A4 A6 entry chunk029 = true := by decide +kernel
def chunk030 : Chunk := ⟨Q787, 350958, 6250, 29984, 992⟩
theorem chunk030_ok : chunkCheck A4 A6 entry chunk030 = true := by decide +kernel
def chunk031 : Chunk := ⟨Q787, 363458, 6250, 30976, 1026⟩
theorem chunk031_ok : chunkCheck A4 A6 entry chunk031 = true := by decide +kernel
def chunk032 : Chunk := ⟨Q787, 375958, 6250, 32002, 927⟩
theorem chunk032_ok : chunkCheck A4 A6 entry chunk032 = true := by decide +kernel
def chunk033 : Chunk := ⟨Q787, 388458, 6250, 32929, 1018⟩
theorem chunk033_ok : chunkCheck A4 A6 entry chunk033 = true := by decide +kernel
def chunk034 : Chunk := ⟨Q787, 400958, 6250, 33947, 951⟩
theorem chunk034_ok : chunkCheck A4 A6 entry chunk034 = true := by decide +kernel
def chunk035 : Chunk := ⟨Q787, 413458, 6250, 34898, 938⟩
theorem chunk035_ok : chunkCheck A4 A6 entry chunk035 = true := by decide +kernel
def chunk036 : Chunk := ⟨Q787, 425958, 6250, 35836, 960⟩
theorem chunk036_ok : chunkCheck A4 A6 entry chunk036 = true := by decide +kernel
def chunk037 : Chunk := ⟨Q787, 438458, 6250, 36796, 996⟩
theorem chunk037_ok : chunkCheck A4 A6 entry chunk037 = true := by decide +kernel
def chunk038 : Chunk := ⟨Q787, 450958, 6250, 37792, 922⟩
theorem chunk038_ok : chunkCheck A4 A6 entry chunk038 = true := by decide +kernel
def chunk039 : Chunk := ⟨Q787, 463458, 6250, 38714, 1003⟩
theorem chunk039_ok : chunkCheck A4 A6 entry chunk039 = true := by decide +kernel
def chunk040 : Chunk := ⟨Q787, 475958, 6250, 39717, 976⟩
theorem chunk040_ok : chunkCheck A4 A6 entry chunk040 = true := by decide +kernel
def chunk041 : Chunk := ⟨Q787, 488458, 6250, 40693, 1002⟩
theorem chunk041_ok : chunkCheck A4 A6 entry chunk041 = true := by decide +kernel
def chunk042 : Chunk := ⟨Q787, 500958, 6250, 41695, 954⟩
theorem chunk042_ok : chunkCheck A4 A6 entry chunk042 = true := by decide +kernel
def chunk043 : Chunk := ⟨Q787, 513458, 6250, 42649, 973⟩
theorem chunk043_ok : chunkCheck A4 A6 entry chunk043 = true := by decide +kernel
def chunk044 : Chunk := ⟨Q787, 525958, 6250, 43622, 982⟩
theorem chunk044_ok : chunkCheck A4 A6 entry chunk044 = true := by decide +kernel
def chunk045 : Chunk := ⟨Q787, 538458, 6250, 44604, 916⟩
theorem chunk045_ok : chunkCheck A4 A6 entry chunk045 = true := by decide +kernel
def chunk046 : Chunk := ⟨Q787, 550958, 6250, 45520, 970⟩
theorem chunk046_ok : chunkCheck A4 A6 entry chunk046 = true := by decide +kernel
def chunk047 : Chunk := ⟨Q787, 563458, 6250, 46490, 931⟩
theorem chunk047_ok : chunkCheck A4 A6 entry chunk047 = true := by decide +kernel
def chunk048 : Chunk := ⟨Q787, 575958, 6250, 47421, 929⟩
theorem chunk048_ok : chunkCheck A4 A6 entry chunk048 = true := by decide +kernel
def chunk049 : Chunk := ⟨Q787, 588458, 6250, 48350, 957⟩
theorem chunk049_ok : chunkCheck A4 A6 entry chunk049 = true := by decide +kernel
def chunk050 : Chunk := ⟨Q787, 600958, 363, 49307, 51⟩
theorem chunk050_ok : chunkCheck A4 A6 entry chunk050 = true := by decide +kernel
def allChunks : List Chunk := [chunk000, chunk001, chunk002, chunk003, chunk004, chunk005, chunk006, chunk007, chunk008, chunk009, chunk010, chunk011, chunk012, chunk013, chunk014, chunk015, chunk016, chunk017, chunk018, chunk019, chunk020, chunk021, chunk022, chunk023, chunk024, chunk025, chunk026, chunk027, chunk028, chunk029, chunk030, chunk031, chunk032, chunk033, chunk034, chunk035, chunk036, chunk037, chunk038, chunk039, chunk040, chunk041, chunk042, chunk043, chunk044, chunk045, chunk046, chunk047, chunk048, chunk049, chunk050]
theorem allChunks_chain : chainB 10 0 allChunks = true := by decide +kernel
theorem allChunks_endLo : endLo 10 allChunks = 601684 := by decide +kernel
theorem allChunks_endS : endS 0 allChunks = numEntries := by decide +kernel
theorem allChunks_ok : ∀ c ∈ allChunks, chunkCheck A4 A6 entry c = true := by
  intro c hc
  simp only [allChunks, List.mem_cons, List.not_mem_nil, or_false] at hc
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

theorem entry_complete : ∀ p : ℕ, p.Prime → p ∉ Rel.badPrimes → p ≤ 601683 → ∀ r : ℕ, r < p →
    (p : ℤ) ∣ Conjectures.MathEncyclopedia.ExactRank31.gZ.eval (r : ℤ) →
    ∃ i < numEntries, entry i = (p, r) :=
  entry_complete_of_chunks entry numEntries allChunks allChunks_chain allChunks_endLo allChunks_endS allChunks_ok
end Elkies31.PTable
