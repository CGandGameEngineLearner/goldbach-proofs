module

public import EHP.Certificates.FiniteInterpolationData

@[expose] public section
namespace EHP.Certificates.Interpolation

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def row80 : InterpolationRow :=
  ⟨15, 3/5, 1/5, 3/20, 1/20, 1, 131/500, 1208925819614629174706176, #[0, 174595709310, 209512549403, 166725887404, 98886745543, 46568931100, 18108737066, 5967338553, 1695826681, 420314769, 91360945, 17392898, 2864158, 392928, 40095]⟩

theorem checked80 : row80.valid 80 := by
  decide +kernel

def row81 : InterpolationRow :=
  ⟨15, 603/1000, 1/5, 3/20, 1/20, 1, 131/500, 1208925819614629174706176, #[0, 56140575182, 67367968049, 53610095521, 31796681039, 14974080826, 5822805837, 1918779757, 545288459, 135151234, 29376948, 5592669, 920971, 126347, 12893]⟩

theorem checked81 : row81.valid 81 := by
  decide +kernel

def row82 : InterpolationRow :=
  ⟨15, 607/1000, 1/5, 3/20, 1/20, 1, 131/500, 1208925819614629174706176, #[0, 18001814459, 21601940018, 17190390876, 10195788032, 4801522666, 1867114176, 615266672, 174849412, 43336852, 9419835, 1793307, 295311, 40513, 4134]⟩

theorem checked82 : row82.valid 82 := by
  decide +kernel

def row83 : InterpolationRow :=
  ⟨15, 61/100, 3/20, 7/50, 1/25, 1, 219/1000, 1208925819614629174706176, #[0, 77177, 111678, 107723, 77921, 45084, 21734, 8979, 3245, 1042, 301, 79, 19, 4, 1]⟩

theorem checked83 : row83.valid 83 := by
  decide +kernel

def row84 : InterpolationRow :=
  ⟨15, 307/500, 3/20, 7/50, 1/25, 1, 219/1000, 1208925819614629174706176, #[0, 76228, 110363, 106519, 77104, 44648, 21544, 8910, 3224, 1037, 300, 79, 19, 4, 1]⟩

theorem checked84 : row84.valid 84 := by
  decide +kernel

def row85 : InterpolationRow :=
  ⟨15, 617/1000, 3/20, 7/50, 1/25, 1, 219/1000, 1208925819614629174706176, #[0, 76013, 110067, 106251, 76925, 44554, 21504, 8896, 3220, 1036, 300, 79, 19, 4, 1]⟩

theorem checked85 : row85.valid 85 := by
  decide +kernel

def row86 : InterpolationRow :=
  ⟨16, 147/250, 3/20, 7/50, 1/25, 1, 109/500, 1208925819614629174706176, #[0, 432331, 625945, 604163, 437341, 253257, 122209, 50545, 18291, 5883, 1703, 448, 108, 24, 5, 1]⟩

theorem checked86 : row86.valid 86 := by
  decide +kernel

def row87 : InterpolationRow :=
  ⟨16, 591/1000, 3/20, 7/50, 1/25, 1, 109/500, 1208925819614629174706176, #[0, 431202, 624389, 602749, 436390, 252755, 121994, 50469, 18269, 5878, 1702, 448, 108, 24, 5, 1]⟩

theorem checked87 : row87.valid 87 := by
  decide +kernel

def row88 : InterpolationRow :=
  ⟨16, 297/500, 3/20, 7/50, 1/25, 1, 109/500, 1208925819614629174706176, #[0, 430929, 624016, 602412, 436166, 252638, 121945, 50452, 18264, 5877, 1702, 448, 108, 24, 5, 1]⟩

theorem checked88 : row88.valid 88 := by
  decide +kernel

def row89 : InterpolationRow :=
  ⟨16, 597/1000, 3/20, 7/50, 1/25, 1, 109/500, 1208925819614629174706176, #[0, 430862, 623924, 602329, 436111, 252610, 121933, 50448, 18263, 5877, 1702, 448, 108, 24, 5, 1]⟩

theorem checked89 : row89.valid 89 := by
  decide +kernel

def row90 : InterpolationRow :=
  ⟨16, 3/5, 3/20, 7/50, 1/25, 1, 109/500, 1208925819614629174706176, #[0, 430853, 623912, 602319, 436105, 252607, 121932, 50448, 18263, 5877, 1702, 448, 108, 24, 5, 1]⟩

theorem checked90 : row90.valid 90 := by
  decide +kernel

def row91 : InterpolationRow :=
  ⟨16, 603/1000, 3/20, 7/50, 1/25, 1, 109/500, 1208925819614629174706176, #[0, 430849, 623907, 602315, 436103, 252606, 121932, 50448, 18263, 5877, 1702, 448, 108, 24, 5, 1]⟩

theorem checked91 : row91.valid 91 := by
  decide +kernel

def row92 : InterpolationRow :=
  ⟨16, 303/500, 3/20, 7/50, 1/25, 1, 109/500, 1208925819614629174706176, #[0, 430849, 623907, 602315, 436103, 252606, 121932, 50448, 18263, 5877, 1702, 448, 108, 24, 5, 1]⟩

theorem checked92 : row92.valid 92 := by
  decide +kernel

def row93 : InterpolationRow :=
  ⟨16, 609/1000, 3/20, 7/50, 1/25, 1, 109/500, 1208925819614629174706176, #[0, 430849, 623907, 602315, 436103, 252606, 121932, 50448, 18263, 5877, 1702, 448, 108, 24, 5, 1]⟩

theorem checked93 : row93.valid 93 := by
  decide +kernel

def row94 : InterpolationRow :=
  ⟨16, 153/250, 3/20, 7/50, 1/25, 1, 109/500, 1208925819614629174706176, #[0, 430849, 623907, 602315, 436103, 252606, 121932, 50448, 18263, 5877, 1702, 448, 108, 24, 5, 1]⟩

theorem checked94 : row94.valid 94 := by
  decide +kernel

def row95 : InterpolationRow :=
  ⟨16, 123/200, 3/20, 7/50, 1/25, 1, 109/500, 1208925819614629174706176, #[0, 430849, 623907, 602315, 436103, 252606, 121932, 50448, 18263, 5877, 1702, 448, 108, 24, 5, 1]⟩

theorem checked95 : row95.valid 95 := by
  decide +kernel

theorem rows080To095 (n : ℕ) (hlo : 80≤n) (hhi : n≤95) :
    ∃ w : InterpolationRow, w.valid n := by
  interval_cases n
  · exact ⟨row80, checked80⟩
  · exact ⟨row81, checked81⟩
  · exact ⟨row82, checked82⟩
  · exact ⟨row83, checked83⟩
  · exact ⟨row84, checked84⟩
  · exact ⟨row85, checked85⟩
  · exact ⟨row86, checked86⟩
  · exact ⟨row87, checked87⟩
  · exact ⟨row88, checked88⟩
  · exact ⟨row89, checked89⟩
  · exact ⟨row90, checked90⟩
  · exact ⟨row91, checked91⟩
  · exact ⟨row92, checked92⟩
  · exact ⟨row93, checked93⟩
  · exact ⟨row94, checked94⟩
  · exact ⟨row95, checked95⟩

end EHP.Certificates.Interpolation
