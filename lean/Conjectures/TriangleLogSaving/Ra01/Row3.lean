import Conjectures.TriangleLogSaving.Ra01.Dual3
import Conjectures.TriangleLogSaving.Ra01.Average
import Conjectures.TriangleLogSaving.Ra01.Paths

namespace RAOne
open Ra05Graph Ra05Bridge

def box3 : Box := ⟨9065372, 1107600, 11671376, 117, 335889047, 5870404, 25712⟩

set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma rowChecks3 : box3.rowsOK 29 = true := by decide +kernel
set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma quadChecks3 : box3.quadOK 153 = true := by decide +kernel
set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma winChecks3 : box3.wins 37 8 13 153 123024886 1000000000000 38608020 4518877440 530445960000 := by
  decide +kernel

private lemma assume_bound (G : Fin 37 → Fin 37 → Bool) (y z : ℕ)
    (h : ∀ hp : 3 * 8 ≤ 37, (canonGoodPerms G 8 hp).card * y ≤ z) :
    count37 G * y ≤ z := by
  unfold count37
  apply h

set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma upper3 : count37 G3 * 1000000000000 ≤ 123024886 * (37:ℕ).factorial := by
  have hm := Box.numeric_moments 37 8 672 12552 38608020 4518877440 530445960000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply assume_bound
  intro hp
  exact box3.upper G3 (m:=29) (s:=13) (k:=8) (U:=153)
    (M:=672) (V:=12552) (B₀:=38608020) (B₁:=4518877440) (B₂:=530445960000)
    (num:=123024886) (den:=1000000000000) cert3.1 cert3.2.1
    (by decide) (by decide) (by decide) hp
    graphData3 hm.1 hm.2.1 hm.2.2 rowChecks3 quadChecks3 winChecks3

end RAOne
